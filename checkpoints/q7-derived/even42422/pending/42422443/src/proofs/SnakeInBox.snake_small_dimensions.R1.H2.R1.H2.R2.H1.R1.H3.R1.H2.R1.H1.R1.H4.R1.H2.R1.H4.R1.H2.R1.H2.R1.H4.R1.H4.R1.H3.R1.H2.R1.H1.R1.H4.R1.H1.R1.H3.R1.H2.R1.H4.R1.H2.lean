import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H4_R1_H1_R1_H3_R1_H2_R1_H4_R1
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
private def s35755 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3359067) (lf 76970377838604) (lf 57349)) (node (lf 15100813457) (lf 6641584550441164013584) (lf 15100813457) (lf 15100813457)) (node (lf 4094074909) (lf 8043618180232095678508) (lf 4094074909) (lf 4094074909)) (node (lf 7584211023) (lf 105014366879780) (lf 7584211023) (lf 7584211023))) (node (node (lf 1155085) (lf 878300893047848976) (lf 945837291111743508) (lf 1155085)) (node (lf 101166412513444) (lf 9298167898639304491024) (lf 101166412513444) (lf 101166412513444)) (node (lf 1843345) (lf 819754093328646196) (lf 1843345) (lf 1843345)) (node (lf 16577880247) (lf 1098983324385181746) (lf 16577880247) (lf 16577880247))) (node (node (lf 29139004497941) (lf 1116999921246863400) (lf 801731997163995174) (lf 29139004497941)) (node (lf 102816619602099) (lf 9150341751067296202780) (lf 102816619602099) (lf 102816619602099)) (node (lf 9224371956933029609626) (lf 8855446074954330406990) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 2105567) (lf 122610311200838) (lf 2105567) (lf 2105567))) (node (node (lf 1286173) (lf 107214866579514) (lf 990893079265837112) (lf 1286173)) (node (lf 135801968418983) (lf 810740297004122152) (lf 135801968418983) (lf 135801968418983)) (node (lf 1990887) (lf 122604942295052) (lf 1990887) (lf 1990887)) (node (lf 3227941) (lf 990885382684229640) (lf 3227941) (lf 3227941)))) (node (node (node (lf 1335443) (lf 3342691) (lf 9002920912068589207564) (lf 1335443)) (node (lf 99517413531813) (lf 8855211853688846254096) (lf 99517413531813) (lf 99517413531813)) (node (lf 614467) (lf 8855401020266358947884) (lf 614467) (lf 614467)) (node (lf 7852679219) (lf 860280998456541222) (lf 7852679219) (lf 7852679219))) (node (node (lf 95118293049483) (lf 89620398587928) (lf 6789149506826970382372) (lf 95118293049483)) (node (lf 1053936882281627786) (lf 6715371531134182948888) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 1089990970752647314) (lf 9298140896832749518900) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 16712130745) (lf 990893079467360312) (lf 16712130745) (lf 16712130745))) (node (node (lf 810731505810817156) (lf 981891932693938220) (lf 801734196187250730) (lf 810731505810817156)) (node (lf 31339638579221) (lf 6715425576528734748700) (lf 31339638579221) (lf 31339638579221)) (node (lf 68725987057741) (lf 105013292728328) (lf 68725987057741) (lf 68725987057741)) (node (lf 1056893) (lf 1004423677276291154) (lf 1056893) (lf 1056893))) (node (node (lf 121506840682645) (lf 138551552344140) (lf 111055641034812) (lf 121506840682645)) (node (lf 3825639449) (lf 9150422822457658785832) (lf 3825639449) (lf 3825639449)) (node (lf 2007269) (lf 1098983321835044876) (lf 2007269) (lf 2007269)) (node (lf 3195187) (lf 120952453627912) (lf 3195187) (lf 3195187)))) (node (node (node (lf 11074183301) (lf 3506553) (lf 747678906567671828) (lf 11074183301)) (node (lf 88859811120682653817520134) (lf 7600869285471334072336) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 58829979623499) (lf 1008905279020367918) (lf 58829979623499) (lf 58829979623499)) (node (lf 8389599349) (lf 1099000915765919782) (lf 8389599349) (lf 8389599349))) (node (node (lf 9731956871) (lf 774708756574732316) (lf 801730898323456036) (lf 9731956871)) (node (lf 11611185293) (lf 810731499300438040) (lf 11611185293) (lf 11611185293)) (node (lf 12618104422856248573974) (lf 1008908577555447866) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 16846315739) (lf 122609640030268) (lf 16846315739) (lf 16846315739))) (node (node (lf 12282159239) (lf 113260637044782) (lf 1098971775351947306) (lf 12282159239)) (node (lf 64325524299797) (lf 1008892084881031196) (lf 64325524299797) (lf 64325524299797)) (node (lf 138553499295900) (lf 12818366472) (lf 138553499295900) (lf 138553499295900)) (node (lf 3227907) (lf 765688905285599240) (lf 3227907) (lf 3227907))) (node (node (lf 188431) (lf 1080987066810892384) (lf 111057654333508) (lf 188431)) (node (lf 1116994424628740264) (lf 8855446054063609479208) (lf 1116994424628740264) (lf 1116994424628740264)) (node (lf 13282196222757368004648) (lf 122605479100436) (lf 13282196222757368004648) (lf 13282196222757368004648)) (node (lf 3440961) (lf 8117234002149041668108) (lf 3440961) (lf 3440961)))) (node (node (node (lf 1138699) (lf 3539327) (lf 828743699860488212) (lf 1138699)) (node (lf 2751782921) (lf 963849490866470928) (lf 2751782921) (lf 2751782921)) (node (lf 1495245658989821964) (lf 119852807847982) (lf 1495245658989821964) (lf 1495245658989821964)) (node (lf 1135043461982863540) (lf 1099000916034355242) (lf 1135043461982863540) (lf 1135043461982863540))) (node (node (lf 3422740499) (lf 774711505823563816) (lf 909817289648930852) (lf 3422740499)) (node (lf 368681) (lf 8855274908481676066840) (lf 368681) (lf 368681)) (node (lf 50033349713947) (lf 1080981565829988428) (lf 50033349713947) (lf 50033349713947)) (node (lf 16980599005) (lf 120959097602116) (lf 16980599005) (lf 16980599005))) (node (node (lf 828750302635278484) (lf 107214463926324) (lf 990889780730953778) (lf 828750302635278484)) (node (lf 1098979476296319140) (lf 6715389554328785485864) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 2105569) (lf 666609717040283660) (lf 2105569) (lf 2105569)) (node (lf 3424531) (lf 765702099425329160) (lf 3424531) (lf 3424531))) (node (node (lf 8191210140627507527822) (lf 8855121781696298680336) (lf 9003002015344788996178) (lf 8191210140627507527822)) (node (lf 138001260044443) (lf 6862999537914772619308) (lf 138001260044443) (lf 138001260044443)) (node (lf 15772246187) (lf 81370840555540) (lf 15772246187) (lf 15772246187)) (node (lf 3244363) (lf 765688906493804556) (lf 3244363) (lf 3244363))))) (node (node (node (node (lf 1106053) (lf 3318163) (lf 990868890009960460) (lf 1106053)) (node (lf 352291) (lf 7895963147455695224848) (lf 352291) (lf 352291)) (node (lf 8389107741) (lf 9297996777246626889772) (lf 8389107741) (lf 8389107741)) (node (lf 16175194347) (lf 1004413778584485924) (lf 16175194347) (lf 16175194347))) (node (node (lf 42334217674763) (lf 107212048007184) (lf 945837291111759892) (lf 42334217674763)) (node (lf 12349415590) (lf 6198808653873847435288) (lf 12349415590) (lf 12349415590)) (node (lf 1728595) (lf 837768491838160948) (lf 1728595) (lf 1728595)) (node (lf 9150697582724241866934) (lf 105015709040696) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 3556941829) (lf 810742501865848876) (lf 828753597881057318) (lf 3556941829)) (node (lf 133603213615283) (lf 6862963500321660567580) (lf 133603213615283) (lf 133603213615283)) (node (lf 53332555817037) (lf 8855446081551400173658) (lf 53332555817037) (lf 53332555817037)) (node (lf 2056415) (lf 134155384815686) (lf 2056415) (lf 2056415))) (node (node (lf 51131384569877) (lf 1080966176089964602) (lf 101162049650744) (lf 51131384569877)) (node (lf 9076653869361651925142) (lf 9297969753449839362088) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1925315) (lf 909832137485139980) (lf 1925315) (lf 1925315)) (node (lf 3162407) (lf 101159633616904) (lf 3162407) (lf 3162407)))) (node (node (node (lf 872488965) (lf 3342697) (lf 9003001976861882023948) (lf 872488965)) (node (lf 125906229469349) (lf 819734300642885648) (lf 125906229469349) (lf 125906229469349)) (node (lf 6778626117) (lf 8855446056262632734764) (lf 6778626117) (lf 6778626117)) (node (lf 16846332147) (lf 105014501081126) (lf 16846332147) (lf 16846332147))) (node (node (lf 95118293049477) (lf 89620398833688) (lf 6789167521225479897124) (lf 95118293049477)) (node (lf 4094009387) (lf 8855193843688383250456) (lf 4094009387) (lf 4094009387)) (node (lf 6241804309) (lf 9298239976024551850036) (lf 6241804309) (lf 6241804309)) (node (lf 17249018041) (lf 1098983324787834936) (lf 17249018041) (lf 17249018041))) (node (node (lf 1677910035) (lf 1080958479508570156) (lf 828755794488393770) (lf 1677910035)) (node (lf 64325524299827) (lf 8264952078723155656732) (lf 64325524299827) (lf 64325524299827)) (node (lf 6241755165) (lf 90166329114632) (lf 6241755165) (lf 6241755165)) (node (lf 8657969249) (lf 1098993770618060882) (lf 8657969249) (lf 8657969249))) (node (node (lf 8117288054694580748428) (lf 1080977173353726030) (lf 990902974870536252) (lf 8117288054694580748428)) (node (lf 8120639529) (lf 1008898681950797864) (lf 8120639529) (lf 8120639529)) (node (lf 7047274567) (lf 738671709124853780) (lf 7047274567) (lf 7047274567)) (node (lf 3424565) (lf 990902974870536200) (lf 3424565) (lf 3424565)))) (node (node (node (lf 4764803079) (lf 3219847) (lf 765693304540315668) (lf 4764803079)) (node (lf 127005875298439) (lf 9150395787665754980368) (lf 127005875298439) (lf 127005875298439)) (node (lf 129207314800843) (lf 837769590141796398) (lf 129207314800843) (lf 129207314800843)) (node (lf 8389566565) (lf 122606955495466) (lf 8389566565) (lf 8389566565))) (node (node (lf 927820697673220230) (lf 878300893853155356) (lf 828752495953510436) (lf 927820697673220230)) (node (lf 7449468971) (lf 1080947480969199640) (lf 7449468971) (lf 7449468971)) (node (lf 1108007568553951382) (lf 8265069188806141919290) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 16846119099) (lf 134153237332028) (lf 16846119099) (lf 16846119099))) (node (node (lf 1253401) (lf 119857706909742) (lf 9002920928561263624234) (lf 1253401)) (node (lf 93091568025198314593222676) (lf 7896134290838605381660) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 778319) (lf 115461539381256) (lf 778319) (lf 778319)) (node (lf 3178761) (lf 909804095508938760) (lf 3178761) (lf 3178761))) (node (node (lf 1319055) (lf 1117024662070427760) (lf 1098993765584617540) (lf 1319055)) (node (lf 1531963) (lf 9298239969427482083368) (lf 1531963) (lf 1531963)) (node (lf 8255266891) (lf 105013293137940) (lf 8255266891) (lf 8255266891)) (node (lf 3178821) (lf 738667308729532428) (lf 3178821) (lf 3178821)))) (node (node (node (lf 5033517067) (lf 119859854393379) (lf 8117396136133673811988) (lf 5033517067)) (node (lf 57727112241161) (lf 1116971880478769168) (lf 57727112241161) (lf 57727112241161)) (node (lf 12322920488879339913230) (lf 138546787221550) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 2023543) (lf 122607492366386) (lf 2023543) (lf 2023543))) (node (node (lf 10403094675) (lf 878301994170105896) (lf 1098968476817063972) (lf 10403094675)) (node (lf 335889) (lf 1116976278525280280) (lf 335889) (lf 335889)) (node (lf 104576584825608357357895706) (lf 1135026961187029068) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 16980549853) (lf 6980100164) (lf 16980549853) (lf 16980549853))) (node (node (lf 3959644179) (lf 1008913530995081268) (lf 9002920932959310135346) (lf 3959644179)) (node (lf 1098979476296204436) (lf 9150359772062875484200) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 942181) (lf 1004392886252634124) (lf 942181) (lf 942181)) (node (lf 3408153) (lf 90164517175304) (lf 3408153) (lf 3408153))) (node (node (lf 270365) (lf 6346382602065745772560) (lf 270365) (lf 270365)) (node (lf 1126004372998013082) (lf 8043591158634331406380) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 16980517093) (lf 860278799299035172) (lf 16980517093) (lf 16980517093)) (node (lf 3457359) (lf 765688909446594572) (lf 3457359) (lf 3457359))))) (node (node (node (node (lf 1597573) (lf 3473761) (lf 945832893065232396) (lf 1597573)) (node (lf 1400995) (lf 9297915697060171284496) (lf 1400995) (lf 1400995)) (node (lf 1564855) (lf 1080958476085723180) (lf 1564855) (lf 1564855)) (node (lf 1080995317913796814) (lf 990896932388569124) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 42333143932933) (lf 1008913528579162128) (lf 8117477200926966628372) (lf 42333143932933)) (node (lf 58827831861259) (lf 6862891440528599253016) (lf 58827831861259) (lf 58827831861259)) (node (lf 63227757748243) (lf 963869282075770932) (lf 63227757748243) (lf 63227757748243)) (node (lf 66528306077753) (lf 122607895101496) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 99516339626131) (lf 819749694678155308) (lf 1098969576328626214) (lf 99516339626131)) (node (lf 6863008549520194945170) (lf 9150359765465805717532) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 8389369947) (lf 9150666047623862812768) (lf 8389369947) (lf 8389369947)) (node (lf 2023615) (lf 990902975072010314) (lf 2023615) (lf 2023615))) (node (node (lf 85837127663781805736280084) (lf 113262784528460) (lf 9002956965054864048184) (lf 85837127663781805736280084)) (node (lf 3825655861) (lf 8264961092519480180776) (lf 3825655861) (lf 3825655861)) (node (lf 8929278100447367282850) (lf 945832893937762316) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3326247) (lf 101162049536008) (lf 3326247) (lf 3326247)))) (node (node (node (lf 1409392645) (lf 3482023) (lf 738671706776043540) (lf 1409392645)) (node (lf 8412526040113757855906) (lf 981863889644142608) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 12027736550504854511682) (lf 9298239971626505338924) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 16577880243) (lf 122606687141926) (lf 16577880243) (lf 16577880243))) (node (node (lf 774704907479523466) (lf 963877532842246168) (lf 7453250307880231714852) (lf 774704907479523466)) (node (lf 33538124898317) (lf 6641602569237720039448) (lf 33538124898317) (lf 33538124898317)) (node (lf 7852499013) (lf 1116992771199696950) (lf 7852499013) (lf 7852499013)) (node (lf 8389615675) (lf 14965833788) (lf 8389615675) (lf 8389615675))) (node (node (lf 5838659603) (lf 98966985670702) (lf 93463052255274) (lf 5838659603)) (node (lf 33538930286629) (lf 9150404801462079504412) (lf 33538930286629) (lf 33538930286629)) (node (lf 123709890977949) (lf 105015708942344) (lf 123709890977949) (lf 123709890977949)) (node (lf 17249050865) (lf 122610311299164) (lf 17249050865) (lf 17249050865))) (node (node (lf 990879889489035404) (lf 1008923977362178134) (lf 1098993765584617532) (lf 990879889489035404)) (node (lf 136901614297269) (lf 7896134297435675148328) (lf 136901614297269) (lf 136901614297269)) (node (lf 6912794663) (lf 1004396185324437524) (lf 6912794663) (lf 6912794663)) (node (lf 3522871) (lf 120953259130888) (lf 3522871) (lf 3522871)))) (node (node (node (lf 91269532598407) (lf 3416479) (lf 9002776801278559600660) (lf 91269532598407)) (node (lf 8486322021408760414342) (lf 8855256889685120040976) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 1053955576127045770) (lf 1116992771199516718) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 136905641320629) (lf 105014769532970) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 9731956877) (lf 107212853313564) (lf 9002839860469435924516) (lf 9731956877)) (node (lf 3154485265) (lf 810731500911099928) (lf 3154485265) (lf 3154485265)) (node (lf 1761433) (lf 9298140900131284402234) (lf 1761433) (lf 1761433)) (node (lf 14020102025499227619420) (lf 6375915588) (lf 14020102025499227619420) (lf 14020102025499227619420))) (node (node (lf 10330428896601853558792) (lf 131952334995502) (lf 8117396152626348228658) (lf 10330428896601853558792)) (node (lf 99517816152213) (lf 8265123215508996046876) (lf 99517816152213) (lf 99517816152213)) (node (lf 1827023) (lf 120952655151112) (lf 1827023) (lf 1827023)) (node (lf 3293449) (lf 828743699054886920) (lf 3293449) (lf 3293449))) (node (node (lf 1269903) (lf 6198790635077291409424) (lf 990902974870536262) (lf 1269903)) (node (lf 67624059232299) (lf 837764092583591980) (lf 67624059232299) (lf 67624059232299)) (node (lf 1958123) (lf 909808494965243924) (lf 1958123) (lf 1958123)) (node (lf 3162439) (lf 8117306059743079727116) (lf 3162439) (lf 3162439)))) (node (node (node (lf 11476770955) (lf 878287698908119056) (lf 81368558567444) (lf 11476770955)) (node (lf 31338833158153) (lf 8265105194513416765456) (lf 31338833158153) (lf 31338833158153)) (node (lf 1071978770998050958) (lf 1080983764853276718) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 8121147447) (lf 105015306403890) (lf 8121147447) (lf 8121147447))) (node (node (lf 14161207443) (lf 927848736896958504) (lf 8117513238520078680100) (lf 14161207443)) (node (lf 1466419) (lf 9150666008041444212760) (lf 1466419) (lf 1466419)) (node (lf 138003542139083) (lf 1117024657037197388) (lf 138003542139083) (lf 138003542139083)) (node (lf 1056863) (lf 134155384815684) (lf 1056863) (lf 1056863))) (node (node (lf 10537361547) (lf 107214598144054) (lf 909828284765143096) (lf 10537361547)) (node (lf 11437512781245968695318) (lf 92364077383720) (lf 11437512781245968695318) (lf 11437512781245968695318)) (node (lf 942187) (lf 860285394758287372) (lf 942187) (lf 942187)) (node (lf 3490077) (lf 1098968476816801800) (lf 3490077) (lf 3490077))) (node (node (lf 6509830169) (lf 6862891436130552741904) (lf 6509830169) (lf 6509830169)) (node (lf 4094124061) (lf 6863008545114027376684) (lf 4094124061) (lf 4094124061)) (node (lf 138554573144292) (lf 860288694903832612) (lf 138554573144292) (lf 138554573144292)) (node (lf 3277139) (lf 9002812825677532119052) (lf 3277139) (lf 3277139))))) (node (node (node (node (lf 1597575) (lf 3162467) (lf 990868890010042380) (lf 1597575)) (node (lf 88255274414894044227608610) (lf 6862963493724590800912) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 1441222253529727008) (lf 8043708252224643252268) (lf 1441222253529727008) (lf 1441222253529727008)) (node (lf 1974511) (lf 90166933577764) (lf 1974511) (lf 1974511))) (node (node (lf 81000834017453136196747268) (lf 1135014318145765392) (lf 9002956945263654748180) (lf 81000834017453136196747268)) (node (lf 90068884532266470469812234) (lf 9297861658262689251352) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 133605361344659) (lf 1135006070465986612) (lf 133605361344659) (lf 133605361344659)) (node (lf 13872528070710259417144) (lf 945860937456959544) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 99516339626117) (lf 107213927055404) (lf 1098969576328691750) (lf 99516339626117)) (node (lf 8929061901273685835922) (lf 85767007617052) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 68725718605853) (lf 12818645087) (lf 68725718605853) (lf 68725718605853)) (node (lf 2105473) (lf 1098989367538212938) (lf 2105473) (lf 2105473))) (node (node (lf 86322065875085) (lf 123158389325900) (lf 111055641018428) (lf 86322065875085)) (node (lf 3825655833) (lf 837761894768394280) (lf 3825655833) (lf 3825655833)) (node (lf 7047258149) (lf 1004423672578670604) (lf 7047258149) (lf 7047258149)) (node (lf 3326251) (lf 6979813384) (lf 3326251) (lf 3326251)))) (node (node (node (lf 4630683653) (lf 3375481) (lf 8117306064141126238228) (lf 4630683653)) (node (lf 1368103) (lf 1134986279256440848) (lf 1368103) (lf 1368103)) (node (lf 98531217821735768159698950) (lf 98961147199534) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 9224480056519836713138) (lf 990896932522786854) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 3154255887) (lf 1116999920173121560) (lf 9002776810074652622884) (lf 3154255887)) (node (lf 33538124849165) (lf 8264916047727113371672) (lf 33538124849165) (lf 33538124849165)) (node (lf 1531287651155066900) (lf 8855446061760190873654) (lf 1531287651155066900) (lf 1531287651155066900)) (node (lf 16980599027) (lf 111057050353724) (lf 16980599027) (lf 16980599027))) (node (node (lf 10268893319) (lf 102265520603182) (lf 93465468174378) (lf 10268893319)) (node (lf 64325255864357) (lf 9150422815860589019164) (lf 64325255864357) (lf 64325255864357)) (node (lf 123160135155868) (lf 14965768200) (lf 123160135155868) (lf 123160135155868)) (node (lf 3162371) (lf 134148204068959) (lf 3162371) (lf 3162371))) (node (node (lf 778273) (lf 1008926176385433690) (lf 115454224416836) (lf 778273)) (node (lf 101716973658265) (lf 8855401018067335692328) (lf 101716973658265) (lf 101716973658265)) (node (lf 66528037642343) (lf 860288693830090772) (lf 66528037642343) (lf 66528037642343)) (node (lf 3277117) (lf 6789068428839538032652) (lf 3277117) (lf 3277117)))) (node (node (node (lf 9740061023700435124228) (lf 3359103) (lf 801722102230433812) (lf 9740061023700435124228)) (node (lf 31338833174565) (lf 8264979093723850162192) (lf 31338833174565) (lf 31338833174565)) (node (lf 42336231399437) (lf 1008908577555300398) (lf 42336231399437) (lf 42336231399437)) (node (lf 136905641205941) (lf 990896932791222314) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 1543675923) (lf 1080953531236483100) (lf 945846087204700196) (lf 1543675923)) (node (lf 7583686697) (lf 8264961083723387158552) (lf 7583686697) (lf 7583686697)) (node (lf 2039961) (lf 963883575726948428) (lf 2039961) (lf 2039961)) (node (lf 14020088513050675216444) (lf 122609103093828) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 12416393367) (lf 138549404860462) (lf 945853783786094642) (lf 12416393367)) (node (lf 134702591025317) (lf 9298167905236374257692) (lf 134702591025317) (lf 134702591025317)) (node (lf 12987084341976450695200) (lf 134153237331976) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 3195149) (lf 990873288056143880) (lf 3195149) (lf 3195149))) (node (node (lf 1564823) (lf 6715299469142098378768) (lf 9002956974950468698186) (lf 1564823)) (node (lf 11585104750433446215706) (lf 1080958476085477420) (lf 11585104750433446215706) (lf 11585104750433446215706)) (node (lf 16040943819) (lf 990896931314827284) (lf 16040943819) (lf 16040943819)) (node (lf 3293511) (lf 6789149493632830849036) (lf 3293511) (lf 3293511)))) (node (node (node (lf 11476885643) (lf 878296495001272336) (lf 81370840268820) (lf 11476885643)) (node (lf 7046897705) (lf 8855419019271705673744) (lf 7046897705) (lf 7046897705)) (node (lf 16175079631) (lf 1135030259721961518) (lf 16175079631) (lf 16175079631)) (node (lf 16712130791) (lf 990896933328093234) (lf 16712130791) (lf 16712130791))) (node (node (lf 7748434236364146507923) (lf 981891932425502760) (lf 1098968476817358884) (lf 7748434236364146507923)) (node (lf 63225878437907) (lf 6862945485923151052828) (lf 63225878437907) (lf 63225878437907)) (node (lf 138003407855771) (lf 8265105228598277226574) (lf 138003407855771) (lf 138003407855771)) (node (lf 14093889000144529899614) (lf 115455096930374) (lf 14093889000144529899614) (lf 14093889000144529899614))) (node (node (lf 14698111123) (lf 1008913531129298998) (lf 1098979471933276216) (lf 14698111123)) (node (lf 101717107859607) (lf 1116985074618056744) (lf 101717107859607) (lf 101717107859607)) (node (lf 1990885) (lf 105012756185100) (lf 1990885) (lf 1990885)) (node (lf 3490079) (lf 828755793682972680) (lf 3490079) (lf 3490079))) (node (node (lf 10805813401) (lf 9150287701274697891856) (lf 10805813401) (lf 10805813401)) (node (lf 33539064438813) (lf 8855256905078282829868) (lf 33539064438813) (lf 33539064438813)) (node (lf 138554170441900) (lf 122606552842276) (lf 138554170441900) (lf 138554170441900)) (node (lf 3408215) (lf 7748461250260765179916) (lf 3408215) (lf 3408215)))))) (node (node (node (node (node (lf 90119) (lf 3391835) (lf 76970512056332) (lf 90119)) (node (lf 1008894837687255184) (lf 6715371526736136437776) (lf 1008894837687255184) (lf 1008894837687255184)) (node (lf 8389107765) (lf 8264979109117012951084) (lf 8389107765) (lf 8389107765)) (node (lf 7584210991) (lf 122606552924196) (lf 7584210991) (lf 7584210991))) (node (node (lf 15944059559947) (lf 819734300642795536) (lf 990873288056537108) (lf 15944059559947)) (node (lf 101166412513444) (lf 9150666003643397701648) (lf 101166412513444) (lf 101166412513444)) (node (lf 1974417) (lf 8264961099116549947444) (lf 1974417) (lf 1974417)) (node (lf 16577781975) (lf 1099000916571226162) (lf 16577781975) (lf 16577781975))) (node (node (lf 1946361877) (lf 1134999476013858856) (lf 828753595465138214) (lf 1946361877)) (node (lf 100617462112403) (lf 9297915703657241051164) (lf 100617462112403) (lf 100617462112403)) (node (lf 9224371956382669815962) (lf 9150593980134220103758) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 2105535) (lf 12818645062) (lf 2105535) (lf 2105535))) (node (node (lf 33537319477261) (lf 927848738104918074) (lf 101162049634360) (lf 33537319477261)) (node (lf 135801968320663) (lf 7896017203845363302440) (lf 135801968320663) (lf 135801968320663)) (node (lf 1892547) (lf 105012756267020) (lf 1892547) (lf 1892547)) (node (lf 3260709) (lf 990889780730806280) (lf 3260709) (lf 3260709)))) (node (node (node (lf 1597587) (lf 3178857) (lf 8117513225325939146764) (lf 1597587)) (node (lf 95119098552453) (lf 9150359758868735950864) (lf 95119098552453) (lf 95119098552453)) (node (lf 680003) (lf 8265123224305089069100) (lf 680003) (lf 680003)) (node (lf 8255332435) (lf 860285396503117862) (lf 8255332435) (lf 8255332435))) (node (node (lf 86321394720901) (lf 107212584632344) (lf 747687702123823140) (lf 86321394720901)) (node (lf 1053944578863022218) (lf 6862945483724127797272) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 8929206034056095482002) (lf 8855446060660679245876) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 17249018101) (lf 1004423675531460664) (lf 17249018101) (lf 17249018101))) (node (node (lf 810733704834072708) (lf 1008900885470511148) (lf 801734199140040746) (lf 810733704834072708)) (node (lf 64325255864371) (lf 6862999529118679597084) (lf 64325255864371) (lf 64325255864371)) (node (lf 53332555702301) (lf 81370235961352) (lf 53332555702301) (lf 53332555702301)) (node (lf 8658034801) (lf 115461539561554) (lf 8658034801) (lf 8658034801))) (node (node (lf 121506840682637) (lf 963883583041880142) (lf 120952453644348) (lf 121506840682637)) (node (lf 8120639541) (lf 9297996775047603634216) (lf 8120639541) (lf 8120639541)) (node (lf 1876133) (lf 1098955282677751820) (lf 1876133) (lf 1876133)) (node (lf 3227955) (lf 6979878920) (lf 3227955) (lf 3227955)))) (node (node (node (lf 90169886736517) (lf 3539321) (lf 7748380189865518874644) (lf 90169886736517)) (node (lf 100616656707719) (lf 8043591143241168617488) (lf 100616656707719) (lf 100616656707719)) (node (lf 58829174300683) (lf 1080962874132037678) (lf 58829174300683) (lf 58829174300683)) (node (lf 68727597867061) (lf 860285396771553322) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 13892722831) (lf 878296495806578716) (lf 8117369123332002562084) (lf 13892722831)) (node (lf 95119165653132) (lf 837753097467314200) (lf 95119165653132) (lf 95119165653132)) (node (lf 16577650899) (lf 1080966172667117626) (lf 16577650899) (lf 16577650899)) (node (lf 16846315707) (lf 120959097602108) (lf 16846315707) (lf 16846315707))) (node (node (lf 14429642887) (lf 113262784528430) (lf 990885382684459050) (lf 14429642887)) (node (lf 64324987297813) (lf 1080949679992700956) (lf 64324987297813) (lf 64324987297813)) (node (lf 794719) (lf 14965850120) (lf 794719) (lf 794719)) (node (lf 3285391) (lf 828739301008310280) (lf 3285391) (lf 3285391))) (node (node (lf 10551960966120767406094) (lf 1080987068958376032) (lf 1098989367538040900) (lf 10551960966120767406094)) (node (lf 1116994424628740248) (lf 9150593959243499175976) (lf 1116994424628740248) (lf 1116994424628740248)) (node (lf 13282196226605860044840) (lf 105013293121556) (lf 13282196226605860044840) (lf 13282196226605860044840)) (node (lf 3506497) (lf 666609717644263436) (lf 3506497) (lf 3506497)))) (node (node (node (lf 2885787659) (lf 107212584542232) (lf 828743699994705940) (lf 2885787659)) (node (lf 7046766631) (lf 981863889644388368) (lf 7046766631) (lf 7046766631)) (node (lf 1695823) (lf 123151745384494) (lf 1695823) (lf 1695823)) (node (lf 1117027414004498612) (lf 860288695843356722) (lf 1117027414004498612) (lf 1117027414004498612))) (node (node (lf 5570453523) (lf 92369915854888) (lf 945846087204765732) (lf 5570453523)) (node (lf 368657) (lf 9297996766251510611992) (lf 368657) (lf 368657)) (node (lf 104576584825608357357961290) (lf 1135024762163740748) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 17249050869) (lf 120952655151172) (lf 17249050869) (lf 17249050869))) (node (node (lf 1269787) (lf 927848737702264884) (lf 1098976173398458418) (lf 1269787)) (node (lf 1098979476296319124) (lf 7895981175048344272936) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 1843361) (lf 1004384090159480844) (lf 1843361) (lf 1843361)) (node (lf 3277077) (lf 801730896981164040) (lf 3277077) (lf 3277077))) (node (node (lf 1318945) (lf 9150269686876188377104) (lf 1098993765584797778) (lf 1318945)) (node (lf 855786745484361882) (lf 810742496027377708) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 16980517099) (lf 122605479460884) (lf 16980517099) (lf 16980517099)) (node (lf 3391821) (lf 765688907030675468) (lf 3391821) (lf 3391821))))) (node (node (node (node (lf 1138821) (lf 3375457) (lf 76972793757708) (lf 1138821)) (node (lf 417827) (lf 8264898028930557345808) (lf 417827) (lf 417827)) (node (lf 68723570810909) (lf 963864884029259820) (lf 68723570810909) (lf 68723570810909)) (node (lf 16175194343) (lf 945860936114782244) (lf 16175194343) (lf 16175194343))) (node (node (lf 24740957921293) (lf 927848735286345744) (lf 990873288056553492) (lf 24740957921293)) (node (lf 12349415588) (lf 6346382606463792283672) (lf 12349415588) (lf 12349415588)) (node (lf 6107619411) (lf 8264979113515059462196) (lf 6107619411) (lf 6107619411)) (node (lf 2039929) (lf 101161445654584) (lf 2039929) (lf 2039929))) (node (node (lf 83417800140907063963435012) (lf 878300894926897196) (lf 91264028999718) (lf 83417800140907063963435012)) (node (lf 102816619585683) (lf 774704902915325980) (lf 102816619585683) (lf 102816619585683)) (node (lf 68725987057755) (lf 9150593986731289870426) (lf 68725987057755) (lf 68725987057755)) (node (lf 2056383) (lf 945866978798223434) (lf 2056383) (lf 2056383))) (node (node (lf 51131384569869) (lf 1080971125435793466) (lf 8117477220718175928376) (lf 51131384569869)) (node (lf 9076653869361651826838) (lf 6863008542915004121128) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1925283) (lf 909804096918732812) (lf 1925283) (lf 1925283)) (node (lf 3211559) (lf 101159767834632) (lf 3211559) (lf 3211559)))) (node (node (node (lf 1409359877) (lf 3539307) (lf 6272631656766815633428) (lf 1409359877)) (node (lf 99517413499013) (lf 837748699420803088) (lf 99517413499013) (lf 99517413499013)) (node (lf 5167947781) (lf 9150593961442522431532) (lf 5167947781) (lf 5167947781)) (node (lf 16443662547) (lf 91265841004582) (lf 16443662547) (lf 16443662547))) (node (node (lf 6346382602072256233604) (lf 107212584878104) (lf 765702100633337892) (lf 6346382602072256233604)) (node (lf 3020251149) (lf 9150341748868272947224) (lf 3020251149) (lf 3020251149)) (node (lf 7852417093) (lf 8855274924974350483510) (lf 7852417093) (lf 7852417093)) (node (lf 1153058410315284664) (lf 1099000916973879352) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 1677910023) (lf 1080971124496269356) (lf 7453313361573549899818) (lf 1677910023)) (node (lf 29140480991253) (lf 8855247889082935050268) (lf 29140480991253) (lf 29140480991253)) (node (lf 8389369885) (lf 105014500835336) (lf 8389369885) (lf 8389369885)) (node (lf 1056881) (lf 1099000918718709842) (lf 1056881) (lf 1056881))) (node (node (lf 990879889489084564) (lf 1117005970372755534) (lf 1098989367538040892) (lf 990879889489084564)) (node (lf 8120639513) (lf 1080956277062467624) (lf 8120639513) (lf 8120639513)) (node (lf 7047274535) (lf 1004392886789505044) (lf 7047274535) (lf 7047274535)) (node (lf 3359031) (lf 1098989367538040840) (lf 3359031) (lf 3359031)))) (node (node (node (lf 4765048839) (lf 3244411) (lf 765693305077186580) (lf 4765048839)) (node (lf 819747502366670982) (lf 9297969740255699828752) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 120410416439435) (lf 100060658843694) (lf 120410416439435) (lf 120410416439435)) (node (lf 8389566517) (lf 105014769516586) (lf 8389566517) (lf 8389566517))) (node (node (lf 1187857) (lf 878301993364799516) (lf 7453313358275015016484) (lf 1187857)) (node (lf 3154436111) (lf 1116976278525034520) (lf 3154436111) (lf 3154436111)) (node (lf 1843415) (lf 8265105217603160948794) (lf 1843415) (lf 1843415)) (node (lf 9298289549712696230074) (lf 134148203995196) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 31337759285257) (lf 119859854393390) (lf 990885383489945642) (lf 31337759285257)) (node (lf 101716973740197) (lf 8265069172313467502620) (lf 101716973740197) (lf 101716973740197)) (node (lf 1843423) (lf 115455096930312) (lf 1843423) (lf 1843423)) (node (lf 3211529) (lf 990868890009567240) (lf 3211529) (lf 3211529))) (node (node (lf 1564833) (lf 1135039060579942512) (lf 120953259130948) (lf 1564833)) (node (lf 33539064487979) (lf 9298275998224501112872) (lf 33539064487979) (lf 33539064487979)) (node (lf 8255266859) (lf 81370236370964) (lf 8255266859) (lf 8255266859)) (node (lf 3195205) (lf 738667309266403340) (lf 3195205) (lf 3195205)))) (node (node (node (lf 80396297311661228071944203) (lf 123158389325859) (lf 828743702276407316) (lf 80396297311661228071944203)) (node (lf 3825541157) (lf 1134986279256686608) (lf 3825541157) (lf 3825541157)) (node (lf 16040714443) (lf 1008923970718318638) (lf 16040714443) (lf 16040714443)) (node (lf 8121147507) (lf 105015306387506) (lf 8121147507) (lf 8121147507))) (node (node (lf 12013707411) (lf 837761900606865448) (lf 990882084149575716) (lf 12013707411)) (node (lf 925737) (lf 8265069170114444247064) (lf 925737) (lf 925737)) (node (lf 121510733439179) (lf 1080987063388209228) (lf 121510733439179) (lf 121510733439179)) (node (lf 1153060609606975708) (lf 14966128708) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 3959644171) (lf 1080971125033140276) (lf 9003001997752602951730) (lf 3959644171)) (node (lf 1499191) (lf 810740295393460264) (lf 1499191) (lf 1499191)) (node (lf 827459) (lf 860278797688422412) (lf 827459) (lf 827459)) (node (lf 3424537) (lf 945846087204503560) (lf 3424537) (lf 3424537))) (node (node (lf 6509830173) (lf 702640709794234384) (lf 6509830173) (lf 6509830173)) (node (lf 9224227823600260169882) (lf 8264952087519248678956) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 16175112365) (lf 860280998322323492) (lf 16175112365) (lf 16175112365)) (node (lf 3490127) (lf 9002776796880513089548) (lf 3490127) (lf 3490127))))) (node (node (node (node (lf 1138823) (lf 3490145) (lf 990868890010025996) (lf 1138823)) (node (lf 1466531) (lf 774698303832293392) (lf 1466531) (lf 1466531)) (node (lf 499769) (lf 1116987273641558060) (lf 499769) (lf 499769)) (node (lf 1974385) (lf 990882084351082532) (lf 1974385) (lf 1974385))) (node (node (lf 42334217805837) (lf 1080953530431176720) (lf 9002920916466635718676) (lf 42334217805837)) (node (lf 90067113590792198824411146) (lf 8264843990133075312664) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 102158438020456222074355730) (lf 981883680853688372) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 13872528070710259515496) (lf 909832140437930040) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 86321931657349) (lf 837764099630121004) (lf 945847186716393510) (lf 86321931657349)) (node (lf 8929061901273753084066) (lf 9297933718055750565916) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 6241869853) (lf 9298240000213807661152) (lf 6241869853) (lf 6241869853)) (node (lf 1958111) (lf 1004423676739420234) (lf 1958111) (lf 1958111))) (node (node (lf 85837127663781805736280076) (lf 117660831105100) (lf 990893080071340088) (lf 85837127663781805736280076)) (node (lf 31339772813337) (lf 8855256902879259574312) (lf 31339772813337) (lf 31339772813337)) (node (lf 1876069) (lf 1004418175020449804) (lf 1876069) (lf 1876069)) (node (lf 3162411) (lf 1098979471933243400) (lf 3162411) (lf 3162411)))) (node (node (node (lf 2483134469) (lf 3195253) (lf 738671707312914452) (lf 2483134469)) (node (lf 8412490009117514285188) (lf 1008885487811018768) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 12027664488512300269574) (lf 9298276000423524368428) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 16846315731) (lf 909832139229970470) (lf 16846315731) (lf 16846315731))) (node (node (lf 774704907278172292) (lf 981891931351760920) (lf 7748398213060121411620) (lf 774704907278172292)) (node (lf 4094009381) (lf 6715389545532692463640) (lf 4094009381) (lf 4094009381)) (node (lf 6241689621) (lf 8265069186607118663734) (lf 6241689621) (lf 6241689621)) (node (lf 8255266875) (lf 12818366524) (lf 8255266875) (lf 8255266875))) (node (node (lf 5838659591) (lf 107214463729710) (lf 93463186473002) (lf 5838659591)) (node (lf 33538930286613) (lf 837755297698627612) (lf 33538930286613) (lf 33538930286613)) (node (lf 139103053766813) (lf 101161445556232) (lf 139103053766813) (lf 139103053766813)) (node (lf 17249050849) (lf 1098999268176199772) (lf 17249050849) (lf 17249050849))) (node (node (lf 270363) (lf 1080981571400237142) (lf 120953259130940) (lf 270363)) (node (lf 101717107875993) (lf 8265069178910537269288) (lf 101717107875993) (lf 101717107875993)) (node (lf 16040911015) (lf 860285395295158292) (lf 16040911015) (lf 16040911015)) (node (lf 3359035) (lf 1098999263142838280) (lf 3359035) (lf 3359035)))) (node (node (node (lf 22541666230281) (lf 3441021) (lf 6789203541226405904404) (lf 22541666230281)) (node (lf 1035927981061849222) (lf 9150404794865009737744) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 1053962173196812426) (lf 1135007169977434158) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 139104664576181) (lf 909820589593149482) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 10805715085) (lf 927848736091652124) (lf 90164517371940) (lf 10805715085)) (node (lf 7583686701) (lf 8264952076524132401176) (lf 7583686701) (lf 7583686701)) (node (lf 16711868569) (lf 8855446063959214129210) (lf 16711868569) (lf 16711868569)) (node (lf 14020102025499227619388) (lf 14965850180) (lf 14020102025499227619388) (lf 14020102025499227619388))) (node (node (lf 10330428900450345598984) (lf 131954482479150) (lf 9002839868166017318962) (lf 10330428900450345598984)) (node (lf 134702322573477) (lf 9298140883638609985564) (lf 134702322573477) (lf 134702322573477)) (node (lf 1843297) (lf 122610311200776) (lf 1843297) (lf 1843297)) (node (lf 3326217) (lf 81367887151112) (lf 3326217) (lf 3326217))) (node (node (lf 1564827) (lf 6346364587667236257808) (lf 990907372917112902) (lf 1564827)) (node (lf 32439015923739) (lf 94563100639276) (lf 32439015923739) (lf 32439015923739)) (node (lf 2056427) (lf 1004413777510744084) (lf 2056427) (lf 2056427)) (node (lf 3211591) (lf 738667311682322444) (lf 3211591) (lf 3211591)))) (node (node (node (lf 13624254603) (lf 756694357259911184) (lf 909808493555843092) (lf 13624254603)) (node (lf 57728185999397) (lf 8855401004873196158992) (lf 57728185999397) (lf 57728185999397)) (node (lf 1843407) (lf 1135026961187029038) (lf 1843407) (lf 1843407)) (node (lf 7986798679) (lf 909824987639660594) (lf 7986798679) (lf 7986798679))) (node (node (lf 12013756563) (lf 963862690173468712) (lf 9002956954059747770404) (lf 12013756563)) (node (lf 32439284441139) (lf 756690502392545308) (lf 32439284441139) (lf 32439284441139)) (node (lf 121510733373595) (lf 1135039055815114828) (lf 121510733373595) (lf 121510733373595)) (node (lf 1007735) (lf 111063492804678) (lf 1007735) (lf 1007735))) (node (node (lf 12550643867) (lf 927848737836482614) (lf 945857082320977976) (lf 12550643867)) (node (lf 11437512781245968597014) (lf 963862685005758504) (lf 11437512781245968597014) (lf 11437512781245968597014)) (node (lf 106994141370981130044981282) (lf 860288693293219852) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3522845) (lf 828753594659684360) (lf 3522845) (lf 3522845))) (node (node (lf 270353) (lf 702640711807500304) (lf 270353) (lf 270353)) (node (lf 8389107771) (lf 819749695282135084) (lf 8389107771) (lf 8389107771)) (node (lf 1135039063198040236) (lf 828752497765449764) (lf 1135039063198040236) (lf 1135039063198040236)) (node (lf 3391829) (lf 828739301277106188) (lf 3391829) (lf 3391829))))) (node (node (node (node (lf 1204363) (lf 3195235) (lf 7748542315054057996300) (lf 1204363)) (node (lf 88255274378863047984037892) (lf 774698305845559312) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1597507) (lf 8265069181109560524844) (lf 1597507) (lf 1597507)) (node (lf 2105585) (lf 1098983323445657636) (lf 2105585) (lf 2105585))) (node (node (lf 81000834017453136398098436) (lf 878287699444989976) (lf 990873288862040084) (lf 81000834017453136398098436)) (node (lf 102815948431499) (lf 6346436649659320827928) (lf 102815948431499) (lf 102815948431499)) (node (lf 1089990970954113218) (lf 8043708256622689763380) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 13872528070710125199416) (lf 945857083193573432) (lf 13872528070710125199416) (lf 13872528070710125199416))) (node (node (lf 6641530511650192507012) (lf 927836092177694764) (lf 990883183661203494) (lf 6641530511650192507012)) (node (lf 1482805) (lf 1008892084880785436) (lf 1482805) (lf 1482805)) (node (lf 6510321741) (lf 105012755791880) (lf 6510321741) (lf 6510321741)) (node (lf 8658067577) (lf 1099000918181838922) (lf 8658067577) (lf 8658067577))) (node (node (lf 121506572230805) (lf 131952334995532) (lf 120952453627964) (lf 121506572230805)) (node (lf 8120639543) (lf 7896044225443127574568) (lf 8120639543) (lf 8120639543)) (node (lf 7852564549) (lf 105012756545548) (lf 7852564549) (lf 7852564549)) (node (lf 3359023) (lf 134148203708424) (lf 3359023) (lf 3359023)))) (node (node (node (lf 4630814725) (lf 3408249) (lf 9002749779680795328532) (lf 4630814725)) (node (lf 30239724216359) (lf 6715425569931664982032) (lf 30239724216359) (lf 30239724216359)) (node (lf 50033081294923) (lf 927840484519739438) (lf 50033081294923) (lf 50033081294923)) (node (lf 2007157) (lf 105014501376038) (lf 2007157) (lf 2007157))) (node (node (lf 5301739535) (lf 1135014318682636312) (lf 6789203550022498926628) (lf 5301739535)) (node (lf 95119232770189) (lf 8855211858086892765208) (lf 95119232770189) (lf 95119232770189)) (node (lf 1531287651154952212) (lf 9150593966940080570422) (lf 1531287651154952212) (lf 1531287651154952212)) (node (lf 16980599019) (lf 122609103093820) (lf 16980599019) (lf 16980599019))) (node (node (lf 12282175639) (lf 107214866432046) (lf 1098971775351881770) (lf 12282175639)) (node (lf 64325255864341) (lf 9297996768450533867548) (lf 64325255864341) (lf 64325255864341)) (node (lf 1135030266232520860) (lf 12818350088) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 3187075) (lf 134155384815720) (lf 3187075) (lf 3187075))) (node (node (lf 221207) (lf 1080983770423492698) (lf 120952453644356) (lf 221207)) (node (lf 136901614280873) (lf 9150548923247225389096) (lf 136901614280873) (lf 136901614280873)) (node (lf 66528037642341) (lf 828743701672427540) (lf 66528037642341) (lf 66528037642341)) (node (lf 3350935) (lf 666609714691473420) (lf 3350935) (lf 3350935)))) (node (node (node (lf 9740061028098481635332) (lf 3383707) (lf 7748434233061047418900) (lf 9740061028098481635332)) (node (lf 22542605918217) (lf 8855274904083629555728) (lf 22542605918217) (lf 22542605918217)) (node (lf 51132458688525) (lf 1080966172666970158) (lf 51132458688525) (lf 51132458688525)) (node (lf 139104664461493) (lf 1004423674591936554) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 1812111379) (lf 1080971123422527516) (lf 990882084149493796) (lf 1812111379)) (node (lf 385041) (lf 8855256894083166552088) (lf 385041) (lf 385041)) (node (lf 136354475983000) (lf 1008919572671742028) (lf 136354475983000) (lf 136354475983000)) (node (lf 14020102025498824769596) (lf 115461539381316) (lf 14020102025498824769596) (lf 14020102025498824769596))) (node (node (lf 10805780629) (lf 138551552344110) (lf 990889780730888242) (lf 10805780629)) (node (lf 134702591025301) (lf 9298239962830412316700) (lf 134702591025301) (lf 134702591025301)) (node (lf 1585337444088922144) (lf 134148203995144) (lf 1585337444088922144) (lf 1585337444088922144)) (node (lf 3244301) (lf 81370839941128) (lf 3244301) (lf 3244301))) (node (node (lf 1826967) (lf 684626313297985552) (lf 990902975675990090) (lf 1826967)) (node (lf 102816351084699) (lf 1116987273641312300) (lf 102816351084699) (lf 102816351084699)) (node (lf 16040943787) (lf 990873288258060308) (lf 16040943787) (lf 16040943787)) (node (lf 3342663) (lf 747674507984289804) (lf 3342663) (lf 3342663)))) (node (node (node (lf 13624369291) (lf 89619861717008) (lf 1098959680723976212) (lf 13624369291)) (node (lf 7046766601) (lf 9298140877041540218896) (lf 7046766601) (lf 7046766601)) (node (lf 15101190289) (lf 1117024657037197358) (lf 15101190289) (lf 15101190289)) (node (lf 16712130775) (lf 990889780932476978) (lf 16712130775) (lf 16712130775))) (node (node (lf 1220629) (lf 1008898686447255592) (lf 765703200144965670) (lf 1220629)) (node (lf 92487031319406406334308386) (lf 756690504405811228) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 9224371956933029675210) (lf 8265123242996786741326) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 2105595) (lf 122609640030278) (lf 2105595) (lf 2105595))) (node (node (lf 12550627467) (lf 1080971125167358006) (lf 101159767932984) (lf 12550627467)) (node (lf 135802102669479) (lf 1134999473395974184) (lf 135802102669479) (lf 135802102669479)) (node (lf 1876163) (lf 122604942229516) (lf 1876163) (lf 1876163)) (node (lf 3522847) (lf 93462515236872) (lf 3522847) (lf 3522847))) (node (node (lf 10805813393) (lf 9297861653864642740240) (lf 10805813393) (lf 10805813393)) (node (lf 68723570860077) (lf 9150404810258172526636) (lf 68723570860077) (lf 68723570860077)) (node (lf 138554573095084) (lf 105014366863396) (lf 138554573095084) (lf 138554573095084)) (node (lf 3424599) (lf 8117396131735627300876) (lf 3424599) (lf 3424599)))))) (node (node (node (node (node (lf 155659) (lf 3440987) (lf 909804095509331980) (lf 155659)) (node (lf 303139) (lf 6862945479326081286160) (lf 303139) (lf 303139)) (node (lf 4094009373) (lf 8855274919476792344620) (lf 4094009373) (lf 4094009373)) (node (lf 7449960527) (lf 909832139095752740) (lf 7449960527) (lf 7449960527))) (node (node (lf 42332338626571) (lf 878301992559493136) (lf 81370840334356) (lf 42332338626571)) (node (lf 11342758052) (lf 9298239956233342550032) (lf 11342758052) (lf 11342758052)) (node (lf 16175079569) (lf 8855256909476329340980) (lf 16175079569) (lf 16175079569)) (node (lf 16577781943) (lf 105015708975160) (lf 16577781943) (lf 16577781943))) (node (node (lf 3556974613) (lf 94568939110444) (lf 828753595599355942) (lf 3556974613)) (node (lf 133602945179827) (lf 774704900902060060) (lf 133602945179827) (lf 133602945179827)) (node (lf 1810525) (lf 8265123247394833252438) (lf 1810525) (lf 1810525)) (node (lf 2056439) (lf 134153237332038) (lf 2056439) (lf 2056439))) (node (node (lf 33537050976269) (lf 963877535123947578) (lf 1098979471933341752) (lf 33537050976269)) (node (lf 7010591510958326464662) (lf 8264952085320225423400) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1892515) (lf 76972189859852) (lf 1892515) (lf 1892515)) (node (lf 3309861) (lf 1098976173398310920) (lf 3309861) (lf 3309861)))) (node (node (node (lf 7158066364012550996100) (lf 3211625) (lf 9002956940865608237068) (lf 7158066364012550996100)) (node (lf 125905692598437) (lf 9297933711458680799248) (lf 125905692598437) (lf 125905692598437)) (node (lf 1663171) (lf 8855419034664868462636) (lf 1663171) (lf 1663171)) (node (lf 7718199347) (lf 860288695038050342) (lf 7718199347) (lf 7718199347))) (node (node (lf 95117487743109) (lf 878301993096364056) (lf 747687702660694052) (lf 95117487743109)) (node (lf 1417261) (lf 7895963151853741735960) (lf 1417261) (lf 1417261)) (node (lf 6241804357) (lf 9298167918430513791028) (lf 6241804357) (lf 6241804357)) (node (lf 141303956283577) (lf 105015709335608) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 810733705035423876) (lf 1008913530458210348) (lf 9002812842170206535722) (lf 810733705035423876)) (node (lf 33538661834789) (lf 810733699934355484) (lf 33538661834789) (lf 33538661834789)) (node (lf 68725987057693) (lf 122605478772744) (lf 68725987057693) (lf 68725987057693)) (node (lf 8658034785) (lf 115455701016658) (lf 8658034785) (lf 8658034785))) (node (node (lf 121506572181645) (lf 981897981551394894) (lf 6979895356) (lf 121506572181645)) (node (lf 66524279119897) (lf 963862685006004264) (lf 66524279119897) (lf 66524279119897)) (node (lf 16443547813) (lf 1099000914021089292) (lf 16443547813) (lf 16443547813)) (node (lf 3309875) (lf 134148203773960) (lf 3309875) (lf 3309875)))) (node (node (node (lf 1105927) (lf 3162491) (lf 8117315071340380995604) (lf 1105927)) (node (lf 127005875314855) (lf 8264952072126085890064) (lf 127005875314855) (lf 127005875314855)) (node (lf 99739700883462732043010058) (lf 1116991671687872558) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 8121131109) (lf 860288695306485802) (lf 8121131109) (lf 8121131109))) (node (node (lf 13892706443) (lf 89620667023388) (lf 9002812838871671652388) (lf 13892706443)) (node (lf 3154468903) (lf 83567984361496) (lf 3154468903) (lf 3154468903)) (node (lf 14430134423) (lf 1116994970222952506) (lf 14430134423) (lf 14430134423)) (node (lf 16846250203) (lf 122610311200828) (lf 16846250203) (lf 16846250203))) (node (node (lf 14429905047) (lf 117658683621422) (lf 8117477213021594533930) (lf 14429905047)) (node (lf 93089501971846011145191444) (lf 1116978477548535836) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 778331) (lf 111063492804616) (lf 778331) (lf 778331)) (node (lf 3293443) (lf 76969840574472) (lf 3293443) (lf 3293443))) (node (node (lf 1319067) (lf 1117015865977405536) (lf 990907372917112900) (lf 1319067)) (node (lf 1116994424628641944) (lf 9298167911833444024360) (lf 1116994424628641944) (lf 1116994424628641944)) (node (lf 13282196226605860028456) (lf 81370236354580) (lf 13282196226605860028456) (lf 13282196226605860028456)) (node (lf 3522881) (lf 9002677717688710758412) (lf 3522881) (lf 3522881)))) (node (node (node (lf 5033271307) (lf 13086851107) (lf 7453313349478921994260) (lf 5033271307)) (node (lf 31338833174537) (lf 1008885487811264528) (lf 31338833174537) (lf 31338833174537)) (node (lf 61028197556295) (lf 131948912148526) (lf 61028197556295) (lf 61028197556295)) (node (lf 1135041812513980596) (lf 1004403883919212594) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 82814444134824463330082835) (lf 107213658374184) (lf 990882084149559332) (lf 82814444134824463330082835)) (node (lf 925741) (lf 1008889885857775640) (lf 925741) (lf 925741)) (node (lf 104575551798932480008470554) (lf 1008926169741606988) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 141304224719069) (lf 122610311200836) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 3959660571) (lf 963877534721294388) (lf 1098976173398474802) (lf 3959660571)) (node (lf 9002839869819446395028) (lf 8264916056523206393896) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 843877) (lf 860277698176778252) (lf 843877) (lf 843877)) (node (lf 3293461) (lf 828752495148040200) (lf 3293461) (lf 3293461))) (node (node (lf 2214830105) (lf 9297843639466133225488) (lf 1098999263142936668) (lf 2214830105)) (node (lf 1126004372998078634) (lf 7600869300864496861228) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 16175161517) (lf 1098983322371915796) (lf 16175161517) (lf 16175161517)) (node (lf 3359055) (lf 765688907164893196) (lf 3359055) (lf 3359055))))) (node (node (node (node (lf 1204357) (lf 3408225) (lf 1098955282677465100) (lf 1204357)) (node (lf 1351843) (lf 8855193839290336739344) (lf 1351843) (lf 1351843)) (node (lf 95509714816837451367415836) (lf 981879282807177260) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (node (lf 16040943823) (lf 945846088077295652) (lf 16040943823) (lf 16040943823))) (node (node (lf 42333143965709) (lf 963877532305375248) (lf 1098959680724058132) (lf 42333143965709)) (node (lf 1400875) (lf 702645107840745496) (lf 1400875) (lf 1400875)) (node (lf 7718232147) (lf 8855274923874838855732) (lf 7718232147) (lf 7718232147)) (node (lf 66528440393833) (lf 122607895085112) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 86321931657363) (lf 819749693805658147) (lf 909818389160493094) (lf 86321931657363)) (node (lf 133603213631667) (lf 8264916049926136627228) (lf 133603213631667) (lf 133603213631667)) (node (lf 53332555816989) (lf 9298167939321234718810) (lf 53332555816989) (lf 53332555816989)) (node (lf 2023663) (lf 1004418179181199434) (lf 2023663) (lf 2023663))) (node (node (lf 85835946946058649289785356) (lf 1116999922454822970) (lf 909828286778523704) (lf 85835946946058649289785356)) (node (lf 9076653868811560468630) (lf 819747496258879528) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1990851) (lf 1004413776973873164) (lf 1990851) (lf 1990851)) (node (lf 3227943) (lf 945857082320945160) (lf 3227943) (lf 3227943)))) (node (node (node (lf 2483101701) (lf 3285391) (lf 6567779561946705330196) (lf 2483101701)) (node (lf 125906229502117) (lf 79169937850384) (lf 125906229502117) (lf 125906229502117)) (node (lf 11953940561512599404548) (lf 9298167914032467279916) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 16443662515) (lf 122606687125542) (lf 16443662515) (lf 16443662515))) (node (node (lf 702640716170477700) (lf 927848735823216664) (lf 765702101170208804) (lf 702640716170477700)) (node (lf 33538124898341) (lf 9297915701458217795608) (lf 33538124898341) (lf 33538124898341)) (node (lf 5570600981) (lf 1008906378532192310) (lf 5570600981) (lf 5570600981)) (node (lf 2056315) (lf 12818350140) (lf 2056315) (lf 2056315))) (node (node (lf 3691192343) (lf 1116987276527599660) (lf 8117396148228301717546) (lf 3691192343)) (node (lf 64324987412517) (lf 9297969746852769595420) (lf 64324987412517) (lf 64324987412517)) (node (lf 68725718491165) (lf 105014769303560) (lf 68725718491165) (lf 68725718491165)) (node (lf 1056865) (lf 120959097700444) (lf 1056865) (lf 1056865))) (node (node (lf 990879889489084556) (lf 1135020368882270286) (lf 990907372917112892) (lf 990879889489084556)) (node (lf 101717107974313) (lf 1116985074618302504) (lf 101717107974313) (lf 101717107974313)) (node (lf 7449927751) (lf 860278798225293332) (lf 7449927751) (lf 7449927751)) (node (lf 3424567) (lf 990907372917112840) (lf 3424567) (lf 3424567)))) (node (node (node (lf 11208351879) (lf 3375485) (lf 7453250299084138692628) (lf 11208351879)) (node (lf 1035927981128999074) (lf 819734302119346192) (lf 1035927981128999074) (lf 1035927981128999074)) (node (lf 1053962173398212802) (lf 1008906378532012078) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 112434676557187077582389300) (lf 93464864260138) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 1140973577) (lf 837759151358033948) (lf 8117396144929766834212) (lf 1140973577)) (node (lf 11142328842320922066958) (lf 1134990677302951960) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 15101255833) (lf 8855401027962940342330) (lf 15101255833) (lf 15101255833)) (node (lf 2072701) (lf 134155384815676) (lf 2072701) (lf 2072701))) (node (node (lf 10330320810210796666888) (lf 123156241842222) (lf 9003001993354556440618) (lf 10330320810210796666888)) (node (lf 101716973740181) (lf 8265105201110486532124) (lf 101716973740181) (lf 101716973740181)) (node (lf 1827035) (lf 122609640030216) (lf 1827035) (lf 1827035)) (node (lf 3227913) (lf 738671705165299720) (lf 3227913) (lf 3227913))) (node (node (lf 1826977) (lf 1135043458626453624) (lf 1098999263142838340) (lf 1826977)) (node (lf 33539064487963) (lf 810742494416715820) (lf 33539064487963) (lf 33539064487963)) (node (lf 7181262891) (lf 122605479182356) (lf 7181262891) (lf 7181262891)) (node (lf 3293509) (lf 738667309400621068) (lf 3293509) (lf 3293509)))) (node (node (node (lf 9597722763) (lf 878285499884830736) (lf 9002839851673342902292) (lf 9597722763)) (node (lf 2751766537) (lf 7896134284241535614992) (lf 2751766537) (lf 2751766537)) (node (lf 13893197967) (lf 1080981565829988398) (lf 13893197967) (lf 13893197967)) (node (lf 8121147495) (lf 97862910771250) (lf 8121147495) (lf 8121147495))) (node (node (lf 14161191059) (lf 878304193193394216) (lf 1098968476817080356) (lf 14161191059)) (node (lf 925713) (lf 8265123213309972791320) (lf 925713) (lf 925713)) (node (lf 138003542139091) (lf 1117015860944044108) (lf 138003542139091) (lf 138003542139091)) (node (lf 1056891) (lf 134153237332036) (lf 1056891) (lf 1056891))) (node (node (lf 6107389979) (lf 1135014320561684532) (lf 1098976173398753330) (lf 6107389979)) (node (lf 31339772796967) (lf 819747494782418984) (lf 31339772796967) (lf 31339772796967)) (node (lf 876647) (lf 860280996711710732) (lf 876647) (lf 876647)) (node (lf 3490073) (lf 990882084149297160) (lf 3490073) (lf 3490073))) (node (node (lf 2214797329) (lf 6641530507245635469328) (lf 2214797329) (lf 2214797329)) (node (lf 4094124085) (lf 8855247897879028072492) (lf 4094124085) (lf 4094124085)) (node (lf 16980517037) (lf 860285396368900132) (lf 16980517037) (lf 16980517037)) (node (lf 3162451) (lf 801717703512834060) (lf 3162451) (lf 3162451))))) (node (node (node (node (lf 1204359) (lf 3514795) (lf 76972793823244) (lf 1204359)) (node (lf 1351717) (lf 6641602564839673528336) (lf 1351717) (lf 1351717)) (node (lf 499745) (lf 1135001672419475500) (lf 499745) (lf 499745)) (node (lf 7584211049) (lf 1004423674189283364) (lf 7584211049) (lf 7584211049))) (node (node (lf 80999653353768227677749252) (lf 1080971122617221136) (lf 8117513229723985657876) (lf 80999653353768227677749252)) (node (lf 90068884532267570048622626) (lf 8855139800492854706200) (lf 90068884532267570048622626) (lf 90068884532267570048622626)) (node (lf 133605361377491) (lf 1008905279020564532) (lf 133605361377491) (lf 133605361377491)) (node (lf 13872528070710259515448) (lf 909828286174543928) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 99516339658901) (lf 878304193461829676) (lf 990883183661187110) (lf 99516339658901)) (node (lf 8929043885775664726162) (lf 810733698323693596) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 68725718605901) (lf 9298276029010826690656) (lf 68725718605901) (lf 68725718605901)) (node (lf 1958079) (lf 111063493050442) (lf 1958079) (lf 1958079))) (node (node (lf 85837127663780156267462668) (lf 119859854393420) (lf 9003002001051137835064) (lf 85837127663780156267462668)) (node (lf 66524279136309) (lf 9150404808059149271080) (lf 66524279136309) (lf 66524279136309)) (node (lf 7852597349) (lf 990896930777956364) (lf 7852597349) (lf 7852597349)) (node (lf 3195179) (lf 4563894280) (lf 3195179) (lf 3195179)))) (node (node (node (lf 4630618117) (lf 3277173) (lf 738671707447132180) (lf 4630618117)) (node (lf 8412526037914533249156) (lf 1080943082922688528) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 12027736546106338197510) (lf 819754091852234798) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 16846315699) (lf 945860936248999974) (lf 16846315699) (lf 16846315699))) (node (node (lf 774704907479523460) (lf 1008913529116033048) (lf 8117333094534983532580) (lf 774704907479523460)) (node (lf 3020201997) (lf 6862963498122637312024) (lf 3020201997) (lf 3020201997)) (node (lf 7852498965) (lf 8855401025763917086774) (lf 7852498965) (lf 7852498965)) (node (lf 8255135803) (lf 14965850172) (lf 8255135803) (lf 8255135803))) (node (node (lf 5838921751) (lf 100066497314862) (lf 909820588183748650) (lf 5838921751)) (node (lf 64325524332597) (lf 8264979100320919928860) (lf 64325524332597) (lf 64325524332597)) (node (lf 139103322218653) (lf 122607894986760) (lf 139103322218653) (lf 139103322218653)) (node (lf 17249018097) (lf 1099000919389798492) (lf 17249018097) (lf 17249018097))) (node (node (lf 270359) (lf 1117010368419266646) (lf 1098999263142838332) (lf 270359)) (node (lf 136901614297257) (lf 8043744278822639026216) (lf 136901614297257) (lf 136901614297257)) (node (lf 16577781927) (lf 801722103908155412) (lf 16577781927) (lf 16577781927)) (node (lf 3391803) (lf 6051198665889813790732) (lf 3391803) (lf 3391803)))) (node (node (node (lf 79790579942186610048679940) (lf 3506557) (lf 801722101559345172) (lf 79790579942186610048679940)) (node (lf 1384489) (lf 9297978747454954586128) (lf 1384489) (lf 1384489)) (node (lf 8634058124478159274122) (lf 102259682132014) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 139104933028069) (lf 1004413778987139114) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 87970662170764) (lf 963877533110681628) (lf 90164651589668) (lf 87970662170764)) (node (lf 385065) (lf 8855247886883911794712) (lf 385065) (lf 385065)) (node (lf 2040033) (lf 9298167921729048674362) (lf 2040033) (lf 2040033)) (node (lf 114852675792889672658288700) (lf 111063492804676) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 10330428900450345582600) (lf 136350381572142) (lf 97861098766386) (lf 10330428900450345582600)) (node (lf 134702322573461) (lf 8855446047466539712540) (lf 134702322573461) (lf 134702322573461)) (node (lf 1585337444088922204) (lf 12818645000) (lf 1585337444088922204) (lf 1585337444088922204)) (node (lf 3522827) (lf 81368424022024) (lf 3522827) (lf 3522827))) (node (node (lf 1826971) (lf 684626311284719632) (lf 1098999263142838342) (lf 1826971)) (node (lf 67623924949035) (lf 981879282806931500) (lf 67623924949035) (lf 67623924949035)) (node (lf 1925323) (lf 945860935041040404) (lf 1925323) (lf 1925323)) (node (lf 3227975) (lf 9002749775282748817420) (lf 3227975) (lf 3227975)))) (node (node (node (lf 11476787339) (lf 878294295977984016) (lf 945837291111677972) (lf 11476787339)) (node (lf 57727112224777) (lf 9298122862643030704144) (lf 57727112224777) (lf 57727112224777)) (node (lf 1974479) (lf 1080987063388209198) (lf 1974479) (lf 1974479)) (node (lf 7986667575) (lf 945860937054306354) (lf 7986667575) (lf 7986667575))) (node (node (lf 14161240211) (lf 963877533915988008) (lf 990882084955062308) (lf 14161240211)) (node (lf 32439150206995) (lf 6641584557038233780252) (lf 32439150206995) (lf 32439150206995)) (node (lf 138003407855819) (lf 1135043453861691468) (lf 138003407855819) (lf 138003407855819)) (node (lf 1007711) (lf 122609103093830) (lf 1007711) (lf 1007711))) (node (node (lf 14698127515) (lf 963877534855512118) (lf 990893079265771576) (lf 14698127515)) (node (lf 101717107957927) (lf 1008898681950552104) (lf 101717107957927) (lf 101717107957927)) (node (lf 1892581) (lf 828739303625916428) (lf 1892581) (lf 1892581)) (node (lf 3359007) (lf 91263491948552) (lf 3359007) (lf 3359007))) (node (node (lf 6509830161) (lf 8264843985735028801552) (lf 6509830161) (lf 6509830161)) (node (lf 33539064504349) (lf 7896026213243641315372) (lf 33539064504349) (lf 33539064504349)) (node (lf 131957100675244) (lf 1004403882979688484) (lf 131957100675244) (lf 131957100675244)) (node (lf 3424597) (lf 828739301813977100) (lf 3424597) (lf 3424597))))) (node (node (node (node (lf 1335435) (lf 3228003) (lf 8117477196528920117260) (lf 1335435)) (node (lf 88255274414891845003001860) (lf 7895981161854204739600) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 565315) (lf 8855364991469339918380) (lf 565315) (lf 565315)) (node (lf 1990771) (lf 1098968476817285156) (lf 1990771) (lf 1990771))) (node (node (lf 86321394720907) (lf 878294296514854936) (lf 9003001981259928535060) (lf 86321394720907)) (node (lf 837764100167843978) (lf 756688303369289752) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 981902380672499858) (lf 8265105214304626065460) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 16712130805) (lf 1004418177973239864) (lf 16712130805) (lf 16712130805))) (node (node (lf 702645114753925252) (lf 927848737165393964) (lf 9002956955159259398182) (lf 702645114753925252)) (node (lf 33538930286643) (lf 1080949679992455196) (lf 33538930286643) (lf 33538930286643)) (node (lf 8389402717) (lf 76972189384712) (lf 8389402717) (lf 8389402717)) (node (lf 8658067569) (lf 990907379560972370) (lf 8658067569) (lf 8658067569))) (node (node (lf 121506572230797) (lf 131954482479180) (lf 6979878972) (lf 121506572230797)) (node (lf 66524279136281) (lf 8264979106917989695528) (lf 66524279136281) (lf 66524279136281)) (node (lf 7852564517) (lf 76972794044428) (lf 7852564517) (lf 7852564517)) (node (lf 3244337) (lf 111055641018376) (lf 3244337) (lf 3244337)))) (node (node (node (lf 10000375941) (lf 3424633) (lf 6272640663966070390804) (lf 10000375941)) (node (lf 30239724199943) (lf 6862999522521609830416) (lf 30239724199943) (lf 30239724199943)) (node (lf 58829174317131) (lf 963869282075574318) (lf 58829174317131) (lf 58829174317131)) (node (lf 8121131123) (lf 122606687420454) (lf 8121131123) (lf 8121131123))) (node (node (lf 5301985295) (lf 756694358065217564) (lf 801730897652367396) (lf 5301985295)) (node (lf 11611234469) (lf 9150359763266782461976) (lf 11611234469) (lf 11611234469)) (node (lf 1761367) (lf 9150666024534118629430) (lf 1761367) (lf 1761367)) (node (lf 16980599003) (lf 115461539381308) (lf 16980599003) (lf 16980599003))) (node (node (lf 12282159251) (lf 10939367470) (lf 990885382684442666) (lf 12282159251)) (node (lf 33538661720085) (lf 963856087936237596) (lf 33538661720085) (lf 33538661720085)) (node (lf 1135030266232520860) (lf 6375899144) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 3195139) (lf 666609712007053320) (lf 3195139) (lf 3195139))) (node (node (lf 221199) (lf 1117012567442522202) (lf 945866977925742660) (lf 221199)) (node (lf 136901614182553) (lf 9298122875837170237480) (lf 136901614182553) (lf 136901614182553)) (node (lf 108807751488355205487820840) (lf 1004403881905946644) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (node (lf 3375425) (lf 666609715228344332) (lf 3375425) (lf 3375425)))) (node (node (node (lf 9740061028098951421958) (lf 3408255) (lf 9002812830075578630164) (lf 9740061028098951421958)) (node (lf 57727112241189) (lf 9150422809263519252496) (lf 57727112241189) (lf 57727112241189)) (node (lf 51132458639373) (lf 1135009369000722478) (lf 51132458639373) (lf 51132458639373)) (node (lf 1135043461982863588) (lf 105014769811498) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 3422724115) (lf 1116999920441557020) (lf 90166933291044) (lf 3422724115)) (node (lf 925743) (lf 9150404799263056248856) (lf 925743) (lf 925743)) (node (lf 51133398278219) (lf 981902372551442508) (lf 51133398278219) (lf 51133398278219)) (node (lf 16980599029) (lf 115455096930372) (lf 16980599029) (lf 16980599029))) (node (node (lf 12416393365) (lf 878301994975412276) (lf 97863514685490) (lf 12416393365)) (node (lf 134702322458773) (lf 9298275991627431346204) (lf 134702322458773) (lf 134702322458773)) (node (lf 1843421) (lf 134155384815624) (lf 1843421) (lf 1843421)) (node (lf 3293453) (lf 1098959680723648520) (lf 3293453) (lf 3293453))) (node (node (lf 1564815) (lf 7600743184681767469072) (lf 9003002010946742485066) (lf 1564815)) (node (lf 138001260109995) (lf 1135001672419229740) (lf 138001260109995) (lf 138001260109995)) (node (lf 16846250187) (lf 1004423673115541524) (lf 16846250187) (lf 16846250187)) (node (lf 3162443) (lf 6567806579146423091212) (lf 3162443) (lf 3162443)))) (node (node (node (lf 13624500363) (lf 107212047761424) (lf 81368558632980) (lf 13624500363)) (node (lf 57728185999369) (lf 8855446040869469945872) (lf 57728185999369) (lf 57728185999369)) (node (lf 16174932113) (lf 1135039055815114798) (lf 16174932113) (lf 16174932113)) (node (lf 16712130743) (lf 1004423675128807474) (lf 16712130743) (lf 16712130743))) (node (node (lf 1677893651) (lf 1008913530189774888) (lf 765703200681836582) (lf 1677893651)) (node (lf 92487031301390908245950482) (lf 8264898035527627112476) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 8191345281055680184474) (lf 9150566958536455831630) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 2105591) (lf 120959097602118) (lf 2105591) (lf 2105591))) (node (node (lf 14698111115) (lf 1116999922186387510) (lf 909828284765208632) (lf 14698111115)) (node (lf 135802102669463) (lf 6715425583125804515368) (lf 135802102669463) (lf 135802102669463)) (node (lf 1876131) (lf 105012756250636) (lf 1876131) (lf 1876131)) (node (lf 3178789) (lf 93463052107784) (lf 3178789) (lf 3178789))) (node (node (lf 15100813469) (lf 6346436645261274316816) (lf 15100813469) (lf 15100813469)) (node (lf 68723570860061) (lf 9297978762848117375020) (lf 68723570860061) (lf 68723570860061)) (node (lf 1957999) (lf 90166329376804) (lf 1957999) (lf 1957999)) (node (lf 3473751) (lf 828739304229896204) (lf 3473751) (lf 3473751)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3473755) (lf 945832893065166860) (lf 77978150488493595035746308)) (node (lf 319523) (lf 756683907336044560) (lf 319523) (lf 319523)) (node (lf 8389107757) (lf 9150422824656682041388) (lf 8389107757) (lf 8389107757)) (node (lf 7449731119) (lf 909817291058266148) (lf 7449731119) (lf 7449731119))) (node (node (lf 42333143932939) (lf 837759150552727568) (lf 1098959680724041748) (lf 42333143932939)) (node (lf 101166412513444) (lf 9298275985030361579536) (lf 101166412513444) (lf 101166412513444)) (node (lf 131956429406352) (lf 9150404814656219037748) (lf 131956429406352) (lf 131956429406352)) (node (lf 16577650871) (lf 122607895019576) (lf 16577650871) (lf 16577650871))) (node (node (lf 3557007381) (lf 107213926809644) (lf 8117396146029278461990) (lf 3557007381)) (node (lf 102816485367955) (lf 6641602571436743295004) (lf 102816485367955) (lf 102816485367955)) (node (lf 6510321755) (lf 8855446079352376918102) (lf 6510321755) (lf 6510321755)) (node (lf 2056431) (lf 134148203995206) (lf 2056431) (lf 2056431))) (node (node (lf 51129237020685) (lf 1008913531397734458) (lf 990893079265853496) (lf 51129237020685)) (node (lf 9076653869361651925158) (lf 8855247895680004816936) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1990891) (lf 122604942311436) (lf 1990891) (lf 1990891)) (node (lf 3326245) (lf 101159096745992) (lf 3326245) (lf 3326245)))) (node (node (node (lf 1089541) (lf 3309929) (lf 990868890815528972) (lf 1089541)) (node (lf 99517145063557) (lf 810727101253926928) (lf 99517145063557) (lf 99517145063557)) (node (lf 1728707) (lf 9298140892434703007788) (lf 1728707) (lf 1728707)) (node (lf 16577896691) (lf 105014501015590) (lf 16577896691) (lf 16577896691))) (node (node (lf 95118293082253) (lf 878304192119652376) (lf 747687705076613156) (lf 95118293082253)) (node (lf 3020251173) (lf 8264898033328603856920) (lf 3020251173) (lf 3020251173)) (node (lf 7852499027) (lf 9150666023434607001652) (lf 7852499027) (lf 7852499027)) (node (lf 16712114361) (lf 101162049855544) (lf 16712114361) (lf 16712114361))) (node (node (lf 1237015) (lf 1080958476085461027) (lf 828755793951522858) (lf 1237015)) (node (lf 33538661834773) (lf 7896017197248293535772) (lf 33538661834773) (lf 33538661834773)) (node (lf 8389369933) (lf 105014366601224) (lf 8389369933) (lf 8389369933)) (node (lf 1056889) (lf 122609640210514) (lf 1056889) (lf 1056889))) (node (node (lf 720662262378037388) (lf 1008919579315667022) (lf 945866977925742652) (lf 720662262378037388)) (node (lf 3825541145) (lf 981877083783921704) (lf 3825541145) (lf 3825541145)) (node (lf 1892455) (lf 860277698713649172) (lf 1892455) (lf 1892455)) (node (lf 3326259) (lf 120952453644296) (lf 3326259) (lf 3326259)))) (node (node (node (lf 2617319431) (lf 3187075) (lf 9002758786880050085908) (lf 2617319431)) (node (lf 127004935774343) (lf 8855247882485865283600) (lf 127004935774343) (lf 127004935774343)) (node (lf 99740291233317385788735498) (lf 1135006070465789998) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 8121131061) (lf 105014769451050) (lf 8121131061) (lf 8121131061))) (node (node (lf 13892706439) (lf 107212853067804) (lf 828752495416639524) (lf 13892706439)) (node (lf 3154468879) (lf 1008889885857529880) (lf 3154468879) (lf 3154468879)) (node (lf 16577650839) (lf 1135009369000869946) (lf 16577650839) (lf 16577650839)) (node (lf 16846250171) (lf 12818645052) (lf 16846250171) (lf 16846250171))) (node (node (lf 7896026202252887867526) (lf 117660831105070) (lf 909820590197129258) (lf 7896026202252887867526)) (node (lf 93091568007182266614972436) (lf 1134992876326453276) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 778327) (lf 122609103093768) (lf 778327) (lf 778327)) (node (lf 3350935) (lf 76970377445384) (lf 3350935) (lf 3350935))) (node (node (lf 1319063) (lf 1135030264486920288) (lf 115455700910148) (lf 1319063)) (node (lf 1116994424494424216) (lf 9150666016837537234984) (lf 1116994424494424216) (lf 1116994424494424216)) (node (lf 1925227) (lf 122605479165972) (lf 1925227) (lf 1925227)) (node (lf 3547567) (lf 6272631652368769122316) (lf 3547567) (lf 3547567)))) (node (node (node (lf 2885902347) (lf 117660831105059) (lf 7748461254658811691028) (lf 2885902347)) (node (lf 57728185999399) (lf 1080943082922934288) (lf 57728185999399) (lf 57728185999399)) (node (lf 12322920488879339945998) (lf 136347495530542) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 1135043461982748852) (lf 105015306321970) (lf 1135043461982748852) (lf 1135043461982748852))) (node (node (lf 10134659219) (lf 878300894658461736) (lf 90166933356580) (lf 10134659219)) (node (lf 7583670289) (lf 1080947480969445400) (lf 7583670289) (lf 7583670289)) (node (lf 104576584825608357357961242) (lf 1080983764853276748) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 17249050845) (lf 12818645060) (lf 17249050845) (lf 17249050845))) (node (node (lf 6107144219) (lf 981891933230809140) (lf 8117477217419641045042) (lf 6107144219)) (node (lf 1098977826827436180) (lf 8855211866882985787432) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 876645) (lf 738667311078342668) (lf 876645) (lf 876645)) (node (lf 3375385) (lf 90163980304392) (lf 3375385) (lf 3375385))) (node (node (lf 2214830097) (lf 6198808649475800924176) (lf 2214830097) (lf 2214830097)) (node (lf 1126004372998078618) (lf 7896017206044386557996) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 16980467885) (lf 1099000914557960212) (lf 16980467885) (lf 16980467885)) (node (lf 3408207) (lf 8117333081340843999244) (lf 3408207) (lf 3408207))))) (node (node (node (node (lf 1335429) (lf 3440993) (lf 909804095509397516) (lf 1335429)) (node (lf 1368227) (lf 9150341744470226436112) (lf 1368227) (lf 1368227)) (node (lf 1564859) (lf 1008900880974053420) (lf 1564859) (lf 1564859)) (node (lf 16040911055) (lf 1004418176631062564) (lf 16040911055) (lf 16040911055))) (node (node (lf 42334217707533) (lf 981891930814890000) (lf 7748542319452104507412) (lf 42334217707533)) (node (lf 58827831894059) (lf 6715317487938654404632) (lf 58827831894059) (lf 58827831894059)) (node (lf 5839151123) (lf 9297996781644673400884) (lf 5839151123) (lf 5839151123)) (node (lf 70926621122665) (lf 105015709057080) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 99516071190675) (lf 819749701120606252) (lf 990883183661121574) (lf 99516071190675)) (node (lf 133602945163411) (lf 8855211860285916020764) (lf 133602945163411) (lf 133602945163411)) (node (lf 6241869901) (lf 9298276025712291807322) (lf 6241869901) (lf 6241869901)) (node (lf 2023647) (lf 990902981514461258) (lf 2023647) (lf 2023647))) (node (node (lf 85837127537679366701088780) (lf 1135014320964337722) (lf 8117513249515194957880) (lf 85837127537679366701088780)) (node (lf 1515577) (lf 7896026211044618059816) (lf 1515577) (lf 1515577)) (node (lf 1990819) (lf 945860934504169484) (lf 1990819) (lf 1990819)) (node (lf 3309863) (lf 990893079265738760) (lf 3309863) (lf 3309863)))) (node (node (node (lf 4630585349) (lf 3457393) (lf 6789140490831622602772) (lf 4630585349)) (node (lf 6641602578041397330052) (lf 963849490866225168) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 56630687948871) (lf 9150666019036560490540) (lf 56630687948871) (lf 56630687948871)) (node (lf 16577880275) (lf 105014501097510) (lf 16577880275) (lf 16577880275))) (node (node (lf 774698310208405636) (lf 963859940656201752) (lf 765702101304426532) (lf 774698310208405636)) (node (lf 24741897609229) (lf 774702701878804504) (lf 24741897609229) (lf 24741897609229)) (node (lf 7852417045) (lf 1080963973643862070) (lf 7852417045) (lf 7852417045)) (node (lf 8389615707) (lf 6375899196) (lf 8389615707) (lf 8389615707))) (node (node (lf 5838675991) (lf 1116999921515298860) (lf 828755796904312874) (lf 5838675991)) (node (lf 64324987412501) (lf 8855256896282189807644) (lf 64324987412501) (lf 64324987412501)) (node (lf 139103322218715) (lf 105015306240008) (lf 139103322218715) (lf 139103322218715)) (node (lf 17249050873) (lf 120953259155548) (lf 17249050873) (lf 17249050873))) (node (node (lf 990878240020267148) (lf 981902379597906006) (lf 115455700910140) (lf 990878240020267148)) (node (lf 101717107974297) (lf 1134999473396219944) (lf 101717107974297) (lf 101717107974297)) (node (lf 7986798663) (lf 860280997248581652) (lf 7986798663) (lf 7986798663)) (node (lf 3506487) (lf 1098993765584617480) (lf 3506487) (lf 3506487)))) (node (node (node (lf 11208417415) (lf 3391869) (lf 8117333085738890510356) (lf 11208417415)) (node (lf 1035920284480454790) (lf 8264961079325340647440) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 981897982089117834) (lf 1080963973643681838) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 139104933028083) (lf 122606955561002) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 1140957193) (lf 878304192388087836) (lf 828752498369429540) (lf 1140957193)) (node (lf 385069) (lf 6715425574329711493144) (lf 385069) (lf 385069)) (node (lf 2040023) (lf 8265123232001670463546) (lf 2040023) (lf 2040023)) (node (lf 68727329235005) (lf 12818366532) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 10330428900450345598996) (lf 123158389325870) (lf 828760191998033970) (lf 10330428900450345598996)) (node (lf 134702591025331) (lf 8855401011470265925660) (lf 134702591025331) (lf 134702591025331)) (node (lf 1827031) (lf 120959097602056) (lf 1827031) (lf 1827031)) (node (lf 3260681) (lf 801722100888010760) (lf 3260681) (lf 3260681))) (node (node (lf 1269911) (lf 5756068777307456864272) (lf 134148204068932) (lf 1269911)) (node (lf 33539064422427) (lf 819749693805674540) (lf 33539064422427) (lf 33539064422427)) (node (lf 13355992209000575352874) (lf 909832138022010900) (lf 13355992209000575352874) (lf 13355992209000575352874)) (node (lf 3342661) (lf 7453223273088327909388) (lf 3342661) (lf 3342661)))) (node (node (node (lf 10403029131) (lf 734172510832263184) (lf 81368424349716) (lf 10403029131)) (node (lf 7046766629) (lf 8265069165716397735952) (lf 7046766629) (lf 7046766629)) (node (lf 16040714383) (lf 1008926169741606958) (lf 16040714383) (lf 16040714383)) (node (lf 8121147479) (lf 122607492431922) (lf 8121147479) (lf 8121147479))) (node (node (lf 12013723795) (lf 107213658619944) (lf 8117477209723059650596) (lf 12013723795)) (node (lf 11216124825265393434640) (lf 8855446045267516456984) (lf 11216124825265393434640) (lf 11216124825265393434640)) (node (lf 121510733439131) (lf 1135030259721961548) (lf 121510733439131) (lf 121510733439131)) (node (lf 1056887) (lf 134148203995204) (lf 1056887) (lf 1056887))) (node (node (lf 10537361555) (lf 878304194132918326) (lf 101159633649720) (lf 10537361555)) (node (lf 30239992635415) (lf 837761893560336424) (lf 30239992635415) (lf 30239992635415)) (node (lf 942183) (lf 765688908842614796) (lf 942183) (lf 942183)) (node (lf 3391773) (lf 90166933094408) (lf 3391773) (lf 3391773))) (node (node (lf 270361) (lf 6715317483540607893520) (lf 270361) (lf 270361)) (node (lf 4094124077) (lf 9297969755648862617644) (lf 4094124077) (lf 4094124077)) (node (lf 16980418733) (lf 1004400584444756004) (lf 16980418733) (lf 16980418733)) (node (lf 3195219) (lf 8117369110137863028748) (lf 3195219) (lf 3195219))))) (node (node (node (node (lf 1335431) (lf 3539297) (lf 1098955282677530636) (lf 1335431)) (node (lf 88253503491431971867082756) (lf 6715389541134645952528) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 1056829) (lf 7896134299634698403884) (lf 1056829) (lf 1056829)) (node (lf 1657395039200723048) (lf 105014367158308) (lf 1657395039200723048) (lf 1657395039200723048))) (node (node (lf 81000834017446539126980612) (lf 1116999919636250640) (lf 945837292588253204) (lf 81000834017446539126980612)) (node (lf 90068884478223274941366282) (lf 9150287705672744402968) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 133605092909203) (lf 1080962874132234292) (lf 133605092909203) (lf 133605092909203)) (node (lf 13872496543863466164280) (lf 1004413779926663224) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 99516071190661) (lf 94568939356204) (lf 91266444984358) (lf 99516071190661)) (node (lf 8929061900174174208146) (lf 837755296490569756) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 51133398229021) (lf 12818571334) (lf 51133398229021) (lf 51133398229021)) (node (lf 9445859000902036996286) (lf 1098989372571549770) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 85837127663781805736230924) (lf 123156241842252) (lf 1098979471933636664) (lf 85837127663781805736230924)) (node (lf 3825655849) (lf 9297978760649094119464) (lf 3825655849) (lf 3825655849)) (node (lf 7047258181) (lf 990868890211549196) (lf 7047258181) (lf 7047258181)) (node (lf 3244331) (lf 120952453562376) (lf 3244331) (lf 3244331)))) (node (node (node (lf 2483200005) (lf 3252619) (lf 7748371182666264117268) (lf 2483200005)) (node (lf 8412526040113556504708) (lf 1116971880478523408) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 12027736550504384708614) (lf 837768490630152238) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 16309182643) (lf 1004418176765280294) (lf 16309182643) (lf 16309182643))) (node (node (lf 1171471) (lf 1080971123154092056) (lf 765702103586127908) (lf 1171471)) (node (lf 4094009357) (lf 774702703892070424) (lf 4094009357) (lf 4094009357)) (node (lf 7852302357) (lf 8265123229802647207990) (lf 7852302357) (lf 7852302357)) (node (lf 114248065300118170422165562) (lf 111063492804668) (lf 114248065300118170422165562) (lf 114248065300118170422165562))) (node (node (lf 10268893331) (lf 107214597963822) (lf 990885382684377130) (lf 10268893331)) (node (lf 31339638464533) (lf 8855274910680699322396) (lf 31339638464533) (lf 31339638464533)) (node (lf 138553499295962) (lf 12818284552) (lf 138553499295962) (lf 138553499295962)) (node (lf 1157563659344281824) (lf 134153237332072) (lf 1157563659344281824) (lf 1157563659344281824))) (node (node (lf 270351) (lf 1135024766928781398) (lf 111055641034820) (lf 270351)) (node (lf 136901614297241) (lf 8265105207707556298792) (lf 136901614297241) (lf 136901614297241)) (node (lf 135255904018598) (lf 1004400583371014164) (lf 135255904018598) (lf 135255904018598)) (node (lf 3522875) (lf 6272559594774731063308) (lf 3522875) (lf 3522875)))) (node (node (node (lf 9739988966106397196292) (lf 3539325) (lf 801722102096216084) (lf 9739988966106397196292)) (node (lf 2751782949) (lf 837748700628860944) (lf 2751782949) (lf 2751782949)) (node (lf 51132458688581) (lf 963872580610506798) (lf 51132458688581) (lf 51132458688581)) (node (lf 139104933028021) (lf 945860936517435434) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 1204243) (lf 1008913529384468508) (lf 909817289648865316) (lf 1204243)) (node (lf 3154452497) (lf 9150395792063801491480) (lf 3154452497) (lf 3154452497)) (node (lf 1843353) (lf 9298276008120105762874) (lf 1843353) (lf 1843353)) (node (lf 14020102025499227422780) (lf 111057050353732) (lf 14020102025499227422780) (lf 14020102025499227422780))) (node (node (lf 10268893333) (lf 136352529055790) (lf 909824986230259762) (lf 10268893333)) (node (lf 101716973625493) (lf 9150593952646429409308) (lf 101716973625493) (lf 101716973625493)) (node (lf 12987084341976450695200) (lf 6980100104) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 3178765) (lf 945837291111350280) (lf 3178765) (lf 3178765))) (node (node (lf 1237135) (lf 6641512492847125954576) (lf 8117513259410799607882) (lf 1237135)) (node (lf 11585104750433446281242) (lf 1008900880973807660) (lf 11585104750433446281242) (lf 11585104750433446281242)) (node (lf 1925291) (lf 1004418175557320724) (lf 1925291) (lf 1925291)) (node (lf 3260743) (lf 6272640659568023879692) (lf 3260743) (lf 3260743)))) (node (node (node (lf 13624270987) (lf 774708755769425936) (lf 990873288056471572) (lf 13624270987)) (node (lf 3825541129) (lf 8265123208911926280208) (lf 3825541129) (lf 3825541129)) (node (lf 1695889) (lf 1117015860944044078) (lf 1695889) (lf 1695889)) (node (lf 16712130803) (lf 1004418177570586674) (lf 16712130803) (lf 16712130803))) (node (node (lf 14161436819) (lf 981877088682983464) (lf 9003001990056021557284) (lf 14161436819)) (node (lf 63225878454323) (lf 6715371533333206204444) (lf 63225878454323) (lf 63225878454323)) (node (lf 120410684874907) (lf 8043744299713359953998) (lf 120410684874907) (lf 120410684874907)) (node (lf 974959) (lf 115461539381318) (lf 974959) (lf 974959))) (node (node (lf 12550627475) (lf 981891933365026870) (lf 101162049568824) (lf 12550627475)) (node (lf 135802102669491) (lf 1080956277062221864) (lf 135802102669491) (lf 135802102669491)) (node (lf 1925349) (lf 1004403881369075724) (lf 1925349) (lf 1925349)) (node (lf 3440927) (lf 91266444738568) (lf 3440927) (lf 3440927))) (node (node (lf 794657) (lf 8855139796094808195088) (lf 794657) (lf 794657)) (node (lf 68723570860085) (lf 8264961094718503436332) (lf 68723570860085) (lf 68723570860085)) (node (lf 138554573144236) (lf 105014366797860) (lf 138554573144236) (lf 138554573144236)) (node (lf 3359063) (lf 7453313345080875483148) (lf 3359063) (lf 3359063))))) (node (node (node (node (lf 1597579) (lf 3309923) (lf 909804097522712588) (lf 1597579)) (node (lf 88255274414894044026257412) (lf 8264916043329066860560) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 581699) (lf 8265105209906579554348) (lf 581699) (lf 581699)) (node (lf 7852679251) (lf 1099000915631702052) (lf 7852679251) (lf 7852679251))) (node (node (lf 95117487743115) (lf 774708756306296856) (lf 1098959680724336660) (lf 95117487743115)) (node (lf 1053944578930204834) (lf 6641584554839210524696) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 1089988771729391762) (lf 8265123228703135580212) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 136905775554745) (lf 990896933730746424) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 810733705035423890) (lf 981879287706239020) (lf 9003001991155533185062) (lf 810733705035423890)) (node (lf 31339638579237) (lf 1134992876326207516) (lf 31339638579237) (lf 31339638579237)) (node (lf 6510321693) (lf 122604941836296) (lf 6510321693) (lf 6510321693)) (node (lf 8658067553) (lf 990907373118521426) (lf 8658067553) (lf 8658067553))) (node (node (lf 88521223348365) (lf 136352529055820) (lf 134148203774012) (lf 88521223348365)) (node (lf 3825639465) (lf 8855274917277769089064) (lf 3825639465) (lf 3825639465)) (node (lf 6778560549) (lf 122604942589964) (lf 6778560549) (lf 6778560549)) (node (lf 3162419) (lf 115454224400392) (lf 3162419) (lf 3162419)))) (node (node (node (lf 11074117765) (lf 3449251) (lf 747678906030800916) (lf 11074117765)) (node (lf 88859811084653856798556166) (lf 810727102864588816) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 43435877294091) (lf 981883680853491758) (lf 43435877294091) (lf 43435877294091)) (node (lf 8389566579) (lf 1098983323579875366) (lf 8389566579) (lf 8389566579))) (node (node (lf 9731956875) (lf 878294296783290396) (lf 801730898189238308) (lf 9731956875)) (node (lf 11611234445) (lf 9297933715856727310360) (lf 11611234445) (lf 11611234445)) (node (lf 12618104422856248672278) (lf 9298276005921082507318) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 16980598971) (lf 115455096930364) (lf 16980598971) (lf 16980598971))) (node (node (lf 14429642899) (lf 13086851118) (lf 93465468239914) (lf 14429642899)) (node (lf 64325524299813) (lf 981870486714155036) (lf 64325524299813) (lf 64325524299813)) (node (lf 138553297944732) (lf 14965833736) (lf 138553297944732) (lf 138553297944732)) (node (lf 3219847) (lf 738667307118723080) (lf 3219847) (lf 3219847))) (node (node (lf 778267) (lf 1135026965952036954) (lf 990902974870536260) (lf 778267)) (node (lf 833265998702641304) (lf 8265123222106065813544) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 13282160193960349040680) (lf 105013293056020) (lf 13282160193960349040680) (lf 13282160193960349040680)) (node (lf 3408193) (lf 7748299120674179547148) (lf 3408193) (lf 3408193)))) (node (node (node (lf 9740061028098951421956) (lf 3506559) (lf 828743699323617300) (lf 9740061028098951421956)) (node (lf 3825541159) (lf 9297996761853464100880) (lf 3825541159) (lf 3825541159)) (node (lf 12249052438445024641036) (lf 117653516156974) (lf 12249052438445024641036) (lf 12249052438445024641036)) (node (lf 9298276040563618513076) (lf 1098983323848310826) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 5570207763) (lf 1135014318951071772) (lf 1098968476816998436) (lf 5570207763)) (node (lf 7583686673) (lf 9297978751853001097240) (lf 7583686673) (lf 7583686673)) (node (lf 67626072694859) (lf 1008923970718318668) (lf 67626072694859) (lf 67626072694859)) (node (lf 139105067245789) (lf 122609640030276) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 12416458905) (lf 878304193998700596) (lf 1098976173398392882) (lf 12416458905)) (node (lf 828761849185206420) (lf 774711497971826728) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 17248821469) (lf 860268902083624972) (lf 17248821469) (lf 17248821469)) (node (lf 3326221) (lf 747687700647411720) (lf 3326221) (lf 3326221))) (node (node (lf 1826959) (lf 8264825971336519286800) (lf 990907373722501202) (lf 1826959)) (node (lf 138001260109979) (lf 6715425585324827770924) (lf 138001260109979) (lf 138001260109979)) (node (lf 16846250155) (lf 105013293416468) (lf 16846250155) (lf 16846250155)) (node (lf 3195211) (lf 6789167508031340363788) (lf 3195211) (lf 3195211)))) (node (node (node (lf 7453250302387237781643) (lf 810727101253836816) (lf 909808493555908628) (lf 7453250302387237781643)) (node (lf 101716168335525) (lf 9150593946049359642640) (lf 101716168335525) (lf 101716168335525)) (node (lf 1974497) (lf 6863008549512073887796) (lf 1974497) (lf 1974497)) (node (lf 16577880279) (lf 105015306682418) (lf 16577880279) (lf 16577880279))) (node (node (lf 3556941843) (lf 1080971124227833896) (lf 9002776811174164250662) (lf 3556941843)) (node (lf 92487031319405306755432466) (lf 8855193845887406506012) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 9224371956933029675162) (lf 9298140911126400680014) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 2105583) (lf 120952655151174) (lf 2105583) (lf 2105583))) (node (node (lf 14698373275) (lf 1135014320695902262) (lf 945857082321043512) (lf 14698373275)) (node (lf 100617327796375) (lf 6862999535715749363752) (lf 100617327796375) (lf 100617327796375)) (node (lf 1925351) (lf 76972189843468) (lf 1925351) (lf 1925351)) (node (lf 3195173) (lf 909820588183601160) (lf 3195173) (lf 3195173))) (node (node (lf 10805780625) (lf 756683905322778640) (lf 10805780625) (lf 10805780625)) (node (lf 4094074925) (lf 837764093791649836) (lf 4094074925) (lf 4094074925)) (node (lf 7584211051) (lf 122606552907812) (lf 7584211051) (lf 7584211051)) (node (lf 3490135) (lf 9002839847275296391180) (lf 3490135) (lf 3490135)))))))
set_option maxRecDepth 524288 in
private def p35755 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xe1a1c5c41107150e36208838c8937109c24d43eb881e0faa1f2c40f07c90f8e20783e284a3083c128424d841e0932129c20f04a50c461098310862b084c18a44a3884e128a24ec4270939092e107824a8993153c264438588220e121c4c41107110c6610983188627084c189431784260c5a151c21105451146212845088a7109422944a1884e1282281c54d0a0513fe2a684fe89fb153427e45018a9a1402903c425240d4b561db92d4a54f168c9535297884e4a5a931c5a524c549161099244a457104491552ed829e4bae407876b907e1daa974c7af0fff20543ff47ad907e1eb2973c04d03c14b960b981a6a08f092c12680090aea08d2820d041208d4b8e026824ea5c316d435552df8bc617a42c852dd82fa049296dc2130d7e1ae418c52d9802215ec05a52d78b06006412752d5882219f409d8388a5a7150c3968556a2271cb428f81032566494c96750438d7a14cc375449f884e127a820d041208612dc8895041895e12ac82052d18aea02d2967c1e907e205940c852cd895e4712965c4b7095e471a964c17d258f02fc0f052c58e4a151c95f848b1002200c42d885110161fe42ab81b5097d4b0e392851f25664b060f5881703221dce3e38772a57f05b435a848b09cd4af60ff8160a5771afc1f2528da51a438c81984a921c9156e2a1855aa573182c3048590a56f104409d8384a56b203c41ec83f10794ace2a181eb0a3e155a958c3a907560e6c55052a187520eac44e511d814e06ba79ed11d254206240c58f3ca5433d640c28f4aa23b3d4c7a281871f2d301e84e91cd095a478224fc637093d2b769508adc9623301c59c83ef162144660b880a1034d411e823911d095a4462957cde71e5612b47784b57895a467a24fc0f7093d2d169578b570a362d12957c51f0a5233b2480c901074e22e2956d0071f7612b480052ab87e22632954c4250bc21642603c40507e2301a953c03f058202d21f3c40f07cd4a960e281cf02c14a8e268849a8f331eec3cc52a1874e0e645ca529f839a076c0b04add95ba0e5c555529da52607e40e781aaa53703b425052998a9e152c26d52978a9a153c24d52958b6a16cc38b42fd84160bf2949c1f902c14a4621380ed093d4a3e35f83e6a51b4a3481b84a520714a3625984ad21e14a2e5a283f119894a26213849ea50f08342d180b50bce1642942c5a90092170402d9283904e1d46404875087d3103c1f45281881e1afc1f4527f82e606b293ec71b0c861b5211bc20d0b4a0d4c11b527b8b2e170293cc20900c60a4a907c20900c60a62643c20d04fe0e241294ad7a41e2b5c1cc83ab190d2b5e9078ad707362b3a93bc20900d20a623e6c8090f991d964048764a4eb00fc1175273807e08da938cfad1f6612ac7d0526f8afe1604365526d820e0642935c721083115662a187290ab11f7605380a10fba01340125263841a0d7493152698f261df2933c2330e5e1c5a14bc069052d1e7e423879ea4cb08341ab9263808208d2930c5910c9e17c292fc0f709454976017842d00ae496e3a587caa4b300bc216430f804a48541878388a4af153c2fd802502de07823cdc85b0f3549562a18559031e494e406876f90a21dba119c6bb0d72164205ac20d046502c6058800b0169093e107824ea4a301cc228524f80e6114a926c5d50be9492e3e18813902a204a924c6b502da0f5a923c54d081e1b2438b52458c6e03dc18a41b18c4e164433c8662835f06bc0e281b0a487166410e52418b62012c21b523f84b648f610d923b80b221263bf874b90921d2a91cc0490292016a91bc2050efa208c10e86470b8148d635f8716a46709d410d52318e761f22917c26f054e086a916c205067e0ab410f522b8d0e05141c452298c6a1b2418b4763905a1d8a913c76d102a2102912c12d0ce20dcc34c87ab10b620e2092c6bd09fd047e092800d023d488e21285e100fa1142910d07b06b2417a90fc6c707c9482e2c886110c521c5a8f6c0e901ce07823f8c20d06ae09fc11747898fe21e223eec199033e02840f080e7041e02b40128199033e47b23c8c21306aa482a3a3c7470f211f6640487d88fa3211c3ee473b8e761f4290ec7d10fe3211c4114793908e1e4a3a1c7430fe120962d484348e7f1cfc41247d38e7e1f4a3c5c78b10921e8290dc8490f151e8e42387888f2f1e8c41b8796a433083411b521781da048a2fdc13f028600922fbc5fb0aee17da90ac141027a0092909c139026e0092333c6bd02ea13fa330c6670af21982908c3a307220e7c5ca520f87460e441d08adca41b3fec0678f8ea41703ac3168314a413071c0e781aca31748248c084592315482622d845d22f9481e0b8817508a5481610780190b06094a901c1c903a206b2866d195067e43328ffc4b1094a46428fbc3750785086e102821aa3e747dc8ff91f29fdb3fb47e4832d201947fe8ff90df063e457a8fbd1f7066a0c7419890c4a40326542458992a3ff0c8c19c90bca3fb47c44a982db112947ee2138425233e46ac8d891b508ae13744ca51f3a3ee47ca8fcc0eb004a163418b51f7a3ee0ca419f90baa3ef43441929152a3eb0b74515c2ed145547ce863914f065a45e28f8c2dd05da21f28f7c04d23db013c0f051eb85ba0bb451b51e9807a048a7dad1e923d600a40168fb4a3d747a47a680331e7947a60158031006e3cfa8f3c1f70831) (ReplayFast.packedGroup 6 0x2f49a153d1805a09c42ce8339279f016c424821ca79b07c49e5c14f0ed6203c2ad53c982fe1b2427f537b8e3e4dea9e3c0bf018200929e2c16527871ac41eb53c18cea04d41b953bf825e19bc25f482d8a5a20b29dec2f10c760d9a42bc525105b0ff442b4811902209ec13690ce90233e441378f648c2f203c408883d105a1a6437b8616a77703c401253b98ab64ec49dbc7b1102d4ed690a802506060e229d9c30707cd4e961ce93a4a7630e74096867106e54ebe33793ab1082204c3ff855b036a12fa9d6c14509914eae337869497eb04b40978bf4a74b04b49d240f181ea03c40f053a98a42148c2848b52a74f11dc91153a58e4a4c960f89324a747002400980b2a74307bc2018721074210629cfc40f02e607829cec17307d14dde09a9376a7370d4499f539986364df48f947b58f6a1efa9cbc5d705414e560b9928ea7270e4452953918c5a198a9c7c53503fa49fa9c6c1350cea070c3d78370a45b150c097922d0ab54e2e2d0865e8483011c1205389820207940c853878d5e1b5a9c2c70524520e229c1c7e910214e0628e81f126f54dfe80680cf1f354df60758310a6f74bcc92ed25d0da9498638f9260a6f3109c21284fca6ef19d41b853758ee6064a42bc1650d62215c0c9537382ba047a9b8c7730da94dbe39f877aa6db025c9b5c75f0f9d4da639f87caa6cf497497953658bda02c2975c1eb02064bac959536382ea14c40d653618aee161c3314ca78536329a9afc5a324314d76081818ea6b7200c40653598ee21f0a9abc041046931160a49284949329242418c44a6ab1fdc405855a994f0c2c0124c45994e0b7462252578146495a9a9c0fb029d0f660b283d8a6a305bc0b88024a69f08e414443d987fa0f629a6c62b25211f9e40187e6a69705cc94053498ab64bae97581549493292416d8c44a68f19fc38b534588764d0e30384668c6318c438b5341843a4cec93d533f8082486299ec5c126771cfc3bf46c78d8e0fa299cc16507e2064a99bc04102c14cd6292871f25e54cce0929245251d0f6635883d8a663175c14f532f83ee1cb42ad532d8dae4cae41587bea653044c0868024a64f02643af8776a64b156c9758152a64708e4142532182ca4c7e0c9876f101a4b4a98ec7870f9d4c6e0ff930d2633075c0b053178d6a10ec2745315a42a0e2a234c0bd08d14c4e3648502a62317ac2c8530f814a027c012530d83fe0352985c13b07114c2601e80ac90af1b5c3b9c77310ad4c1e09d838aa4c3498497953058b4608c2981c1750a014c063008466a5ff1abc27452fd82fe1b2428052fb8206064297cc7c31026156a97bd24b25e54bd603980b2a4a7064c92992f2a5931af428052c58eda1f0a95fc1670d5e122c27352a38d5e139a950c80f0ff612fa930c6d724bb20ac4065259801a4a2292ac7c32487204c978523f818a078291bc7990eed48be40d880aa45b1d144055225800e1dd28fcc1c31039321e3db881695bb03dc31b83169203002400a812290c320ac36d47dd807a1f7242fc59b246d217621392a290b7321c127430f88220c3a42cc5a124c1214633792c4909f07ac92a484b883a4972423c02d247d155e3928556908b0e74912483f842647e241bc54d259120d62a292be90634a84480482fa5622b72412c41d24b10a5e2e68296902b107c41248098b3a48b23f5c20524851f1e2cc922e842f081410b429584120a5214cc2090531111e21084468863107c2184437883e10da120c207048108fe103823e843b081410e4219840a0862149c2090525087e102821e85ff082c17f42fb84160bea216c41d085910ce20f8432886b107c21a4439883e10e2249c423092513962a284e489d3151427444678a92119a271c54509c51d863e3876080d71f1c03547c58f8e1f123dbc7c70f6d1ec63e387b0838720540e14771902a1dc23ddc8150fd51db640a876c8f0f1eec3c3475f8f761d7a3a9c7bb0ea51e9e3dd87a6800f2024003475d90121d72416c831105d1fa641887e881cb20fc07247f5907e1fd23d4c83f0f511fee41f87fa90572144427480390a2200a3f9c8510fe51f8e42887e28f6b21443da481b90b6206a3a2c85b0e89200642d88008fef216c3fb47e590b61f923d9c85b0f651eae42d87aa904320b441a47b9905a1ee240cc83710311f8641b87e08f3b20dc3ce475b906e1d6a35bc8470d6d1de642387788e73211c39c47ed908e1fb237cc8610df1207e42e86f8903b217c37c481b90b21be235bc8450d6d206642586b68b9f20ac2e74573903a15ca3bdc81b0ae51de640c85728eef20842b94775903e15ca0e1c77903851d863bd81c28eab1ddc0e147458eea070a072c76101c901ae3aa806a800f1d1400347418e82001a39ec73d000d1ce639c800689cf151427344bf8a8e12fa260c547098111a62a48468888b108422252f38a86155a2aac5430aa94b762a692dca5e307dc96952bb881e4aea092c54d02494aa610892a8a51f103c947529b884e4a6a939c20d24e549d61069274a5df07d42ac52778b9a49da92fc63724bd493e212924ea453084c9145251884a4942920c41f2481487e207921e8ccf14cc33347f180821fc211ac20d046908be106822e8463083411844718aa211c214ec21105390a8610882a0853f084414f44fb8a9a13ea22ac42508a9113e212844e889b109422643878822)) (q (ReplayFast.packedGroup 6 0xcac18f944b1d91513600480150241512e742940b1b7d50f6a218e81287a39fca2582751a5d512ea26803b2896086aa26c2a52822390c1568e66a89716843bf873f27d61a2c33186610c561ba473a84a51cf1512601d831b288618ec19683430672398c7388e7f1b664fb412a94490efe1cfc32393eaa893086c3e382a52822390a9f6c41127d9511e3bf873f27d550e63ec943908a138ce20784110496093400a8e32a88b01240a5805aa887103c208944186260c442c0943f802a094a9f3c40f08223bb49f38e6aa87b103c2088e7127ce3c12a1dc071054550e62318434812f018c04b54379c76087aa17c4110496093402280130afe35046a2845108c62052a16c5a91a8150a63c287cd0859509629b84eb099150861928eaca82b103ca09c5e100fa0a8aa06d2891e51500e016832d0fd538fe3bc877d043138ee99d85be9c7309fc9324e35945a0b745334e338b020c62717c4630b8e10f49288d449c53166499e87ea9c4b212402d4e239092086a710ce1704fe3a926f4c6250ef136b62bf8d2b8026094a3acc5d5249d0bf617e8e288acf004c05642fd85fa38e46958dad0ace12c43ac42fd85fa38ea3acce3f06b61d626b5c7850eba026217ece211a5636b4a068de90ace0c6c2cc8d6b1c6a38a401d821f0efa1dfc3cf873f095638fc1ad83551c4a388c13980e30c4a0bf41cd94029ad73884a068de90ace0c6c2cc8d2b1b5a38a401d821f0f0a1f343be873b283e03b42ae842d1ad638cc275929b093a161c25e844d1c5e118c9fcc5a9086135ae6958dad281a159c22c8d6b007a069408e854102ba1ba41b04d2b9a56505471f4e2789d6493a695cd2b284250346f480370ace0c6ca14877d0f0a1e7c3b2810b0b424fe41a786a71c4e388c1f882ff0c3a509432e53f981f65034a1685669a5734ac71c84b31c5134ae71d8149285e1a9ca068de90ace0c6c713941308220f1412a93d50efa1cec69585a127f238d42568e28a7f318ac9fc865d09b614bc24d54358aba136aa19c62b28631ba42d0865ca85f38940a58d2aa85b38a42568e35283e0d7aa15c61d05fd50a6695940d1bd2159c18d8e2104da4f52a13c7af0eda053a710d40d1bd238841529410a84b389c0c486e91c71508e315865ca843037c06e8e351c46507e2078411283b03dc31b8318a82f17542f84e21854e3882a09d40d1bd20a941569412a7fb103c9fe540d9c4e505ca06541b882250661cc8bfaa82f159c1ac83571c7e36b4a0ac4b71c51504e7109411881e4cc29f1cb1f05aa2c0a2b3c56727c635ac0148d2aa7c74f8c6478de88eb3503471345678ace1d62a07c2db18851d663ac93e31bd2323c6b58dad081e072c0e98e27034e06149ff840f0822503a3accdad081e10447138759281f0d041938e3f1c464f9e31683128eb34f8c6f48c8f1b5a103c0e581d31c4e1d640d38b1516460fbc58385ed05ba2caa647c5a3058249ca3acd3e31bd2103c0c283f1080a35ac1608be08eaf0fc46474567a7c637a4020935f0ace38fc208840f26fa388c9f18de903ba072c3ab8e210582389c19483cb186e0b6c06a8a3c8eaf4f8c15e8de88acf159c9f18de90082169490c82a5057a0b047108d6b00c61d649f38e390dd24f7c0c08757012950362098e24a7bf15742a04759a7c637a402085a524320b046b582bd1c42018c2b382a5012e1d5e0678d2a8acf4f8c6f480410b4a48641528411081e4df471181cb03a61d5c3ac87930e7e389c15e82c11c4235ac1e5920f0ace15b42e393df281a38e40d6818b1665503620786e9198e100c64453dfa7c637a402085a524320b046b593df04aa4f9c71c86e90cc217c434586130b7a38ea3c0c75b0f014f9e22e8e28a7c74f8c71193e7065636b418f8e25065a38fca05c41102ba501635383c2a7cf4f9c9ef82551c7638a401d87eb0f0a1dfc3a8873f280950260d291e8a80b38a49ef8255082250141e181491a56016c0248e2ea80f1ba433054059c764f7c12a868b28074fac71754018c561ba433253ff96460fcc59653fd80e20a729fdc68b07854fe625e8e2f27eb16a40248436a7d716a493d53e981da04829f3c21505064f7a9f1c40f08220c4c922937d0c5a38d46d684af1c7d4f7e9f18de927be10449f393eaa7c74f9c20893e31c5238fc9f484b71b594fa671f840f08224df49f48e23064638949f6d3e507814f8e9f193eb96fa0b5461a53e788224fd41df8149071e4fb46f493eb0d164f9c0ae84d31b5a38ec69580370b3209d49428b830cea04d49e092e909814fde315929aa7eb4f9c71293f109b24faa950c4b3095a4a8497853f1872e0e6454f53eda7d64f9c0ec81cb27e2498c6d68d2b0d4e4fb471253f1a7d610449f893f389b20efa9f8d3eb27df1c0c38886aaa7db05840a58397153d4fae9f3841114920f041cd8e24a7d338fc2088e3b27ca29241e086911c494f9638184110e224f9435553dfa7be388c20893e8a7cf4f7c711841127ce37a49f4c31f065a38949f08e3ea7cf4f7c711841127c638fc19783231b5a38949f2c15d077d4f8e9ef8e230822498c6d683211c4a4f8635383c0a7bf103c208831306224df42bc862d001a36b411a8e3f068637a29eec40324d54f6e3d587bca63b4c7410d4497892e13229ecc48b0876143c8eb46318c6a18c29ebc6b10dad4f5601b8216a7a702340f38192a687) (q (ReplayFast.packedGroup 6 0x34c46ac85750b0234ec1ad865d1a421ba42598d4e85230bf403582911d9e16a42e085bf1a7600b417e806b28423bb42d086131a8a1ee432986e91d5a1eec2fa82a504321e143be873b1d9e16a410286b301f61032359ceed0c261ee43748ee10d66370a3ddcecf083e0814385840f03a610442bf85d50bae094c76a85011c96011400a8069055a128418c8d3b04323b6c735802d0efa038c39c47b98b4219742c385f08d671d4407d8ecf083e072c0e9850509523b6ca0f8ead06be06ac0c4838f1a7601243dd805905be2c62206c2fd00d6508420685cf805a34ea206cecf0b5208743be87850e761d442e78d3a85230bf40358d45284200ec10e87850f061f343dc842d1bd23c147798e51052237241aa86b31ce23acc77e83cb055a14a4293840c8523168425684b31dee3bf431582909bd30bf4035803b284208743c287cd085a1df439d841d040a10442d494630b7e184c6f480fb095a12cc913838f0f76011402482531ab2353c2ba857f0dd217c23ddc723086a10dc300866f275621043ff87bb097e07040988467087e001a913c61305fa351420886050aea15fc2f8836906be1ba4a0f8f1c9bd30bf4a10806b28c616a401d821d0f0a1f3421687510efa1cec6a285cf1a4237a41ad8d589c0303ac18c4de99ab21acc6a78457051650ba2e7c7230092514c02c843703da0eac09793ab010b489c0a7406b9a8a50846fd8e1700d637a49e887db0ea6173c6d38e0128d202146938149005e514c13e815d1be151a670085a904aa16fc693802f28cf01241768058a7a335146fd942100d64f442e78da6a8cb184c2df53d19a8a37eca10806b1c2e37a470093d11c2251946f886b31c361a449f5827d1a4d51967008e170b52349c0248437097a516e0ae9434a8670eaca294de98b9e369c6f48e1127a34f442588e1aa7e7175492853d186b651426f4ce17104e1f342e78da7104637a470d86b38b421aca6f4ce010b521cec20e84ab1c16507c6f6820b0c421de46f488251a4d38160d2811c9bd338042088de904a61604948929b097a13ac218843d1c0937a62e38045002610d4231843d08a23812359c41106b61ba432e85810c0b0a2c12645cf895a12dc2598e0b1c3650cc70842918dd21972042c411105e0f146f8406b9c02385c20884d900d60eec693824b049a38cc0048013002a15fc2c08ded081e0a8c6f5820b009216a420e80850f921cec21a843708c612f422892891c0a382c2e68de8810b209404286a71c35021625884ab096e38447058da70942047427581a51c0a11646b2406b8d16380470b87030e2237c435586511a4e16a420e802f009209f494293eb0296208c4138da70e761e7c3a887cd06aa10d421b8059085a37b46fb80bb097a082c9488e0b0c4a038c3bc82ff0e72181414884430d660f34042806b0b9d3516a108d451bf64f449f984d91a8a50846fd93d127e61a9c6a294211c2e37c42088d2704fa0a2c9f8d3f116f94fce2d08dfb27e6369ca0594519be2512e2098df6a7e712b4331862b1c154f4670b84111c364f4452486911be20f0c0ae93f2a7a3510c6f68e1b0c42082c70b868b27a24f949f9c4b71b4d4f467008d27009200bc2d4841d04aa4fac41188270e761de43a887cd086a171c02c842d08c610f40678e0524a235926a2d4210e0610443888d4527a23c0c7678f0500764fcc34586ab1a8209d410e877f0e7e49ec25584b70b4e3bdc6e4825301da05740048120a7e7104452486911d1e0f0c0ae84b71b914f46208944b27e63cdca28945b0292519412a824b078201146aa93d11d49519601d821d0f0a1d440a494531aa9516e2088ad707863a92a28d3f31e6e510c73f862100761c0c388868b0d563554024945104aa08743c287830ea2208402c864d019e12c425b86cd1b363cb46ef81a527bd514679b93ed096e377a9f9c41128a2516c345946304aa4fcaa31c03b288e0872a2dc03b08220f0c1e0814904aa08743c2875128a6356425b815d1a41514e024805aa8a316a401d870308221c443558a49287a012413a821d0efa1e1439d8751086e016c25e814915ae136c754855d09623a7aa1ecd590d2234c26a2d4211a8a51429f0ce8908263ab26a2d453284235142598efd28ba516a6a2c411287a35546a2825504e64f84698543d809250f49e78ea509663cb4a2ec6a7280d4f3e01b814b04e24f3aa29d42128a2514ca2e943d1bbe502ca2b5461819e0162a1ec049007616842088275287a087437487850efe1d4439f805b27d6052434583c30cc62b5c315945f9d3e129474c545d9b92502ca2d4ef3a8220afca0a8d8308b23bcaa29cd5528a63502a2dce8f28b3104c75954579d4a51562098ec6a8a751446a282731a62502c6904d45a85a00ec20e85a1040a1c2c0e98411043a1df43c2877f0e761f3439f842d27d61a2c33086630dd2160430e85870c56094c3bc84ff008a004c21a8453087a3512a28cecf28973b9ca258d3aa89f104c744544b8b52104413a802d009208743c2877f0ea21cfc02d85c102921a2c56b83c31d1151262c08664a87b16a42d08275043a1dfc39f85bf0b82184c34585f10cbf161c32f54218636510ca1e8dfb284239aaa1ec31b288650f46f694491c360ca46fb53fb82924feaa24d43d0636510c6f694491be2502c6d383271bed512618e8df6a87b0c6ca24943d064a) (ReplayFast.packedGroup 6 0x49ea1e7c68d28b20a3c1109443044a09542d682fb082e0f440ee81cb0822172c16080d51ae20f3c0678883072221fa2e5c2fb07a216b412a828f0442089420b820b05820f3e01787f1085a07740e580d5079e172c34747f18b5200bc20887cf0f961d4c39f945324f605243458ad68b9701242d4802f083a10443f8868b15ae198c0a4861d0c56016c6c78749094a1cec3bc8435087a118c2e547f1809216a4017841d08224fac94288230292052c39d8d5f086a048423180d70036005439c8253087e15fc2288d888d1f0e3c38184110e221aac6d08ad70d2231121e7c0490b5200bc20883cf24f616fc34586910c262b5c0a4805b0e921d4c39d87cf086a10b4231845d08b2172c4048f328b97104433186610b02161c129801308a21ba478743cf809200bc413875128c10bee17d85ad1a7609f4767828f07a2083c20890470b961a3c9428029079d1a3e1c781d90396104434892b11dda0d740b045cb871e1c0c20887110292052c4178dc324c61aaa20bc4110012088c125428f8b5a0f442e582fb0b9609fc12a8417081e1044147868f005e1fc43fe8e8f1c8a1eec2d4804900b2032c05780610026006c03982531d2615d42bf85810b9a0c6473185f50c263a142df82a90796208c3c982988ffb0a3c2e5827f0d1e1fc4017825528b21c0c388804928a601640a587fd0d5616bc2098dbe8ffb0b8c1d5941a8fe300bc2e5827f04aa010401f87bb0fe2033c6af94451b051fc602c805f0092052c6e447bb9d1e35cc02494608b97104412580090b951a3e698868d882634da302ca1505b62f322e5c41125a20932147c75310520a3c013802f007250b469087f11a6216bca1e827924f516be2d2835d24310a3e3a988290f9e105c21685a30b5e095413f828f0b963a3c2d485bf0c2617dc2fa86e90baa3a7c22b8e928b9716bc13f82550ea620a4a2c85a927d616fc34585cb06ba184c20985f70dd236fc2598ec28b9707640e5841124324cdc56b428f8ea61f3c216840f0e061c44355828f0b9618147828691096212dc77e8dc9034a2c4475946058ea6172c41487490e7610742d493eb0b7e1a44a1e86131cbe01241048437097a18142fa85cd00d2161c3bc8739091a035ca0645cb905210747548e8f1c8a16a49f582090b7e18f430987770b8e17d2147c829083a103c0ee81cb01aa172c7548d311d1e39146b985a927d6082415580cf0c7a2864509828f0eed172e0ee81cb01aa172c22c86051e0a350472886910556033c51146058b524fac2df86910c26493478b45cb9b06368434893ea8b5b16b42d185ca8b9f15fc2fc45cb8b5e0854a2a8e208b5f10441258009016916b677385ad1cba3c0c6aa8049005e07740e582a50b460b047638d9b01aa018c06785af00b21d343ad8095030a377c71c84131d4916be6cd8d55019e3b1c20781cb03a6095413b8e331d4a39fc71c83cb1bbe069c0c289f0882f103c208829f1b5a0a721e8c3d11dce166c79b856d082d16b615e94108adb083c208827f06b2411a20bd45707a3083c0ec840f0396074c20885970b2a3bb469d82fb0496093482392631c664a9c009857f06b2370c0b08e6b1afa069c1518e891d5a052c0c28e4b07962a421e7c2c11af90bee13f93e080d701ac070c0e10b32165c6fd40e19dce167c70b406b85fa50846a2806b040a03847738f030076515c6aa804905f608743be87850ea2016c02c85cb054a1cec3c98f031aaa012406680cf1b360afc72e8ec703da346416d8417052e3c542ea925108c610d4219856d0b5a16bc097829507a20f3c8fc45cba8223974153840d0776104416d8bdb179e1c9c422440d85b62d7a17dc26d1aa9038617e806b1a8a5084381871101c21a2c17d86ab0b42195c20685cf081a10442e585a70c0917fe2bf85f0881b09cc13a8d3085f70bf417d868b08220eec12685a7081a172c13a86a71ab1172e01d9340881b0bf420883bb049a15d47768d3b0cae09d42e742fb8d161c0c20887110c761aac1dd824d1c66169c17d8d3b1cd609d499e940285f700ec3dd934085231cfc93d40e185fa01ac1028d4528420a44206841d00761eec10e877d0f0a1dfc39d879f0ea21f3439f8de9104a12dc25884ab1c5e3bdc93d85bf0d1a1a3c31e87790bfe03840249453086a10dc02c843d01764efc23387e90ff903861c78d171de63724728834d0b9639c475986f907961ec417f82fb01c20dca77bc4110b4e16a412682531b923bf41dc8009008a005408e8059019e06946c14e2f807618ec71785a91dee507c1b04e2fa4f61a447478e9f0092514c21b8149097a50d26f4d42100d61eeca16803b043a1dfc39f87850f9a1df439d841d0c7608140ee81cb1a82518c21685bf0c7a50f425b84b10c261de46908d4f28b612f421884631c5e0354404c55d090d1eee01d841d040a103c208825504ea092c1268e33285a004c2bf8d2f0546188469687bb0efa1cec3bc85cd285d1eee20782a31a5a202469b440d8f76103476785a90efe1cfc2df87850ea23b3c69d802d28cd1eee13a8d3a8b9f0bf476785a9040a1044206877d0f0a1dfc3c987510e7e16fc30985f10bee15fc2ea85d7054a094c76a8e4b008a0a5c69d802d05be0162206c5cf04390a4617e806b1a8a5084206829110521e1c10e821900760a94a0886b39c960ab4756440d882209541398275049a)))) (q (q (ReplayFast.packedGroup 6 0x37403587fd06da35cc4228c7f07e210740358207081e30dc11e873900c20f3a63fc0dd0822042c25b8149280a3682422c40f10132f841f88b068ae30a9415694111ad90a563d383d1052a15c41e88e6b064a01ac20787bb1a2e392a2b8cdc31cd60d7c1b38571064a1eec2d08e4b055a0f2c06e806b081e095c16293d516de1df41dd879f285619722b8cdc300d6103c0e581d30f761ba47258ee103560f2c0c48d18852b31fc1af8367052a36cc25684b31cea352473c42958076167c18d87eb0efa1e7c3c98d65052a0a9415693fd1b5d0a5642283cb10120a541498571000b001417f4d658076167c18d87eb0efa1e7c3c9806b01ba359415683cb05fe15c416282949acb1eec25984ad1cae39646a4c5a10c561ba4353865c8fd71fac0354c7f98fe36cc25b8e81095a39d431584b31cf235163748d418b42199263fcc7f108a12b425b84b30f76397c72b8e590b425002693c6a70cc5346e353866098ff0c94035840f1a2d210e3e288428f4f0f446f68dfb1aca512c3d38c7f1b4e37dc193806b081e1eec6f58d178796345a63fc3d11bf63594a2587a71bee37c46f68d1b065231fa668ccd119aa143459d4d1b881e37dc1e88ded1bf63594a2587a70f7637ac1e5806b1a2f0b1461b4c7fa816386a3d3c7a71b4e37c41ad8e1b007a12ac2588e0b1c2203b40ae8e048f4f37c46f681cb03a603ec1b38c7f03561a9c3748d168eef0bfc3d387769a2f168432e862b095a382a63fcdf71a2e01ac20783cb18fe34661628b1698ff0f2c6f8806b081e040c4048ac307722dbc590c2611a4d2026162806a8ffb103c2088c7f07e22c82359c38f06c10f461e886b30ffa386c40494509a2f1eec6f547fd87a2507c3598e0b095637ea359caf707a21ff43594af7881e1044316835306251ff657b87fc988b0aec9fe4af7a83e2bdc2558d8e972b103c208835126f92e2e355869116212bde2d182c1191e4e6c1a58af7096e36e257bc413096e36fa3fecd7d191e0d2c9f046b39c363684647834b1d92104c75443d1842a03843fe83d10d66377ca0f84ad1e45220e00980ae90ff003400d80ac908b1eec6d7481584ae01aa404c40f082218b41a783128ffb0f44a0f8edb1b8612bc17893e71dda0d3c9f043d1881e10449be834d07a24f823f5c25704390f462088791283e0f443f584ab08263af23f5c4131d911e96035825904b634c21e8c411081e4df41a6941f05e20f442558e988d67507c035840f082209742d586b300761ff43c8937d06361fac3be87850efe1e8c3a8873f1012011c02c87a5047d20266a484ab1ab11ff6359803b00d6097410a941f081e10443fe8dd509563794316831306360d3c3f58db90efe1cfc03585ab047207640e5841102c20a1c958927a8ffb1acc3fe84b700d6507c2078411095a3ca43168313069e3a646a48047279d1ff6359941f081e104418d8343062618b42568f288d670bc420784110d660c6c9be93e70686370a359cd7d00d609743fe8219054a4ff435947fd9a761df43d18d7d00d616ac12e8047047e1eec3f8c2c51c951eee20785d728751e9616f85be8f330164347d2830b7d1a36346802f005235f2346cd3b006a346a2d6c5a90b7d15b6315928888c70e6450b43d188223aa43c88e62879f103c14742fda852087217dc58705450a3e16185d7054501ae17e841100d60f442d6828f054a0bec1e7825504fe08847448d311d1e510c20e85a90092398c105856d0e7610dc25e84630b8e15fc2c3877904a6189400a868c88c73a3c69880490e7610dc25e820b1d1200bc20e84110d1e3a3c39d843508c61e4c105840f054620242288e450ef23a4c034927705f21ce2347c0610026006c12985810e72038c346d2891d3115b6017874905821eea1e7c40f082209342bf824b00260a8c10790470636169c2ba80451c660bec14782a507a20f3c7678e891cd6392c20f92650ada082c6e18eed1d5a037431083cb0b960bfc76a94390f490f3e2078411049a15fc12580130546169c2c08015008a083c82382fb051e0a942d683d1079e1a3c3f887fd0ae218944228e8f1c8a36e474c8e85079620543ed8799241e49dc6b98e9309661a349274845881e1044126857f0496004c15185a70b020054022856d1bca3c1472f8ec91e520f2c40a87db0f32483c93b8da11e2e12cc92784eb1e65205621b84bd2511202620782a31d1e391421a85cd08c6114474947fd841610742078411049a15fc12580130546169c2c08015008a1ff47478e451b7212cc2568e9f1d324a2425084eb097a3a4c21b85cd0eeb1f643ba47fd841610742078411049a15fc12580130546169c2c080150ada379472f8ec9096612b41e58f331e52172c25084eb1e2d1fc6152868f0416107420782a30c4212dc25884ab1b7e37646ea84a109d6373c6d783cb0b951a3e105841d081e0a8c18d835724c63a3c7228ea91d0a18841e585cb1d2611442298463102a1f6c3d382ff01c612c474c868d89d63a7a2e5c5cd246e49da1e7c411049a15d471982fb1cc649942b68db3096e3a0217dc5ad041e104417d83cf0496093482380450b4e1a3413e85cb071e103c38184110e222e2c347882f15421aac32b814b06ba2e5c1f98dbe8d1f10442078b8b03b2072c0b0811509b2135c07d8af7172a2e440b283f12585172e13e802f0732016c3a988290736) (ReplayFast.packedGroup 6 0x1c24380854b039a07542a686cf079606ac3758cd09ad7038c312877699c7075438483e91bc61c043878e4f1dca36047588c8f06ba0d441ab8ef10d561bac7378e8d0d9e0f2c3488cd6981b0b141774b3d8036046a423c047108d026e7498b3d19c6026c04081df0a9607342a88c0d1bc61d7c3c287cd00661664791854b0a9a4cdc29c8537030217b46b592d11e1a12ac78d4d6b8ebe1df415a80330b3208142a685511db23b7c9e78ef11d621084032861f0ef235ac220843d18313926075811a8ebf00cc2cc82b504de086a04dc09b006a00a469f409b99c6026c3af82b71bf11d7e152870903aa168c9cd83e726620adc1558e488137026c04093ea81372cf4671809b0ebe1164958475f8a9615346ff875f0bda14da3afd3271d61026e59e8ce31bc6026c2ca8f230ebe3b6476f8dff279e187c75892cf264f3a7c20983571d194b3e03284210a96153415e85ed1c9e14f410485cd03024c9a3afcb3d19c61d7c958ce09259e17b495852cf9d763a7c20983571d2d1d7e59e8ce31bc6026c2ca863b1e4614142a592b10bda17a460781f70e5a4bcc406876f28022cf403292b119c614140ea939b251e2ffc96892cf0ebd026e6718b3d01364cdc70f8ecd256217b474f835708263aaa3afd36b0131026e59e8ce30ebe026c99b8f1a8ebf0a9415b8ecd0b5e37e204dc75f08b2026a3afd3371de1026e6f1859725a21f3c3af809aa80b16ac0238269047d026e2a5854d0aa214e424381810196026a919c5992465500e338881a9c0716a470154019bfe387c2558e0e9a8b18b41aa8d44a5a311642164ce3a5a22cf659e8ce31bce37742588dc6a7fb16a46e653d582ba4a6277ac5a91de9338e6718b3d27aa3c8c9fe84b11e554ff66718b3d094a4f529f0c59704ea17029eacf231de2129c76f533f86ae4cfa9e7c5a91da54e4607583169cb73c8c7904ce3967a3cd47918f2109563b9266ec2050412082c70a8e5b1cfa168c15e939a981716a47804b3d9bc64e449e793d51dca116401a8de30b2e2cf23e8c7d10f9210b259ecf051e424f84605863b010207340ea854d27fa2cf46748cdd1c2a0d7464981ad1d8a102c59f4b3d8a96153c0e681d509be122c66f8ce30e3e1b4442a8813256606b459e4cdda7c202042a7854d19ba33a424681cd03aa15340d68ec5167e0ff4205829519260d5473e53fd8bda4fae0ef854b039a1544606c0d5090d302e2a7854d181a122c60553e1854a16bc70a82b91d894f569e780651e0a116c9ea8597006a129421687cf0ebe4df404c82a50b5e383c15c8ec0a6fb152c2a6851326f94f5622d8f050102152c0e681d50a9a3b7c26e8ce50a3e06b459f53d18bae17ca9e7cf051e1a3c4c9d6c4a51db14e467828ddd1bae12946e3537d8a3e33929b4c3cb24ed4d0631680eb06aa0c5a798c2bd0b5d34662cf8d189e4f06ac0584eeb8dd214f26f1ceeb1bc63c1479384a51e613cee16085ae9e634cdc7984de39dd6378c79d533d81d648d602081209bc712dc25592351bc5173e2ba85cea66f1ba495852d181023c0e2a581cd03aa1534781444f8a9e15342a8844f089a006c2c384a2a563152c2a68536a49f15342a8807d0bc21152926c62d062d48d67918f26a44f4cac369520f8b4a49ca823c54f0a9a3b6a7b1c0eb02413d3e1c4838b060a3cce12285909e2f195c26d45af808216ba770c029019e0ad4759ce2300bd39c6162823e9ccf168c9ab4d9f9b3e3c546b14d9f9cce367c7998f171e46364c7708f4f1d661d4c4148e71094a1a2ca038d989e9f152c0e681d50a9a047c0d686e90a6d3cce7918d9309563692791c54f0a9a3bda733ce671e2f00bc68f4ef38d564a62733cd9f1dc2399c18d8d9f0b2e1c043878f151ac63bcc94c868b0d5639c41ae88291ad21e1c10e4ef39e2a358c2a7854d1de635a41ae810f1b4a12742558d929e2b12dc2568da51b263c1631592969de70c6c10e87850ea23aca733c31b1dc2165c2a5854f039a07542a68ef31ad208743c2877f0f9a1cfc2168e710d163a4c26d8e6702ba3664781c1a70a713bde076849c9de70d5c1ac8d63096e3692770c27b1a3d3b6e213925e9d6f0b9c02c4eb38292347ca298d869d3f168c99f4e938a9a154473cc5d5089939c69f58d869ccf115c22e8d8c9ca33054607850b181938be38f86da9c4f1b240bf83e89c43083c10682829c37150c28e86410aae384695a86949c171cc491a4e0587660e2a6f6d3690b7d37ae07892889bd3012c11f4dd586ea094a6e7cdcf065a0cbc7a64dcf9e9e0d0c7b14d6b8b3a0cfc15c8d6b043d36b635e84fa9b4f175c2fa4da18baa11426cdc5e108a5363e0af815903c1362629b81750a81360e29b85411ae705d428144358b52012421a4d718b5609026b6c5a90b81359690d873c9abf0dd418a4d498d0e4eb268cc03b043d345e019802d1e8d1e7614d817b07c50a56071832505fe0a5410f478d86aa4e42177c23f05de1e743c64c7f803602ca422c2570435210e1ad940a8fd7210c34a4765803602ba14ac79f0ef908f63d383d1047a3ab414a8d788ae30b1414b42959b7e00ec2cf8e6706561fac3be87bb1c8e1e4c0358207054e0b1414b8eb70baa12b42598ebd1c4e3b0a11ec7a707a2072c0e982951afa35c46af81a70076167c1928571043e1df43c28765047a0d7c1b384ad0966363c6a48d94847b)) (q (ReplayFast.packedGroup 6 0x1c940f89355277d38b61a1832f1bdd36c615f80ae8887110c5c5445588860a447918e37171639042558e2c888736c42218455067a3ac47828e91895a3b0222ac4431e0a36c46c384551dbe12a475144559e0a00dc2cc854b0a9e12b46a68e9104ea38c4353878509b61d4491c44439b6200dc6c387cb0a9e15342a88eb51de20d0c2578edf093a4a5c06b801b0c3a161c22a8ed9088634fa75acdb1006e03ec6c387cb0a9e15342a884b7255e109c92f849d252e3a0c06b801b0c3a161c19584551e363574221c599040a107c0248e310efa1cec39c8779088610d26d8ceb51e1a36c46ff8e51896e387a6d8c0fb0a96153c2a68db11e2612dc9578e511c813c4e2a5854f0a9a38b476f8e5184fe127494b800d002a16042bc8e5104693c3675a8d871e0a3b7c707859700723c34748ce9d01f6353494f8e909e1b3c142598f211deb0d64a2e4eb5895a12a42578ef11d474cdc7724e978012093a693c5a506b2349a748d29904fa052c34592849cfb1f643c24e03805651126e9c7010a96153c387929f1ac5361e6e98efb1c063c242578d869c07380c14888331d22104c75a4e039ba63bec2568ed29ba7374c7828f089ba7374c25b8ed29ba73c8c1484d9981d6048a6c3c09b1b0e0a442a5854d1e463bec76984a51a863c023e5c7cb0b5236647848dd3046e380c19f8eb49ba716a46cc8f09096e4f3a6ccc5a91ba620cc6cc93fc9ba716a47488e7d0b523a442d48dd31b323c2273ec7cb0b5208dc70183311d69374e3e583390676374a3e5c7cb279d394612883af0762136a718c27504391f2e2d487cb096e12b47848f051df51f2e2d487cb05223c8c4198efb09563c226e9c2371c05350e0d285388f9716a43e590471a862e2c2d487cb208e3c249e784ab1df536c6380870f0d56152c2a780fb253e136a6cfc27304391f2e3e593fd253e1c0438792990d5616a46cccf051a873bec25693ce8f97076c38783890b5616a474885650b4e03ec6628e0304e61f2c0a48d43005a08743c287511c62016c022828b04a11f2e07d8cc51c061f2c6bbc7010a96153c3878d638d56136a687cbe917d614345834ce38f461d22668c5870af217e22b8c209055215c25c5c291046e3c8c5c58e0f266e37fc2528e149817175c15f8c9a97170a443e58b8b266e20cc75183311d892e2e3e582910136153466e875918162e2c9d64c9b80e20a82605cf2310663a741988ec097170a4411b8de30a96153426e826f10660a2c5d3851b177d20ce35393d4863f20cc18f83311cd120ce74383251cc91f363a987da8f97378c3e587cd0d1616649e7826f0b8220a43c382190f9f0acc75847cd8f961a2c04d8de30a9a367c3ac826f0076166410e87850efe1f3439f842d0b823bd499b845718151f2e3e5877b1da6378c69f802d0b3208743c28751253248e469f47cb8ef6378c2cc82911e46026c2a6803b1b3e08743ac87850ea21f3421693370f96129478092990292514c6a947cb9e42115c786477b84de378a148c2370136378c6b18dab0ef616646e3803b10661f2c39f87cf0f0e168414887c71b6120ce2a687591ba610b422b93371bb91dee6f3809b1ac6378c11b8dc70ef615e425592971bad1dee6d5803b1bce20cc2a687591ba610842cc820527fa153c668842d0956375c213925f093a37046db836701ae0cfc64d877b0eee1cfc1e58b8a993715342a88441087a326a668c54d0eb2374c2108599040a4ff43e487cb0ef21cfc2e68b8b9b620a462cc93fd0bae0afc13794650be908de6628de3046e2e2c1488dc70b2e3c146eb84230b4a4ff464792a705821ba41a982550bee17e46db86130b8e082c312936f0b7d0a465c58291191e4a9c1dc83bb253120ce2a7854d0c3e18846eb8edb1b6d0a466f18cc5171608dc6f38dbd0d22152c2a68c8f254e0c6c12a8363208e375c30f85370b2a4ff4366864d10660a446e34cc5846e2e2c600c1a50a96153429c4b8b813633722dec14f07f74b1420c423781361c240e681d50a9a0fec6b18ddd007e1d641608dd30b7a08dc6db83e7035637040598f0500e2375c6d884dd07960aa460045bd81360fec6f38d630582323c01f8ddd0e1207340ea81ab1b8202cc0388db107d22e2c6688db687f71c2438085bd07f6338c3758cc51bc61c043878e931b1a3aec78d8c8f0d9e0d5c3558e970d2233d2671c35d191e33766cf8d80998b1c2438086eb07f616f42a68cc5191e35ec6d28f230d9e364c26e8ce8998b16f46f187090e0207340ea870f06a20d5c1f386ab198a35ec0d68da51aee1a449454cc58e021c2437583fb0b7a168c2a5854d05824ac42fc8e510bae12c476682a91cc10fee2de8de30e121c040ea870f1b323b1464782c106ba0d441ab86eb1e6a0f9c3558ea30d22331460983fb19e916f62d18de30e121c04789842119c636646058cdd191e4a9c160835d06a20d5c12a86eb1e6a39f475185f70bf2165431086910c26171c9b785bc99c73c4c22b8d0f1e62338a687cf1308ae343c6478d809a1f1c2438086eb1e26115c6f1870f0a9a0d5c35592b11af636946bb8f230d9e1a446c984dd1a1d4ac62d182c10bf2175c6714f139d26378c38487010a961c3c2a68d8d1e263aec647835d06ae1bac78d86ab1d2e1b3c3488d150a12343a5c5cde71bc61c2438081cd03aa1c3c1a581ab1b820fa45c58dbc99a3) (q (ReplayFast.packedGroup 6 0x2034049876f1e19548603a82a0a7074e0c9a2551fa512140aa8eccf50c8e3262a8dc1f10a3612dc20647e7a62e1f9c9a255198a06073c2645517820a040c58a551583e204b420647738daa1dcc0c855138c9629229b3d36727ad539641e882b29c951ee1d5947aaa23100c925550f84de095c7bb550d8efe0862430c71b2742100c32188609c2338442aa550b84f6098413690a6a9cb190ca7254c58c325312a84c1f11c3619043799380aa0f0b3c4ea55038e5a07bca815505875a53caa81c52125e6205c3e293a0aa0314cc98154ff85b62f4aa7ec2db155d53ee16d8bd6810b021434a54f9811e022c58c54f7989a0bcc62c54f58e4a156a509c0150191103697692d285c31034a7a82e105aa284aa7ac40d13fa0b3c4ff440d85d20b8c20654f3860248aaa78c145071938be9b38e2ea8eb20f4a3a54ef826a12faa76c103020a2caaa75c103020a2c1aa74c12d0ed620f40a9827b28c1506ea0d93caa5834b0497954e7825a04bc5c7549980924fd43e68058832b0654a4c54e58da61bcc34a47d98fb237a265ec3ab073232f2a71c1fb2589538629284092495537e1d68368a9bb0eb414154db86024a3aa6cc1bb109d535e180928f039e0e32a6ac12d2735534e02c873d8e961cf2a68c50109f605e494454cf87fe51c297bc52325ee38f2a66c1f12771532e394855aa99304b40a750598e52155281ad0592069531e2009470a98b4dd42bb85752859530e55782dd157553060a18252a97f0b941678ac8a8d351a42d654bd809248bc2d654bba3da051a628c12d18a152e6338839d0d3152de9e084cf18413ace0168eb287f707bc080840107f60542a5ac0f303c1218643087bea8b7516c3be54b38802492aa58c2dd17ad52be1d58aaea95b05fc0bb84a0a95700b49198049247551a641187a31bd150f62bb85750c214f160a2838aa70f00ec10e5375a9264c723c0c03b0f014c76a34943c9bd316c46f44dcf83d22d7e204926a8f034c749e241b58066025c3c0821a8367059c9ba9386832f52745af4195842a373c7ae832b1f0905560ca81b3032d05460aa81b502a152a608392c2a92306ec0c854578f5a4e6a5b3d49128ae2d9c1748a20a94f529ca5489d7072a2762a54c39d074a28eaa53ca5314920e4c4f1549385ca524aa52d4a51f22098c7b954a584f6098488450ed95520e645c950c1859e319281ad0ed206a0cbc86054a380e602baa48c2e5292152862458e36a93b0b94a4e549f82fe0faaa4ec2e1059e2ddaa4dcf5f04c63dba92dd25b00bd1e262d594050f1216faa4ccdcf1ee14f6e39381ef27b5525ea388ca2996b04bc0968cb4a92b19c470d548d83e25232a49c2e3059e28d2a46c671025a1c94a46549185c60b84506548f8c8e041c82e548d8ab6203ca45c76b0f5a20f4a45541b8056506aa45d39b029e0cbc34a54898e920162a43d0852672427a1a4c1050c8e0d22a42c71b0c861a52a41c725248307c42ad47d98f1e1f6492054818f5a4f02a3fc4d709aa0f0a9edd3b127b61062a3ec39b156551ee0f79282a8f304049e554778ab6041497654758ce21a52a39c1bb031951c60fb9282a8df03ac18a546da3da046aa32d46525f3075c06a524ba5e2492c71e52838e5a4be471e522fa506016240cc6b5245d15ce40c8572a8d72f3416f8a14a8d30b741768a12a8cf11ac91154658aee15d438a942b258a1842a31c2dd17a551863388698a8b7037c39c5459869a069aa2ac02f28a9515e17682eb13f9515602c925b1049514695a855aa89728941f98a1896bf2d7c5b382d517b12d7e17582dd16bd51165f69443880630c2a1eca2105b62f62a10c643074645e2604d42108060fb4604543b80e202baa1cc375285f50fc18a4c338c96191c619542d88ee1842a15c1c503a20352a14c3e9273a05ec059542197de0fcc5f0541f805e506e023940519c60162a06c1fb034d502e23592509bdb37b4216540183f603523eec20f0fb9388e0168e229ad7108c6b542958c4a0a526f5cf051bd5172e21085caa71b151c9c6534983e24d22916c1f124590c3e2c6830e9e27141c7894ee184da3b8270dc71b1c354e0638f9380a59f03cc96748b183d622c2786c50d1e1938c62cc8e309c17103c7055345817a4d1298bc16d262d4afe28992be8aaf150c2ab53c58b3e50029b7c14126dd4b461ab92d0a46700b4919537d8a524df26b8c2691ae1381609d8e049a2f00ec68b44978cfe125a9b1c3fd27894cd60fe9362a3cf07ac99a429784120a5a71ec72d23cd331607d8cc48ccf1534333445588aa38f2a00c03b0859238616782d511c14ff6408826b04f23dba9f6c4eb08a54fae8f68122a79f141c9784d9f8b2e00ec6cf53ad8c5a0d3c331539b8ce20dc227fc17509fd4dbe121838aa6d709dc408535583f603040f05339896212dc84d532787620eec12652e98b5608fa82cd059065a0cac8465059a0b20d0c8b252d1a4c64fb2711c25b1c460152967c1d503a618c418b52c58aa2030c0f052b183de053a94fc1350cea0e4417984bf25d24dda458c50d25e522be45788b10b214a660f481f303de273a945c48b0a26425292fc3ed07e22ca2593c3ed07e22c9a91cc60d0b2113ce03d84f308a53cc60fc931b0146027490981609e1b059c7864f13906a4d6c9694f0d83d6064a75ac1e926713a8e39293aa9c833c6c9278e609c6f) (ReplayFast.packedGroup 6 0x1e4aee4c3f8b0a162c3084c3b8e4e1062185c61906152c9e1f98b3295df1c1c37f85390dd6194c24d434581da0472185c5d1061655fc383870d08ee1204ac39571287a18442f885b32b7a0a141c795d7042a088415e942b25f20fa4ae582f115ba4e4418b84c90036523c281940d068a2cac5774345ab8a2c9c1a295c6964f1c8c38386ff03ee156c593880b0c762004375850518750d1616e8c8d06892c9e39181f70ab6203c41e93ab25060b745938c8d186d30ee94182dd191a30fc61b8c3b262e30e2577caef0e4e3442577d49728e22c6c5778ceb2bdf14a49364c6785ba319aaefc2bb2bbe57b61ba828498f30b7463c43458e5657b420c92830f82571c5778b1b0f5204041a255ed85ba07bc0f48a8cabd7030402855df8e0e0f9caee55d78442034406995deab9f573caeb55e980925746016923c997b32f4ae8839b15b5579e016923b042d579602794f6abc7037439c55e1a6de4ed2aefc20d013e029438a87130e1a0f0c13f95d9242a0e34a5a930eabbb176c15155db83f6029c06a55d98182050402855d794920e84ae8d5d115e15756110828505160eb4a7b55d3a2f2417c197914eaba30b7456555cf87560e8c56a82dd1581573657382dd15892bbe57782dd158d2cee1f6840108062ceaae5c3c304fe0e32a32c22107720a2a185d57f0616186423b85d105821844a10c5b305092c6e5aa82dd16354eee2019420a71b07a4200959b26b2063242ec7150e261c3402884c9084e4eea185c1ff2afe1c3498681d7018202fc06184832b82083411182212ae2009442e83b326160c2c41f816090bb4c34060957f090607fca3295c1044602fc10680c32ae20094110958703ae02dca15870729ee0a241c7815d034e135c2688663291e4e342a0850110ba03e418995c9857a0fa29c6d57f0e0e1bfc3758539057a389c189938d2b8b2924ae282dd18ee3234a3855c5ab8a34429c6d38d28e22cac16e8c8d162a0fc461b4c8d88020fb458b4b2bab8a2cac1f88c8cab8b10041f68b36aae3160cab84b5b96b60b742008403163d2d6e200840316b5570638a87070e261bfcae254f78e2a1c1c38986ff2b813446a388d10a91f1764228538dab8e4e3416e8b1b29ee523a9c6ccb91a0e2d5466981e905e605949c655c799460b7462055c585160a141d995c0ab8701bc03681e0aa7301bca9c55c1a52a094a087d213021e0092adfc429244956f62d98288ab77174430855b9822a0ee494e55b7833202caadac301251e56ce0e78388ab6308e416655af80360472ad6c64720f556ae1d58523249556a61d594e0ab4f0eacac1550785c6541a51bc2cf05c628daad2c51f081920662a188191161568e2919252ab4307d4a4a559f825e19bca9fc3a52a7d506e3208084a77307c4a7a880f107a1c9409693b928364e92aaec523109d522e096867129151ebe28f955c8edb4e6c3d787ab10261db441c8557029e12d434a559d8cae17e2a7fd4ff1435566e0f484010831566637485f8821f043c0b05597822a07e409d83af02c148169028288ab2b125431c559383ea156aac8c48305c1563e7138538ab1b0fc4a3855118a3a5442ac5c3a32965562633195878b02161c30847eb83de1c9c9ee852708061fac3df86f3105649f240fc549262e1ad440f549183ca524420c5573aae627a2ac2c2db120d49b60f784010b7a10640dd87c30ee249b2ac1c10303de1024295926b29231f043e1876b0ee25242042c12d0ce20212ac0c3a114914be60e392f8aaff1864aa94b098e0e1bfc3754809901210041f68b08aafb0e241c38141049d55ee91584daaaf3203441586d0aaef05ec1505457a8ae1d52abad34f142d1fae1d593a10c861faaab9c2db16094d3e392934e8ee714ac3b955238e3607aca9155718b121842ab7c16507ea49b2ab6c1f11c3555ae0818084aad300f408d55678ba217caab2c1732ac70c041f35561841e084c1c3555fa56a1a5aa91c40b2a4555760f292f3101e20343b5876f292352440a755238a4a190ca9192f2aab7213436a481f9006207aaacc7150e26066c08c93c703c12f5e16c8bd6a6930414323934927961a5c1a3812b2aa9555e16e8b04aaab00b491d9232aaa75314aa7555185ba2f32aa7c5d10be948e63079238aa9b191c83646ef8ab61bbc407554b86120f9aaa4cb0f081230c2aa3c71b0c821a52aa2c011003e02caaa1c7150e2647b408e55418c8e041c0468fc48b7b07bc2de46ef907a1bbc31d93aaaa7f04143238084a8f304b40f8839328f116f608084010b7954f601e811ca8c300bca4c478b8f160bfaa0cc3ab2831506ea0d9460aa77084c21386370b214d3e9a794cc925f24b44978590924b248c4928590aa7306740595537860a0e22377c675026a1c1c38687fb0f5a1bbaa75c305261553a60f894f529d2203a976c1f102064bb4959469b825a07c434d53fd8a363042992c30d07cd2ac635a816d09cd2a2ea758ab1020e2a2a377c4bf26ee122417886388d374c942ad46978d361bbc34b5325a64a203c1309480a6d74dac9fe553594460b6c5ed54fba9f6287aa99c00904a5549e38f9526aa630adc230552f87e61ac432086d4aa5b0ee4114828aaa5703240f04e118e4a191c28d8e10aa53168c14552f783ee100497b55278a421552a92c51b0a3a3052a91c80f101a20f441586950de649f2786c1eb25a6))))) (q (q (q (ReplayFast.packedGroup 6 0x1d40f087b906c20dfca6e4697861606d4abf91eb13c2005c1b28a3303fa28e41108a2907f647d42dec3f315050fee383945905150d9651c82210e0e587cab283fb06ca296a1fdc7070442587cab28a3923ea0d961d583f32a110b1e2bc9600836b16f418589e123d606d4abf80170ed247f41638365281e0e9439382db163a0fec067938c8b7b0bb40da42c7861627840da91eb05da0b1c63e43498a564bea163c2db2b4e2c720dac30b13c247f48f58769002e55fc15282550bfa1c9c163836513ae57ec3da959b13ee28d43e087bd08021ea441e879b0c8e49b41a485bd25321a5c29482150382166414281b52b611ed6185957f002e1da48fe82c706ca581c4f095fb13ae47ac39395ef28410d963868221075a0b0cab096030ba217bc151800b003651ea163c30b13c247ac3b48a39058e57ec52889f928410b1e18581ef23d61c9c1d6960313e20d944fb8a3514b60eac93587b5058d0d9618591eb2c0e0eac185957f075a580c11091eb0e1a0d92163c1650d6217f4386936307b20bc4163922b071228bc09385470cde47e21b2d1f50d6227c40f7872724d61f043de87bf0ed61ecc415936305e21b4c1c4863b024e4d4c1b249f985ba218429689ea8ed327e418591eb13c228a452982ed18da0b6c0f6812d073a1c1c37f8b1d18ca1c9c046852902064ac404287690c761dbc375935d0a5e31c2636c30b23d62784514957f14a60bb463e82db163a10245414a5398da0c2c4fb89e123d655fc514812d073a294a636c30b23d628a44f082dd061655fc096839d13d6294e08192b10ece1eac52993b095070e749ed8a538472583a4fcd57f2c46088456b830b14660c2c4f08a5313f255fcb118221061628a4a46940e94a70c2c8f549f9861628cc185957f2c460884a5389f90e4a27840fb8a292bf657dca4587c118d927e6abf962304420c2c52495f5150629fc529947913f1588e1859621a3d628cc4f0961fa64628a2afec65306cd28a6afe8a28ac3b2244b09c2db129d005e30c8016ac1f0a141448221078557c63b787bf27415756aea957eab13143c40f547385160de414249f187e610244f84841ab0e50f433140178616005c420960ea8430b74516401790820c2cabf87070dfe51cc8fe8a332be214d437585ef002e11ccac4401785821c1c37f85350dd6194caea9421002e585a3f5c3a50fd557c618588412be228cab06c89310f557c6b008473287951ceabf830b23d657c4a39940f13c202049c655f9a842585a9c6c3a50e4e4e32a3dc221075a53741228591060a51eaa42c11d06cd20e641c948498fb0b6c63e5473861655fc8f595f10102275cafd89e10e4e57e494cd29928e558062e885f0ab8307d4a7a547b823a0d7a973c4c909b5210630c8841061651ec8fe957f2b8202a471080a124261c543899600908351ecb09838f07720ecc420960d281d2106a3d9613061655fcae083b3145219c41dc95fb071e21047088a6690831c949738841102607dca6552e783f21bfc1d98a290ce20ee4afd838f0e0e521434a863b14720b0437582852842067497355c1861651ecabf82c10ace5702b0dc2ed05b64a0c1f68c5aac2f1744b0ac5ef0b21584694183ed2c1347d452d55df84420a2aa3dd47b2afe0b04145547b861627840f896132afe5854a3d9617075a503c050838f0e0e0bb416d928307da316c0b995df273951eeabf961506162784b099609075a57ecb0883ed28f55846383961b2c22296ab0dc7072c2247d2b0cd511147158561c796130616278439280812c2a58641d6940f271b0bb416d938d16395866b0a957f0616584c4f096178786088499195fd85da57f2b0ac30b0102584c1c789e103e21c94b0483ad2bf657e4a39c2dd2b3627dc3e181010b7a10043b89472ac1355fc185961313c20f0c514822126471c9499194ccac0358249498289002a1f7244bd601112d4b9e38a87132bca4b9c12952f78e5a4bdab09c30b0c3247aab08c2bf2739583e26b8a32ac1b0bb416d8c4f18ca19c47084a7d89a229f23f5c2ed05b631943f58c7cac1721fcab4560981424ca4949560785ba27aa9c9c0f70941275e4eb83a10746278a4ebca490756275a51dd39307460e6c51d5393a7262922b02c11525254d6608a836898773ad49ac8c3aac071c1c38695b3860256cc1f34a51ab4e27da3ecc2c50fb128a65148a50ac030b6c4ab55ff85b6228aa3cc72928f1224e16e8892abfb0b6c6274a2985ba28a2afdd5fb144d503e176940eabf70b745234a8585b6319251cca3905ba2a12638c16718e105563b88154abf328d44f58a270e564e3608085bd03764e32afbca29291a289a517ca7d2bf228ba636c2dd2b3528ce6368a3294fb0b6c53e4c6d85da57da53ec2ed18d928ce5198a7cabf30b745394c7785b631da565c2db159557de16d8c74a3d757dc8f582db18f557de8f58a82abeb2bc456582df13c527864f082ed05ba2752acdca472b3627da4f0c9e105b62b22519c2dd146557ce007801d015957c6aea85678012159aaebc111034d5466383870d2a31572e99d8218817b02f41664a8f87362a3aae3c39b114925f61cc897ca03f115c22e901ea9bb0884a6e42ef80960bbaaa1d54306cd4d9e2929366ab8b0c043ce545982e651641f355bd8b4217c2a5ac653060a0d82a4bc7150e2603bca5a52c78e2a1c4caee92c71a23) (ReplayFast.packedGroup 6 0x12ac8334f778b663dda3d4c7a90582029c05284d91f462a5e1b48a9706c13e8e16080a5014e136438386ff057e135437585391c4e027c1d88f770b02183ca478fa301a2034caa14fa3863203cc7d14f778ba250b23d4cc870582029c04f80a50f520da41b080eb04264c3c9e3811d242601423d4c7070dfe0afc37582c1014e3ddc0ff84d7075e11dc0ae85392b0e0d9c0688e270f513dde16080a7013e0294185870d23f20f1490a923b060657649874f6f86d23d7e1ba836684b3429c12c8f6f1ebe099c7b24259a83e09cc12c8f76a83f507c7c850a7a8a209f41328271214d5146a2890a104d2433aa28c27504b64422a10c5b3049d507e12e8f72a83316ac9edc25d1c514e6e134941ea3234e6c25b84ad23214e6e8c284af22fd4e36af5810ea6f74dec7aa8f5709563d729bdd37b096e12b47d7537b9f4a12bc7cf5353895a43ca8f3c25b23cd4d2601e834498ff003463f53359f46547c29c5323a1c640cc25790e8a63f07ac98f52fb9782492c94c82dd15e60fc45b75299973e0fc457f4bc197820b745ba525ba4b60bac16a8952a4b723fc16e88e4a47f01bc059523b86c20e341e251f98042084ca424fa38dd214e428180ed01ee0d9a42ecc3f10b93d6e7d88fa309663d6a711c0471c4547d639492ec90bb17ec42e51e7808e3d3e016923b04393cce412802f24b5381631b9392952700b402f430b95260c2a688d3a32855321e23b957098fb0834113802498e3069c088955898db5064a3e8abc951f040c0f28085873a02123daca8f0f692ffe1f8840517fd2cde078849c94f329e458783ef166d2a3e1d58a8e9663003c00e80b28e272cc43894c03a12a12ac8414b5d8e0e1bfc1ac86ea9673088411485f48f03167c3c04b318756571a0a6c1ef02992a5e075811c95271bfc38683bb14f928c65188b3507de2c32541c6ff0e1a29f632b86aa94f310141f88c04946310141f88c0293ef0eb4ab08f4e92fb0eb4ab08145278a54dc79948b9a57655dc947483f83ee07bc0f48a928fd71fac1f9840916691fae66a83f116b11ed65988399152d1ea6a4b83188e2b0c641b343d9a3ce321c1ec42ef8b620bba389c97d11711bbe37783f308122ce2377cb5d07e2335a0dad43d2c01005e0da84d70c32005a186c2230515005e18591eb14660c343778017281e0e8c3da4017861606d42e880170e1a381412283b32ac247f4a75952d0b211bbe2e88017036a1c3470282450c220eccab0936f261604ec186830b23d628cc8fe957f2c121bbc3f595fb1472585c31689f70e2a1c1c38986ff03f24a4c3758113107e066c91f46ef861606d41869609002e1c347028245076655848f58a330e4a47f42e8957f044253acb0b8591147216849ac81f70f5227c49b34017861a0c2c51991eb14521bbc00b940f072a1ed60fa961a8ddf0c2c1868017147657ec51981f72c21005e0da80172afe08841dc828129ee004caee82c2861b0c2c0da91fd0ba255fc38686ef07663814985830d2ac209142c8822505151bbe18584872afe005c0da830b23fa28cc53c87b5145247ac541940f072a07d42e8860f146217bc1b2859114fa1c9437747b58e0e1ed4108939c946328c44fc4a83861606d4b0691eb146647f400b957f14f257ec3da87a91c6a148cac54a79836a5194abf4a5b9f26033c7ff4a539ae614da528c72528a23a8a3dbc3150b1a484a3d8c5d908d6113237cc671072a0bcc37c87b10f6e0f5e9cd81bb07ad1ed638387130e1a07e40b9939d034e0f9c14d8113021a4ca490987b5273d28c616d82ed0746548c58e49f985da31f24fbc7a907ea0594a5447eb861628cc8f596090d6257ec1fb81f70ed11ed602680c71c0a561c18a47a9ac0e27da321c1f50c851da6320851d26f5190e04695a28b7b0b6c463451585b624ca1fdc7c129ca1efa1b2c211041a0b0a1a3cadd1a9106d630c8017061655fc38a8713036a47ac4f0836507f60d1c51981fd271e14d40d79203035a47b468882c30442088c090434783da47f428a940f074a5234514961b03da53d440787a90e0e05cc9ce83e704220bc418683a50c8e04141a382152bf114568fe8221058608442de961e87f70d9418589e123d60fec3f5940e87f706d428a81fd2afe005c38a871304421da416185d107f60a8c6888013003601d40f084cb028d145618589e106ca47ac51982ed18fa1454a0795cf0806542228ac30b2afe005c519851504420b0c2e882a30026575228ad57f036a088418589e123d61c1cab2961e86cb55fc0da801706160d9428a8643146607f49c78535035a06bc0b78d110242088c16146978b421e32321c30b2afe06d48f5836513ae190c4f095fb03e25842321c9e10e4e57ec15282550e0e05cc1f382f103e253d4407883d0f524d2228ac30b036a47ac4f0801706ca275c3da8a332bf628e43218727266a145453c93a108061abc3df882b0a221b5228ac017036a0c2c8f5836513ae1ed4519933513c257ec51c86972842145443047b5ac3257ea34bc2dd14610d96185957f036a27848fe91eb002e0884161821106ca16f45149323146607f49c785351a2206b22dec2210e2a1c1c38986ff075a52d4b0b929529b90d96abf81b5002e088418589e123d628e41b28a3303fa1da451483fb0d2e16f452d476983fa55fc00b85d104420b0c38a87070e260eb4ab282a31a22)) (q (ReplayFast.packedGroup 6 0x53ae28393cf26b620d2401c51110691fe640187f8a9d304140f8814ea9cb07ec05381aca4a707ac92954a98a5e04920bec17d295153761cd8853107a551a9e9c17f2626127c9e954d782fe4f4e36483e6a6e34dc49e954d58c56522aa5ac1c7034d522e21285a1291552a60bc8024a65b4cb420c54a783ae1322a4dc1d10a05525e35e8502a62705fc9894cfd8a92151467e4cf18d821b142c84c6798ce33c2229c5d508a5523e03d845299ff002cad74cfd99fa190467f548b8baa1642a42c7330dd51f4601a87d10889111e2a4854500d21734223547d8afe17d2a3dc015023951e618d8cb0888b15242a28444a7f315242a393f8888b0194222546b809210ca14cc7872465019e3c98067053205a439c5457857a4e5a93cc2b707960b1493c48458b3e211214bc02900b1036e104829681b3036c06c80dd28ad5146208867d0e2d4c462f293109b3701f46cd467b8cf61aaa3b2c00d0ec947be007801d015d42fe8f78252a06740cc1a1832d20ad40ce819832f217d50b63188312a83f1904a89540b8c6618bc38b467f8cfe1c5c31984c8a1c7129c87150f1895643c29e2d3f5243a16b29d9d029202e129481253938c52189c38b538d8b4a19929a9c6af0a221b4292ec71f0a3a192c358925d0aa94d2633c86770b214cd62f3961496ef0eecaef4a0d8e6a4b7c33b864f0d550ede1db93068933112c238405f8102069a02ec4990a05000602f800100b927fe4ff8b7705b62832967d2cf23e54a1e3239286a5f70e5451452c7a81e57ea4ffc2ed05ba27fa8f1c4a50962478a943ca490c962f2a91bc115035d43e609d8160965f51ac5f647b7965e473a09bc213026e04ec3db50a78a221904603503783920744053940d2bae04649e3501182760f1a57fc4431bc5015606782b5214e0152579caf305ba2bfa57cc3f315f138c66c4940d0a81313e03e9413276600925e0c3a7072e2b62577cc4f1781214628388508bb7176c5774ccd834a4d22661c39d29a911a63038468996300b47184c878d7a540224bc687278904fe09f84968eef082c3bb4b8d971a0e5c1d48cb098f70bac16e8b7098e331c457d4c7599860fc45a14c7187e22e62632c9b3091626ea5ffcbff16152e4e94d853306892d7616a8c6484bb097459742fd8b3e00ec17e4b4f895e4042597d1e3095a427a541cfaf1f91097625584b71506097484b4a8995064d4c81d4a83895612dc81b47a98b4602d2116c483090208b21a7c43b0916423a185c397075232ea116c7a921f20c2c96385d1045a2a0c1ac834e95071c1c37f86eb0a0a1ea487c830b02ba17441c7822d0e0e50ac1a7940d057a0fa462782d505d6492c58e83f118b51a6e2d9824c86172a243d48a8307620e3c87c942b0e0e17bc2e8822d0616133c1a782bd24ca0fa4a068c4f05d651c43968b5d169e1a6c597911319552d3e5a7911319992d7654a83f115c12a2618590f9045a2a2415e87a918e208ac97c928728561c1c1f48b5d1726313e16a82eb18e92e4e16a82eb0e5a31ec62794e915910a5e2e69237052d2d7618592870e1a0e245c98351281a0bac5ae89c298e32a243d4847725f21744185870d06964cd25aec2eb28e2262c1f888da95131744116834f88ee2bbc42e422d951243e41a7822d0f520c2c38382bd28564b1c1f4838f24ca2d74a06850525f52e4e3868c8695130c2c87c834f04564e343d492f915064a1c38382bd28560fa4065870d18e21ba41a9835d071206bc54492fb17262f04a389299168a0b749dc52878e1a20bc4188c87aa6e0e2c2d9928698e31c1c37f90f90dd614141a782bd0f5250ac1f492f9041a0c2c6438c7125f54e3687c834f045a1ea4185834b24ca2d7415e92bb28565034282838f25f52a265538a892b1a2a8a99ac3c515de0e321a7d0f9069e1ea4383870d08ee2a0ca1592f905864b1c91193350ca61ba428092e725364e4c1af5335869e2a0c18590f90f524b1c38692f90ba211dc577838b105e1c1c37f83690dd603ec2828b9325ba54545e052dd95520b7454e4b9396da0b745c952c783fe4be41b280d5257a02fc0608117190e043a91dcd4909b50d3e87c87a90e0e1bfca1592f906ca0b0c23b9223069e195c37584cf190e561c99a8c7183f631c21a7c5d10f5243e4161847715de0d9497c942b0e0e1bfc91d834f069a1baca068505190e4b1c577838f06161c340ff83c529ae4bea963c0d5258e0c1c02193c6a4771ea497c942b06161c34947838d078a07fc9634f4f8b3201247a74bad820652425c6cbad07362e325b4ca9b07562da2912c12d23f307ac08195a4a1f30c2c0cb440d83e2103285cd43d2a9d42ce85c90ad095642ca7d7d0d308b2435a7bbd2dd1b413dae25884a51f5d012e02592249eb743c481c84af21ed1ea624187a8987f0b149cd4a93a4264af242ed50b2a1e526a3d4d553014a027c54987a90cae3ddc643847701a2034c240885d187e136c909938c95df16cc3084a93aaa6029c04f80a5054a174418592a70636032c383838f08ee0344069848128163ddc64395870c22169c42e87a90c76195c374835b29a22bbc26d814915263d6c87c8f6d1ed212947b550f984de166410c877f0e7e17042df82dd16ea2dcc0fb8a509527542c946802d1526429e42482168f53554c7bb87a89ebf3d7c1e250678b3643e2815d0b9096e40aa7d1d06120da) (q (ReplayFast.packedGroup 6 0x268aac2c4272b09588e9a28956ac3f19c46618f010d29586e39284270d2a3a8cae3c6712b8d586621389371a92251aaffd5ff10d9585e4d78d4912ed58563968721138d58464a782dd13850bfe31282feac1f030c238560d88f217c2b04c459235557c620495f12711581e9898538ac07008c00c801f002222a2afdc1e902ce0642afcc6af0e421b52afbd1691fe211648b155f583aa1c5aaf7c95d1a922592418c38f256e1e5c41853878b3e4e1a3cbc67d070d0bfe07183cb05fe1e5c93b4b3b82e60f8a249c5470a8a124a3abcb3b0ead57762cf821aabab180c49f55cf8bda0b6c4ad55c792fe35244db413783f6008c00f858900224d2c9ca939f054204dc053812125c956c628487e6ab5f007c2c4934b02e653941505497884a109ca4b452f8a5e55ba735ce6b1cb556964599313114d568e4bc8d491361566e4c987612b1b35244b85585910a352444655778e4a1552ab8d571138a1ca44e455718e461c944e1556f884a109c6d64fb3a052033c7d9556386020d828d7d1af236612948ce555b8a624de2aacc4272a9746048c784ab2329550e16080aeaa6f073c0e381aa91cb239417482d510f9239643a82db11c954b68ef84ad21353d5625484a51ea916f62de8870a6f305d49bc552b8a4e143c4df5523aa4621e4167887caa470b8cac2551da51e1afc1aa86eaaa2707e408a81aaaa1f0c0402a52bf8d5e4afc38d86411002556aa85c16f022206aaa84c63309354f5e9eb8ba89acb07e49cf4b3b881235923abcd6516761d5aa80c52b168153c61f98768a437486c5d554eda9da0cfc72d54eda9da40ec194902ca9db0c9c1a090c4a9771c5c27a944ea9571b9c3708716a89f502c25053e7a7ce281aa24ca0b16eb0b6c5ba53d795f653845d743f982ca148c1fc809324a540ce1f993d69e1f13b43654b8788ba11647874215a0660852539ca0905da29ca5b5cb8705ba2daa9ffc5d10ba61c5a9f3c2db16e14db616d8b7aa6b714745d75347a9c2279a439c87305b6238a943d5c32a5549e650082db16d517fe2ba85fea4370bb45034a7397720ba453951178c96486a523d279222e291a93cc2eb05da280291ec40513f5486e28e8e2e952b53b454a810715a946461ad83c6a2330bac1748a668cbf15dc32f4adb95b60e6488c514f8c56128232ac64f0caa164288cc39115a9445e1748b8695b732141d08ada950b2a1453350678b4a0d74332425784ae429413190e684af09bc12b9116946b0bac16a8a349f470ba416a8a2c946b0ba451a4f35818602fc2284f218b36165c8cb4f018c420bfa776c0a119fd3b9e1cd8a029dcb0aec64d4ed58dd2505a767c6e92b793b1634394f0842b08548744ead86b20d4c9154e898092108c39d873909224fd2019c2c5006539ae196833f0686415272dce5b06560cf48af4e5ba0f60c9482e4e4b86364a1a70ad1b5096e466a6fdc6c92ac50ede33e83b6836714640d94ddd868e48aa6e1c5770b0e19926bec2752955359659d93fe9a770bcc8a74ce395fe4e4a657c54f268d31ee2618688989318c418c48078a5255ba3f4c5790be113a637584678b4217d20dbc43b0d6a05b498b84e9100e06dc3f48466972b07ec0d54b5d809209842d8805919c609023b0c12d0ec12c86590806a8fe74bcc25d87f310192c7e284843b09d11a66340838b071a0c141e344e9a5e64d6c274426584ca09a434c4b178d86552a38ec71d27ad2bde2ba944887af0fdc1eb4af1a3223e8a574d41f2a3922ae7028d48915322ac454802495a32b44ac08ae895a30e8c1d58ad08fe3122c9df479585ba32ba3aed4bb03c10a4e2c5857d0bf108fe63d8b5d1755085610a903322c60cac84342198b3e16648c142178b2e419a04cc3a715e102562c5857d0be1017e2c4857b0be1015633e83888067359411f40318062061404c4005881e072c0e98ead000a504472587f10552104c5e88e8907da0f2c1f88bcd1cd62c141a6805f07a1001675681cb03a6001415e82c11c961fc46be80331cd62bdc5ca8eed1b86069c1a08185162a104c1a58e88806735f403592790f2a486c0358d3b280a3b9a002cead081e37ec00287f10bae0afc1518d7d00660c6c19f832527cd00ce6fd803300d6095c15282170f0a1d7410c8095030233fc0a48d3b008e015204acdfb0066103c3f894131daa019404a80cf1a75086620787f128263b5403282a51b86061416d8094800b37ec1528ead081e001472594130bae0afc76a82a31afa019410c8293289d0866019806b04ae0a9420781cb1b86446419e8185042e2c5c1f98219163e0bb42f68b1c8527006c62482931cd531262078411069a0c42149cd7d00d6095c0198325042e1df43d18de91d9d08663c2875d07e20252002c06b1bf6095c152840f08220a34161808107a208f473583cb064a312461b836d1d120d6c776859d0c4208643be87930f3e001414947f18fe201aa6a9c1ef03e6277a3bdc77b1c2a08dc7728ddd095a354c79a4e3b8412018c39c4d539e0a3c82025c20700951dee7728e5b0c26354c2cf8ec51bc61dec3e58e3b2465396e6a98f010b3e00ec762854b0aa2121c065826d2479377625b84ab1cb63772412d36d10493c060248f009d8b0acc76243fb8e420e8c1fd926a9c5f1c7c71754f582f203e241cc59904ea48cc99d8d6c87af0e5417986710d6220e43d587b307ad) (ReplayFast.packedGroup 6 0x150c2a987250e7a26fc2838851136e0fe4405881b0bfa14fc4d6960f134211d405c453f8a0e21444db83f90a7e202a39ec1370e4a150c0db815511be0b64ae393790c0614144d686d58aaa202c40d860712b5180e0db815511be4de409b955b138e1c942a1850505b2571c4ad85551016206c23a86031395190e38e88c28a7f200498b89a087f3155c0f884d111750b6621284270d5a1ad46b989be80af1cf402b4155830216342bd81b70cba04dc0118011084e21c4321853f07f21ac41fe8155132a0b6485392bf023a13344c9415587f20ff435881b70302190c29f88710b1a15ec32e81370e361094213864123ba47848e686d508b212b40aa885487f306dc0c086430a7e21c409b95c7134226fc35a88c7138e1c944588819101617f44009317135a583c1fc48c7937e06040118011084e135c08e88bb02064a2c461c4cb136d22fe26b88ba90e314a429589a08c87190c3ffc1b708fe017a3b4d0092002115c8024643836e4f64356963707f114be24185f087f30fc40b281b7026e0b641fc89c7112214a438d864126e10fe60b2872503d6190c9b3889885b304dc4cc89a103d61da20dbc137036e55bc28282d90a5e21c43ff83f890e302040f483f1075230ea297c2d9036e55bc282949702c6109c333852f026e007c0088871010202cc39381e907e23ad4929876f11fa1efc4ab8419116a0e8ca32896890e30fe40db87ffa856525a16cc3f9036e525c21386670a5e0b6424188bf026e235c065801f0022109c46d942b01660b743ff889b09b60eac6a493b911951ffe268946511aa23243238a5085b30b6424188da85b30b6446343f987f2109c0db866710e21ffc17688da8fff0b8c2f688c287f30fe444482e305da24642f6899c8fe3150c213922d2b350fe609b8727036e55bc282949702c614bc2c6857b0b12160c0f483f107f203ec960889105c60bb449285ed13850fe61f8801f036e00442138667015a55bc282949702c614bc09b858d0b121fc43ff889107f2492c43c838f075221d4a18888b8bda2ce41b447ff884e023495647f1826e16342bd86630fe225a432188808fe30e8c97b9541112106de44588dd0d6a06dc09b847f0a8a008c00c801f002226744a784d709961ffc45487f1132526462398990911723740db899f13561204239801f002206040568517084e222c046855d136a122c81149ab91ba267c28b81b70876060401180110aba135c08e898c933f237428788dd02da1ad40db89ab133d26d623984cb134526ae29a813709ae11cc23f84cb090226ac2458c6505da22324d5c425084e139c8eb880508761fec4d193bf1159267e46e81b709ae008c008811d0aba263421d847311a526362128427237e475c256909092af1c9c1d58bac929f1c8c21395d5103a248633786712b1a264a46ec95708fe06da44bc4ab200d06de0db889711ba17b449048dd859e252a44bc1b7112e141c978880b1002253c98b847511b9253e2838137084e21444c98d4912e20e6c92585ed07de246246ec13710a225cc1cd85ed24960fbc48e4897836e266428784751332269c3f3894e8e3b122ca7741b7aae204dc21388dd017226644ce95d5132a222442885430a0e1ad49778897132502e609b8427036e270c4dd8953112a21442a1816d017207d44d995c11a92205c4bd87610c03134445b41b7836e1c744cf962902da1ad42a29571026e10942848555102e204c300881d0bfa180c238887d016e21440fa9619128e1d8426888a28c0319bc338961905be56120dbd571131a18040db899f92960b7c447498d938626ecad8895291bb11dc38e88dd131a18043038952931b55c40db895793760b744a54943884e19bc338961691bb1524ab88137084e26644ce95d5132a214428386b51326416444bcd491016500c4b841b7912e14240db4897826e568cac4471daae204dc4d389a9134a150c42885070d6a25cc2aa8671102620743018942826f10944da89c5133e146c44b88dd12ae272482c880b101a20044158137131a273438e89aa826f255c02f8427084a4c4c4de89b5138a267c4ab89c90a36416440587e511ba225c99085512c1e030c1168136939b26d44e2899f12ae272428d90591016200446e8897084a0fcc4d5c9cd190e26f498b84771355255e46e89b5138a267c28d8425084e255c4de93130cce26344e6871f2a4e2034415903292af26d44e2899f112e11f44d5851b25e2202c3f2962291bb225c24188dd255626f40b389572c7226d44e281eb112e267c28d89c92ae21564427880b020e1f94524822d2c1e4c86b1189aaa55710942139313131a255c4da89c511ba07ac4cf851b25564c824abc99f2c7216242bd858d0b062374049892f0bda272416e8956ac73225cb1bc48300bd40a68099023095640a29ecc425084e140c6c484faa43b48746b6507da11a12ac83e49b588fe11cc4d5899f0aba132c4da93d9137a55bc02f53d9884a109c9ec56358b2a1e22528c1f707462942786c4051e19583e212960e91631c94458563385ba228aae3c4270cde571ab18c403074638f2b17c425084e1ac4357895f2626259aaf7c4270cde19c4af752b1825e4ac2b16c30106bd4d661dc822126b158aea15940cab47109c33786712b4558a64a782df1121589e2a38545135d5896456812f1345569621284272b4925ce21389731a92)))) (q (q (ReplayFast.packedGroup 6 0x13862128427237e475c25591dc89bf036c05c857b084a109c37491bf23ae2634214842b0f1a0d748b390ef23520acc14a44cd803e004426643f9834a5512132c4250aba477206dc0db032711fc05b40db81b60556282866d2ade0fe206dc0b9026e109421380db2626261c3928555101a1dbc0aa8667292e233c0b181eb04ca11649ae8193109e229c25684b709a2261420993ae84cb109c05c8667026e1c942aa880d0fc602dc2f6826488c317b405b4265884e109498988cf122a024c2304155826e02e4213842501b603f698989870e4a1554406882b27b2263c35686410da1036e05b847501b602dc05c80fd04ca260c4d281550a72137c29b445f8ce2117a26fd34b003e16242f682a0899b120c0574155826e1c9426689ad0c821abc0aa44cd8172260c05b858d0af61afc39884cd0cc61baa266c5ed123a3c3446981732a25117e1cd869484cb10ec05b82650906223a132c43b05b6252a06dc0b7017211d406d88ad0876569206dc137016e11d407e80db04ca10eca50897284cb109c91d897681fb26e421d89a681b704dc1ce8671016e184c05c84270e4a15549d294cd291a545440780fd0f5a20f4b0f94b90d2a09943d08595095e12dc39f85ad237102de05c8137084a109c06d898b262626ec2a2850f09ca55c44e185b918ca35244bd86710aaa202c40b845f09be138421d881b135217f4b07847109a2225405b88b703ea1d8222fc13701b61394ab889c3084e109405c898b262616e463289bb0a1e1554407883d0b7620343f187ad1a9225ec266858d004646fc22f853701021afc9ca82f1062a330c1cd88b722fa057ca2c45b981b6109c2dc89b31a9225ec27289c32ae2133421280b913164c4c4dd850f026e155440787ad107a16ec8e28537272a0bc466186008b77109c6a4897b0ce2134445b812d073a546c34a45b981b613944e19571099a109c21280b913164c4c4dd850f026e19bc2dc85551c6e4ebc40788b7071e1fec3fa84bf0972049c07d92928b7319bc2138425262626ec3208647139625ac35f956512f61c743fb880b25e1139606d84e508e626a2272c0db084e109405c898b262626ec21d85bb099a036c21384250172262c98989bb0a1e475c29a805e899b036c21384250172262c98989bb0a1e04dc46d81670b72270c26689a90876132c63289b309ca20143fd84d7277e22da266c0db0b72270c21384250172262c989847b003e0044056855d1376143c26685bb899631922dcc0db084e109405c898b262626ec46d81670a1e04dc00f80110aa61c94959853910161f944a99345135211dc0568895099a023480984ad109d10c600f8589086224521fcc8710a4e0fe446f4573a3163fea266c425084e475c8e284592045036e09b80db0cde19c416e961881b7109421380db2626190a06dc2e505ba241c09b8723099a017c05c96110cda1554407883d05ba202c2a186cd0836109421380db0d261a542dd86150b72104c40d8617235a46a426f86230b9221a42b946178b1a10942139431235646c426f894a81b704dc266805f2c2219b416e863b0c8e036c29c866b02e64d2c60591fd24b624cca06935929b603ec45187132a2a24da06dc1370e46133402f82e52c2219b42aa82dd0a861b3430b841301b619acad791fc8c2f109c21ad19b040b12ac8d640db826e18f4322863b05ba0bac176880b0e4602e420d84270c2e556430a85b9103608140a4815d131a49c406d85c91d6600047ad8749057a1cec35b9143087610d2102c1370c7a191432380230836004421384db023a35244c683c3078a1724110928d040a38fa36ac7050dd519b628d850f137119ae05c893a8c8702e416e893a899b0b74176848110f911068e5901508b64702218c2a1269506de819924310a9055629095792a4d02e609b80b902aa149c0db87ff0a7e568c38d853f2a5e53744bc41b782aa02e429381370c8216342bd81b70cba008c0088427086211049bc8c07023a135c36a44418aba10c42138d4902aa02e429381370c821c6c0db80230a824f6426d813b0a7e54bc4d88853107a4eac1c79605270910c62138d4906d6055405c8527026e190438d86b10b1a15ec0db865d099a19bc335866d1286219c0b684310a6e110439e92fe888315ec2c4843b2c1a25ca218c41b084a47748e691d50876110421487750861133605c81370c8216342bd81b70cba13341f991fa899b109c6a480b9026e05540db853700be589c293871b0d6211e426689a50c86206c303894a8c871c6c426952e899b149c320871b099a268c40f8607128d133629386b11005055609b80b90e361ac4213864302aa556c4ca86410a2213346a489931007200c39ec801109a1b42266c0b90c86055409b955b132a25c433882d913261334288871b2c060e74aa3883b105654ba0aac15511a11b560aa8137017214fc46b4643826e02e429f89988c070e74ab6453f8d6207dca7842d98e3a1fe440140b9836e26840db8427017235244db815511be04dc1fc82d9137e214441a848b138e20143fd93bf117d0b660db815511be0fe421380b91a9226dc2a382d9026e571caad8603138e26b439286d487f314149bc952a817305540db88df0172271caad89a12a5606dc0aa88df0172271caad89bf026e25fc23989ad1342571c98b88050ff6190a05cc1b702aa237c16c81372b8e) (ReplayFast.packedGroup 6 0x2ec969880f10161fec3d687450e3a0dc447c928326260f3447640b7816e00c41da8465016e00c426a83b10326109c6a480b9116e26cc4b589c3025e041439693cc84af410412b826304b904de1da92d6816f109c6a484cd1366064c45b812f016e23fc05c803109aa270c39682e925da225446d84df0062075c09b44df8172576c96c8810899b02dc232c48311c904de96b8082816f119405b8483054a548a05bc0b71386119405c94cf28e225ac1f78137131511960c984271a9202e40188465116e26cc49581ef025e02dc4e1872d279604145bb896a88cb11940c984271a920a2c11084832bfe137c4a384cd1265137e2138d4905b6223444084cd825e07bc05c803109aa5874396947688cb00c433e84310af61624008828b2b3a4862230c6750e3902e605c84610326120cb1988b688c300c426c80b92bfd0b5e43682d71145064e26c8030817300c426a80b903260e8449982dd090625aa218c7350d5502e621880b9073225e205cc43107f211840f880b9073225bc4bf83f30d621474930446183e202e4213839912de25d4789911312ee199c46544318326120c018838f0cfa099402f43f9899e00c2132c72f14f9064ea91819300620e641d383a111d22ddc4ae41938062548c05c838f074e0e840c9873504ca2ddca07888084cb21d417688fe832700c426a84cf03262ddc4724193806219f42c68023084e0c5c473896912be259402a911329d651cc35588c912ce199c9c640b9873202e41c783a7240a23a206dc253051102e61d080b901b622040c9847d12660b744b5419392c6109c212931312ce07bc49980b712d21cb42ad938312c1036e1c783a701b604de01883012a1e073caef801f0b120a841f140db879216e205cc3a1074e0e641e4838f0a2a16e405c82db2c3102e601883010cfa56d42138425262602dcb0a96132b26203c3fa82db1296256c28582e3120e0884b16836101f618ec24584b8816f135401840838cfa0e2a018c13700620eac06d80b711a202e40c9939505e200c4041813702660fe4018814904ca1634011842724760c521fcc0b903261afc05b956512e104ce0f887250ce204b43b640b9816e02e44c040db816e02e44c08023006205240088181023a020c0f881370e4a099405b8425084e4c4c29c81030a3e425484184db09563524042897081070994218403184ca02dc05c81370046006400f841b00221094213898110ca266423088a92626141c268899301b619bc1fc888903ea155c40787fb0fea119425f88d10a7202b40988133238a408c01a808b01061d0439c875b0f9246b421680310b3612e21fcc019002202dc011801f1152134406d899304ca2664230850707f2119440792f088cb02dc05c898102e6064c09b866f04ca266423085070e4a16342bd84270ff61fd441e871d12e2536c33189610c8e46c434a833309710fe600c8011016e008c00f88a9019604dc26889930cde036c132899908c2141c3928427084a02e44c0931311a214e445891d3238a3eb44078049109620f42cd85970d250996265826501b702dc06d4265832602dc05c801f00222604240826511a24e3c6d8934a84cb157405b84610a2606040118019003e004421384d7115204740819094832702dc4d08461032604dc320871b07f215242c6857b0cba02dc21385110d5e4d4c13284cd109a1194490881a899b15748ea4193832610c605b8998832710c426f8137099a1474abb880b0e4a154c1fc854909ca0e3c27081932c5e24cc303881a832704dc39284cd0a3a55dc407883d032616342bd865d0aa6137c21884e5071e138434983a90756204c1fc80b9003e162421284270b7216ec98983010b9214ec0b983e306c2088415045c98a92109421391cd23aa47848ee916b0b2e16a4232820b1ad6172440e45bb9276229c1679465122916e696b88ed060220c2272c427086235241b584df026e133428e9577101e20f40c985532a8e3a8caf784e12c320b541d688f489c3109c6a480b9026e19a433795ef130a0c0498584da886304dc266851d2aee203c41e8431016e25c226fc137099a1474abb88170f8a58c2266c193017204dc2128427131e4c4c4df85072aee203c41e961b099a0e8c4b644cd832604dc21384250172263c98989bf0a0e55dc407883d2c360e3c3fd95c70aa616342bd865d073625fc6a489b70916478425f853b09b6049cb024193832604da230c0b7017210942138981262626521fcc3f9016e11d423b893f133a0b7c44443f987f202e409b8425084e26b44c189a726261474abb89a5101e202c3fd883d100210c44b9866f091612fc0dd92a2886319c41cd954687f302dc4c840db81b648020c9c641016e26820aac4ab23a503f6338860281b702dc05c8425084e4c4c4c040b7832605540c980db017204dc2c6857b084a109c05b865d09c203f429b40b781b602dc09b858d004615ec212842707f2198c2708431237a470c257864720fe50242f6900f23320adc4854431816e17b405b80db0af616341fc866309c2139409b842512161334323848320423eac067887887f3064c06d80b9084a109c26f84e107f2118448a9313086214e21fcc425084e0a9427291bd238612bc83f83f9201e0adc8cc44e5854a109421384e523b212dc84783f920360adc8d344e5854a109425584ad21260fe481082b72355)) (q (ReplayFast.packedGroup 6 0x4484162910080af059c47080570367059c16a887306ca029c45e405780ae06cc1fc82f502ce1c840f482d506ca23ac47d808110ad0fe604a816705aa121443941b38366059a02bc16700ae06ce16a890280af084c10883e302e6059c02b82d5081222f202bc2f507f2084c10883e302e6015c47b88bd0e4207a40d943f985aa059a17ac8e102cd02ae05582f487d708341078284879b084c107812706de243c1d6838486e3221c1f8886e869f0d3c46083f112250d3e1f7840511990b6649483ef131107ce3fc883482db19d416c416783e6059c482816d05eb0834108829305af3f2415590aa85270a9c15a8fe082db059c2be858b02da17d20f9c167120a0fbc203893905ae25620b6c167042600742c581f3118a24f414991ef1172121423e8939129a2504228872d03ee321c4a4816d0d6a2c7a0f9c16703022cc20b3c20d042207cc46281e902ce25643908409058606cc0408949127a015c416893882cf17b40b341b3841a08441618081036507ce0b381f308fe25320f9c1f302ce24f429085ed12b107ce1f5893902ce0dcc43d81f308fe253439692f3101a20ac2f6903312b1059e0b38371118906368da90db065a456a0b3c16705ae24e41e689510e56084c10681e902ca0bd41f8836706c203ec1c784190f861dc40c642f582ce0b5c49c8931080207a44a8872b085e10643e18771100e24f20b3c3cd12b20d3c46281e90812109c49883f90f861ef43b887b302ce252402b893926c610f407d832f05e9059e0f483f90f7e20ac3e187710f821eb42178409041e059c28c86af083649f4af8819112aa228419783b709a624d49bb8944884f25641a788c5081207a41e68213041a109c5af87c30ee20d9c07d843d1272015c4a485192bf510f620481e902ca06360c6808106c9109e1e68213041a1aca1a7c3cd04260834213838f069e10be10783a107460e444508955076e24d2213c95912a210bc498820d042210f421393dc887b0fac49c86b107e61cac3df882b0c961b4a217c3eb12721ac41f983cd12a21cac109820d06ce045445081ef24d61efc41586d70a4e24f2213c1f310f6109605382c2879b0f3404a441b8a3257e21fcc4030426083c93593a1071e0e4445092b712690fae109821116750f364a883cd06e223141098211257624e40b2895107d61cac10682c3010224f420d83f91141106e0f48103031a1dbc3df841907420eac498865712a90fe6106820f05020e3c1dc893109ae4bdc4a6437186e225421f5c21304224aec49c83f106e223121e6c2eb11c50dc61b88373814e0d921b8c2ed10f50d3e1b0893085ef0cbc85e42f58426083472d90de80af05fc02b42d78426084495d423b8db61bb436c421580222a4a0e0c671025a1dac3d6883d029e330c34a80fb2779054e1f383e30bbe326a09bc69d0d461c5a084c0490b62098460640ff8c32186c9c940bb896612b48c740b98cf216da05bc403168d012e2d8804a80bf144c295851f1a19015e10982110d920faa02ad5f306c9014e51a89fe8063140c27e86bd0a81008e88c921a80230044029802305ba24ca011c053004600c416e89068063014c018861316ee496a011c2e500a5007e9728316802300c426a801080333d547ac40118032014cb14803100221364011831b024222d4082805507f226c4435858d083610942138477134e266400f89b926260c5c4c3843d087e017c82d90971eae422484082f705ea16a4024805680bf015421f843d10d602e4018841b091e123402f86a71ea2418c8308049085e015a02fc48d091e109c212801f13724c4c4c3858d0636008c18b886b017200c42bd841b00222bc49bd907d009210bc02b9057042a0bcc11a83b512f1015e01795be80ab02e40188425084e423c83f906509561a9c849401f884a109c1a740198636014c018858d004600642bd801f0b12160c0088425084e02ec1fc84d9024202dc23b8055115a22a4457851b20b2202c40687e50ede015c1a780190022008c00f88a91166569402f889b03d6201a02fc0530c26109c333805e80af218c065841b01fe042445184692686012421f805680ab014c39480b902a6014c0f894cb10161f9440b8729063600c42c68023084a109c0e08127037604b409796250fe225d4980867d087626bc9898317071a04dc02a4193825e054e08293cc81770c6c05c80310046004421384d902424dec3538f891f1a12b47a840b7a3e2014e02980b70032160c12982850b1a02dc011803100a602ec00c858304a6120ca91828907760c5426a961d0172007ca389457032610240a98b3b0b79064e2f695cf1131054e1f9840312bd02ee01884d909aa270c45b81f1016e25ec1fc89b3026a19d4018805301721cb44ce94710ab64f3428d880d020a4a843f1896b2a622ddc4954053816e02e40188053017611944bd83f9032613544d988b7138604d40f881530ece1eac9e0823b12a502ee01884d90175014e01884d9016e02e401883f909aa02ec0298483116e25ec4d989c3196a19d40f8899d0a364b4c40787ad04c20dca029c0b706e200c426a83f90046006400f801105ae22a4029888886e32294029888485af02e416b8053111a224443e81f10a3608ec969825da76e4f0205dc03109aa0fe405b80b9084a109c44e88ff11d223d447e8483025a151c33a81f110ea11d447788f10a36) (q (ReplayFast.packedGroup 6 0x5fc36493c9093e0f9a242c17f266511f603e85e105410816102860716c612142fe42058c0208145db872d03ee17ec5da847d176218545048ba50a124bcc4058801262e2e6c30bc173172911f63038b630c2a282423e85fc8c2b181c30a45fb82ea181c5b18601040a2e542fd46078c02081488e8607141118065b9860105ba2ee2300c535176e07dc3968ba50a662ed42828607141211f45d892f310161f949a28b72876f07e495281a6840b03ec3178aa503de188c5d28205076e14d4299819b03422edc5da872d25e6203c405876b1002104c322814f1706049c0968b8f0822536c5cd931717624b14504861714e50ede102860116c618bc55283b711e617bc32a86eb0e0a1afc1198b9b07da2e0c08c866b071e0eac1cc8bbb171e4b841c5858901424822335c3b70caa410c37595090c46552c3358205076e18045b186550dd61afc5cd83ed170617b45dc872b0c5e2a9407d83b1171e04b433693cd176d19b626a866b8c022d8c2f6862f09b6120453946558c5e1cbc39984da840b0edc3118655176e1ccc29a9043236a1bac8cd950904091956311862f154a0edc925838f07560e645dd8b8f0c7b1cbc33e86aa8c4718f4311462f89b204545c18bbb074618bc2828535176e191692583ff16c617b45dc82dd16e518be5dd815d0c5d18f628d8ba48c5f04545c183a30c8e0edc8ca862f0cce2ed42878ba48c5f04545c183a30c8e0edc948849f0c5e4e54985915317360bcc5c743b7876e188e5db848108fe29ca1dbd34d0cce2ed4311865717060edc55283a1279e205c3e28644876f188c32b8b830e5e07e431e8391171e104409d83b725aa08e49a086bf02e619549718aff03c1195611c8aff252918f69a68667176a188c283865717061ba492a863c8c474d343338bb50caa04545c185070c462e6c34b93948cab2eec0fb872d269a199c5da863b01f62a941d58085171e46445d285090aae203c40b876b107a1f140a78695024e19a41c4835517061916374863c85ef0bdc86f4643818e009231ece3d07fe0fb45b18b9b02e62dcca7282db1411188e978880b0f660fb492583a307222eec5c792d5093e0bc433392491769185e2f6861585c62d8a303c2db16e5180e051940c8c030b3c5b945fd85ca2ee22fdc2e31411177e04e80a307f1171605480a107a901c60388db0817b181c05e45c380de56da2b2c70d0dfe1aaa230c5c50aca170a0f9c1f308c100460088c4e8b97004432a45c980224cd22dec01119e105f6008817c8b77004492b45b980224d422c8c011206d163e0088a0c8b1b00449a4458980224c522c2c0112621160e00889f68afb00444be457b802231f22adc011194d14ee00895e0821f00440874519802248e228ac0111e61139600893c689c300449da44df80224ca2266c011261d123600892de88cb004495c443f80221f7221ec01124cd109e0088858836300440d84233802208ca20dc01124151066008921487f3004490943d5802217ea012c01100490f4e0088590879b0374310877686e73b141e2437180d611540f0426780d6385c1338df085b3074cafa41b78e4206da0f5c1eb05b10dbe0358ce286cb11643e8434f8076211202bc58f00ad0d2601d95dc861f0ec4a8742f5902a2c8210bc59f042d05e60fb8d5280bb05e402e42d98e3e4d9a164c03b10bd0a060f2834883870e8493641c184ea55520d9c62b1bd5059e10485ca81571c949d740578d020c3a010c2751e9d00760b795d6801f059c167802102ce003c23e84cd00ae17b4010400f8042015c2f68057001e162c00e8451190e02ac0b3820f0422245c48d891f087644d4162910c804300840078373036502ae05582dd02cd02ae05581c10426084402b92bb09060b620e0c0ab06e6003a08dc53329c902ae08d80ab00ae00841f785ed10ed02ae109821100ae4aec08d888680ab520c1ce81c1101d00860b382db1125003e007805509020082007c11b0426084402b92bb003a003c0e1887706e202aa0e1c021090a06ce2be858b0be900860b381b30386084c1088057257600840d9816707e210fa0d9c281036500860d9816700420a041b74021859206cc010846507a60bd2164c1b300ae17b416481b3069e1cb41b2808124a50d3e0e18166859306cc02b85ed02ce070c0b3852305ba266a140c5ed00ad06ce01081b305520a9c21341b382ce008416482130422015c95d820d041e244c46089230a8623841a7872d05ea0f540d9828107660ee41de890f12121be449641b38b1e15f42c58585113e06cc49783f9121e0e64a3841b3ab56245a08dc2db02cd0086010816711c2015c2f683650102008424683cd02360fc40d943cd95de008621e805702ce008449185ed06df0b744e04021891a015c01083650bda02040b3811b07e2070e16e88d882371cb40b382dd11b2266c0b2852324a5008621e848d0a86084c10880572576059c106820f11820d3c0fb872d02ca43ec89090ab059600840e187c308320e3c140402184260084107800f024e0f341b78909121e0cac1c2841b0766046a266c2db10ed123621e82130422015c95d891308cb084c10880572576059c2f6843f85ba262221ec2cf02cd10be1f683911a75015e1f58056884f059c106820f042242ac16290a28837059c107821120920b1481f43f98426083c1da879685eb059c109820f0422) (ReplayFast.packedGroup 6 0xcc6628237039a07547828edf088609a411b814b0dae00ac02d874f0ec6001c131877b0a96153406f810b03023baa0eac033046e331469f81cd88863c140e684ad1a99073601c81cd03b605843e5854b0a9e1b5c13484db0d1649ec413875100b6052c2568e9c806700cc1318ef50ef500ce1958255046e09fc22a81d51bc600e43e58cc503be1b5c25b849d255e1c7494b8f15089e161c7728f1b006639820efc4b71ab907561958de30f9609fc22a823704aa331438481d50a9a154437c8d3f0dae077c1a582211cde0f9c06e8e791db200cc9988e4e8067108410380690065077e6478d3f03be001c0e6854d0aa203546c080cf1cf2290c5208ed9087628fa195ccc5254e098c781877a863f092401242bb809238ea12dc5810cc50906424825a80cb026c68f400784820c7c15d800710660a42003c00700ca0cf476084ad1d610aee00380651c1e1cf42568dfe8483001c1208e1f1d9a0cf43598e831bce03ac18d82630ef6502404d8da48483090415d425b805a011c12d805a8577001c6fc83431b820c7c18d82630ef6026c6bd81a526e5090600382630ef60cfc1a08dab013635a40d2861e80cb12247828f230655001e35986ed000e3c148238e82800f1acc0038e771cde331435984ad1b6d001e38481d5000e0fa43768cc5255e0c7c18d862d0b4a1d02003c007198a07340ea82bb034e08dc0328d93095a3602032c1df039a0aec06a823700ca35342568d3e80cb08dc0c282b7019e0af44f44007998a3b046e0842301be1d1415d8d7b249e3aec0328cc51b821bb47668d39005618b418d8de315fe1f2c36b8269040e001c3c7824106d60c5400d94568e8b1bb476685a50c5a0c7c18d870903aa0fa43a0d24d0626003411a83b527590aee01f831b057648642bb8ee48ddb08dc1a08eb10a9a153c66286ed1db608dc1a08e908ddb1acc73483411b6d0c7e18f86ed1d563a1c19f83410e811bb618f86b31cca076c3878aff04720e2c3c886ed063e1acc732862d06361c3c0ed8aff04720e2c18a800d0626169490c870903aa5722359c6b3064e0c9439e4741846e37d239ec2630ef6152c2a682370522026c6a18d688d670c7c18d86b3065e3a1c766826328ba1dea391c10513c11c7606780470b2e30fca2a84591c811ace17886b28c3f0c7c18d861f023d1ace38e86b3046e37e238ecdc1063e20cc743471384c630043bd46ff87222a8218fc31f046e0cec19986ff15fe3b3237fc31f046e0cec37f83331d991bfe18f823706420ccc18d8239071e39a42d2870f03b60e2c3168315001a0a2411a431f8dfe2bfc18f838f0dd90c7e1c7870f03b608e41c5831f0dff1bfc70f83351bf11bfe19c83311d990c7e1c78791063e37bc18e8df88df31be401c802f1a491be66e3802b1a7d1bb637686f91b7a0cc46e046f9866e0cf474346ed9bea36ac1998df88d671acc76683251d051ace196833f1cd10cae2a6854f06563b6c3598dd68db700dc9ed449d8a9e153406b80df093a3caa36cc51d14f5187e36d8daa84c7187c13185050e121c040e681d50dd61b640d5450b975e142c5d346db82ba37d2131c2630a9615343688ce50a2233ba36cc0fb17151b4628e850719d1149609793cc8a1b14345a3850b167d1436286852519d11ace79583431c1d0cae1958de71b560cb46db432b9c5a3a0c1958e1e8c3f098c2a686b30b17147c2838b3e89d3161c2bc85f489470b7464642639d26098c28287090e02152c2a8858b08b6115c66e8487019634fc76980490946393c2eb82bf09d217da251cde304f610842a7854d041201a43688dff046e0b042d1802b0bea01642c387490e72035c06f84a31dbd162e131854b0aa23b6422e8d8d090e032c6a3858b181639522c5cde3187e1b442218e091e3612d411b42638c3e15442a68263089a3b6430f85510a9a098c226845d0b16363236bc0491b0d162e6f185970aa2153422687cb0c261414241858b1c1209bc01d85bf10521e1c3e384b309622e2c72046d1854e35f46c3461f8906116c66e85050b16378c3e584570c2634fc6ff826d0b3216fc41487870f9e48ca2c5c1cd03aa33141608f2684c7175c2ea857f0b0e162c2c2848d0a96098c72a86d10c3e03ec6628b8b1c123aec78d82a70d9e30b2368c54d0a4214246398c2705a2120c53d46b78012220a30fc505039a07540d5857f0b16161c24685850baa098c2eb8e550c3e1ad624180b08c3f14142a581cd03aa15346c6809b055603ec0c381a927522c32131c45b19ba115c2108de30bae15fc2c3858b0b0a153c2a68e4f041201a424182630eca009c01e803f09460a4469f8dff1dbe3b4c024945b0f8d137630f86211dbe411c737426388ae175c72782090afe161c2c58585091a184c2a5854f0a9a120c3b280af0946004c76f84dd04c63bc457f82c518de148463942638842378c3e5857f0b8e165430f8779104616fc254825504de098c11b824f21491ace2a5854d26fa2d042878b508d2f19e433b85848ceb128431586b90dd5130633a93770cda1304312878b1bd1099e3d282668d2710241f98a908cdb19d4a77466b87e6492a32cc6590ca20f4a32ad3f504fa4872322ce27063118be92293128c4740441c646158686414a300d233005a1df43c2877f0f461d4439f8d7106d61802303cec5078518062e093fb00b517f60bf8dfa8bf7)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x13823fcd16f22e2115c8ba47f7854a0a4c01f8c0b0b46120c2fa85f70d7650a42bf84e92aa6323c13f80d306fe08e40358253087a00549d18199254a0c640ba819d06c61b8c09b86750fee0b9465e47f7a2de02ec82f4719806214e21bfc37f09060adc1548293054a168c2fa85d7293a09fc2098fde86ff1dd4241829304fe0ad406980d1007e120423b800f054a168c2fa8c0b27e615fc1bf809d0e32067415487f1882644b4894845722551c6611c806b03aa106421e437f854a302c149803f0b4617d42e994290afe323caa785f7056a0aa411c806b001e4e8c0598a3104a601bc227871d024e0dfc1c194bf0c62153412087190dc62c441b180fb279a1f8c348913f228e115c8a547e3a282452422b914c8fbb1c1437d86aa8fa3068c0ce81d48f9f0cac92385368f97101c91e47c99ebe0f1a3e3c30700491f1615382e727351f062d095988f7b16843c585f8868745e41a1905e8f4b03ac3ae478b8bd21cc400386dd0f15187699d8460891f09bc1368f98886f1b8c21f42d78956456215ac2e521810a4e16b8c0b0526123c1548f610f4a0ad41528775215e012423b93f3216242dc12a848309d217dc06584370b2e515422b90b50dd240ac859815d007a2e4a247c2a505ae1dd412a82b508ee4fcc24184e91816032c14990dd1ece42ac86b8209084201a486a90d3009200bca4c8059097a1d2439c80d7091e1f122e6c5971bd90b5e14982d7054a0ad424185f7293a173414242d785ae0aa415b8fc68b9b1e9415293970bae1ef4009829f0aea375445c4437a1a60aa485642a7808e16ac13d802f0b2e0a9a15ac43705520a4c2e68c0b216e3d8485790ad00920a949ba861305c2095415a45cd854a0b841498437056e4dd430982551fa63cfc7e68fcb00920ad60178597056910de14987c1181642ac10490dd054a0b849ba82550c2611d43b293f321ae10842e680691ece435486985a9009200bc2cb85ad10461cec3bc84370c3a3a2425e87c5a51243623e1c2c528d11f0615282931f920aac855847d1ece033c7d782b3859e28b2153c7890b7e0b4491742938526302c3e080cb0eea095415382b322723dec2cc802d2266012402c875310520b942d647c198160a949ba86130eea095415382b322723dec2cc802d2266012415ac5ad104e1d44171805885271dd415987a5054a0a4c9cb85d7002601e414f8285056a120c6d385f70aea375494742b585660ad48058f450eea166412a87a5054a4dd430990030b5a20a43c38cb106360acc15a8293054a4e5c03c80750036002c6bc850d2a0e04140908fba8f33011c2d587988f7b0a946d347af8676437a3d5c69120191e9614587758eea1dea3d0c26b04a51e3e22780ae8f1b09ac246478b84d60f4a3c1c00f0e0e5314232932529ed1dee15282e08eef16e40ea4775890652723b8d55117d91db650b839b14451d9e03f802489f716f427d476381de051a3b0c70b0a011d7617e831489f313e416c474f8b7a14020bdc17b02ef05dc0124745845208842fc4741970a56845be473d83924c6238ec41102760752362ce271c090bde73582f72061112622486c5293611c238bc10507421cb420087ae84771904295823a8e27013c02681d481ef03dc31b8d5e8e1f09f4701470980360482380c4230332075237cc6f90e02426425890808e03129425390868df3300c84e46ed8d7e1baa36bc07903a914ee1d6853a8cff07542dc867e81ff48445be839b1491001e00380fe826f001c09b46b3800e50b233fc00728d9193600392868c63001c9ff461f800e52ea2a8c007289d153e0038d648a9b001ca55454b800e1d72286c0071b1d13760038c48893b001c59b4455800e19fa227c0072b85110e003940a887f001c9c9443d800e42fa21dc00728a1108e00393ea8837001c9aa432b800e382a17ec0070c610a46003939e81e3001c078426b800e4a52131c007087d0906003843c846f001c20d41e1800e47b20efc0070e2d075600381e0839b0e3c9b5410b9f523e7422e8f488137099433c858e80cb001c0cc946c80674ea42864007839a0754019806504d6073469f809b0066001c17e84590216113c6a341d58482347a0e6c09b00ca00cc138802d071e001c0e693870f0a1d440ea8d770292514c78441d580ca00cc138809b071e1c0438784ab096e07540a48ef283ab001c9c387850ea200b4a298efb1e4637320e6c54d0a96098c3bd85370d9a026c032803304e200b40038ef109ba167410e8783104219343488de28137098c99b877a806700cc0ef873c80cb00cc0328dff046e00cc0328d69039a07543538e51013507560198065039a4f540ef8daa80cb08dc0e682630ef601940ea93d51e05019611b82630ef6019407d8f0280cb019411bc237048334fc3898d25096e12b46ae8f051a9908de01981cd1bc61f2c003854b0a9e08dc38986f90522090413a84db0d1638a2120cdff0a96153c26d86a71ca108de6f186d7039a00cc003814902ba1be414881df04ea389465841df9bfe12b47078f051ca1076e0168e28839b076c74680fb1bc607346e941db806637d469a854b0a9e36f40ea84db02923a340ed8eab000e378c57f82411961076e79184ab1d390756345802d000e378c3e582751c51016e1d489e28067331402d80331ba5042e6ae8d4d095634fa02dcde3006608dc66281cd1d1a) (ReplayFast.packedGroup 6 0x224149834b06ae0eb4113800f0bee2ce4274857f01f20b460e795eb0b7103e60fd809d054a55fc04d800f172a0b4407c82b703aa0dc4154820b800a34dc1058ec681f30774272854d18f603e2168c1d907aa0b3e344854c856f07541b880051cba082c69642b5854a0a4c1a582290d750aae1538783040f1c7415b82ab2272082c89840898112081c12a82a50526026c2d18c8f2432002c0139457054e1c743c182b3056a0b44a7c82b7a016082c80042b5808e01643a487a3059e27aca02809320150a9e15482b71fae3fa47a08fe304171f1416982a68113026c14480cb054a0a4c10382550b46323c74f92192856002c0068027090611dc6d084e90bea171c2eb85d3056a0fa418b820b0e3a1e0c02380590e921e8c1b582e5077a198c02580890cee402a172c293054a168c90c8027008e01643a988290bae323c1e1868b0d4e0b94230877b0556402a1b5c36b1ae22d748d242078136081c144407b80f63682165d2bb243e1d12103c2a50526026c114837f06961aec1ac83570c260954165856b01621e0c38e82a50162011c103802b05c601643a487530f4620a43c6877b8ef644e23c6c2ab058a4ba48054783a1f60aac7ed456b8c260a9415482b701623fa47eb8f41054e3f8a165c48306fd081e83c904920f60b14b1a40d9840e011c01580590e921d4c41480d9228e448c21095e281b31e8c0158047040e16ac9748d710b7e0b2c2b580d90e711dee2d582a70b7e16548a04769a1fa40f425b90fe8d77175ca2b933100f24a3c2fc437f81360a24a49837f05260d2c1ac835704aa032ca158b39056a171c2eb85d504161aea38ecf7b05563d1235dc09b009602248058fdb1e8a19de7f08c3f20010dfea4982a50526089c97a834b06b20d5c11482550136032c605923f041617d405985c700c2012e1bf8621009603767ca8f9b096e3d4a025c0dd009641e461f906e8c43442c81f84b722210376023802b01ba52221bfc41f0842468206ec7a30056011c103804b0e720b1406e940522b9012e8249121226644ec89c802b01ba18842ca804a84170a941f182e514f1026e1bf82a505c21da4149827f0d760dfc11c806b001e0a942d193750cee082c2f1873101361e0cabf878b0e3a1dec0d783630dc20bf43c6477b946e045440246778526168c3b4827f0d760dfc15287f91d3e486415582b70016515c38e87f71021082e14985a3047201ac10586770ef61d142c385d10f691dee35d82a5052609fc1bf93750ef61c743d582ab227644e43fb88068f571aec1bf8f451f761eac0a588028cef082c152829306fe4dd430982550b5e1dec33b82ab22763dec89c8595019e00a4a5e91328cef1aec149827f054a1da41bf93750ef61c7408885af041640343d58a370c36133c355867720024a2444b420b854a1da4149827f06fe4dd435d82a9056e082c2d7877b0e3a3edc7a0814b10230edca83420b856e0aa4152829304fe0dfc9ba86bb04161dec38e8fb71e823fa47f5814b100f1a44401d50709b228da105c2b705520a943b4829304fe0dfc9ba85a304aa1aec007811506a2541c3bd871d1fba3fac105862105520adc7f48feb0b2a0a949ba86131fca0eac20f85a90b5a28dc41187350d561de42e3858c8ef7168c3c1476986fe1da43bd47cb8b464f423b4c76906fe0acc3e587f986fe1aec15282931d3e168c90c800b28ae09fc38e8413047201ac7a28fbb0296541c26c957f146e1eac33184370cc11da61bf82b30ed21f2e0478093059e27aa3b4c2a506fe4dd415986bb0f9611fc149827f001e1fe404d87450a8217543b447f98d7608e414982a506fe4dd413f82290f061c74035800f146e1eac00387bd0bc619723c1d4570bae0a7c00980790bf21e0c40147cb854a4dd4149827f047201ac00782a9056e1f2c2f1809b2afe28dc3c588030e3a1fe47f448038bc6515c14f801300f20caca6d85b504a51fe63488fea8f970b8c3e547ab8f56402a38ec80305520adc7ef46bb86fe0a94170829304fe168c152837f191e02c49ba847508fe00fc057806f0026528c35d871d054a4dd430d8619056608e4035800f04a615fc2da85cf0f7a1aac2a68a372a261fe4402c3ab2a0d1aee149827f0b460a941bf8c8f26ea11d423f803f015e004c60594a30d761c76122871c8fff3dfc7c084571ef91fc6825904f08ae413238ec00f0c32186c1c080af00de004c058823900d61c7400387bd091a1ed62e981370cb91c76007871d06c50e0611c806b05fa0e0431883d28e3b08e4035819f022a19343ff83831ac51aee15482a526ea1864159829304fe08e403582530b6a173c2a687f085670b8c159437f8eea0a4c13f871d0902120c1bf82a50b4617d42eb85d510061aec3da8e9f263652fc3fb82ab1e8a052c7dd47b5848650ac13f800f044e201406a80bf021e1ed2402c00f039207fc03f87b58a7619f434384da8d770dfc38e829304fe0a9424185a30bea175ca1585f70d760fa42bf84e9056a08e4035843d04a607ec0ff8009002a52fc18c8293054a168c90c8803023a0d8c3fb86e90cae0aac80485290f69200e7f982ab224d1c7638e87748fef3dec0a590488e3b120c149827f01a6034401f8481047201ac00782a50b46323c2fb95530bea1fdc12187ff0e3a01bc2dc80b28e3b15fc11c806b03aa1c741c1824109b51ffe3438145089e)) (q (ReplayFast.packedGroup 6 0x5960b2938892070cfc19490c2891f123c7b3827b21b9137e00784df05552136426820f070923fe1a893910af208d23dac4a90f6a472247ecddd09b521167cb827b23651c86422872091f7161423285b691f34a442814589aac21622177d12922f60bbc88148f791ee2b4c1c88ad891ef0e641d08c8291eb14a4479c52716b123c644481d490b303cc0ea4693874e1a4c42c48ef80d6098469848ed86120f92475c25f00d523a6a388ba891cf11542c248e59f1e09ec8c948e3801e1392470c0c1021d237e8bb827b1f0d237605f82a291a71644aed48d191a6234246dd223058523665c693d690b30e9c42c8ae28fe31fc455648d79102232246ac8d524be100464548d5a4be2cd2469c40907e22e8a468caf91605231e4638ae4919f2b4c6528c8b03de0fcc39048cd8d621c82465c45b021523265e28aa72b062bf2463ccef2b062d02390c7212659231667f828e91871c84913926a90ab08f442a48bd917a3e5a460d413162e4aa227dc44309f503d607a84cc917f01e415147ab980e1eac96686f8916f146c45b48bda366436c41c91a2917703c42a8485987e2216245bc51d0a3e2d1a45ac5210a464f8a459c005170e08f238fc71f2af24bca246c5e90e6212341198cae91473884144823900d61cc42f485e30f160362177c2c505dd215e398823900d6083c42b478d8f1a077a428c4110e622142450c8a317dd07ae1fe81ea87f7100c1fd489f9572227c450489991322faa458d33b069122be0ff88ad8e26093a454c09d0146009240fc175103d229e27685368b77050c2dd4089801e02241b448a5874e0e5c55948a19142492a451c409160d053e5fa814e91432afc2908ab6913f2afc1f98ab4913b044408c8024903f074c16c8173103d226e2018401162522665f794e1160d225e1d483a71579182e54d839916c11826304860b0cb2159244ac239049a09ae035826a9127205405c46d38e421b4c99593a081130464044476183a61d8215ccfd1056242d2156c2b9055a3f9a448c1cf00fe1062203c3ff080e2cb2441c5b90a950fbe1f784051665054e18081528a17142c5d448738a4221ca34fc69f11050f7e1ef80f30631223e1f7840516450abe89b9009055e436a446c14703a922260be948e910f006c6d0488586ce4b9418c48838c621962440caa707322e4243ec1e1023921ee2c58ce50a262d022c5c51b0b15145e43b8517175121e62948afc90ef147c28d8afa8a2f2efc28b8afc90eb10fc32e48738a5a2bf2431c39f10c51a0e34185b690e3103c0ea40ffa42203fa437c03d084521b62838b5290cf1664016886690d710641fc83c48f330114127423184d21e62117c231045e15d474b48698aea160432e486784ea52f2416c40f07b620b2432ca9f07462aaa07fc0ff10c70ea4524485f828a1a1c180838c821f07fc08792bc90b31a4c54c4857848a214242ac43f05fa0d9a429c3dd09b921462f185e904661ffa347c68f0001213e2729400909b15ac1c4484b8ad64c2a424c12d284e4ec23a0c741171121165ce86b11789041ea8b8a8d020e2b0208bc67720d1043e08b810e907718c42fa4835900a170e01e85c290674b84355867d04a516ee04e85ba906313a418a482d83aa03bc3ae48218d92527a40fc6310d9519962d080070cc9207622780b2828f004c0a3481b88864a2240cc15f02ba06a214fc1cb03ba035214ec29d053e002c2bb9218902f006c06448158e26092a409c1fb03512046135843c900f010490b8718900b034c06881d49007534424d47ff8ad6077a197d0d121760cbc81747f98cfa0ec413247f793a20e6450147f187322e5a3f1cb03155a2f2c5e295ab175d094613582508f8b1f1487284b521d11f1625984b721ed1ed625986f88f571be425b8c068f47174c36183d28f1b32bc34183d28f0707c488b46d98a0e1b623bdc6910ca91dd62de95948ed312b425b90248e3b110c35dc0f125111ae67de8fc509563efa310c6210cef19dc25984b5230919de8c084b72329188691090610bbb12c4834456b8d0a1a041e944618bba077a1bfc69f0d4a077a1b8c5d707a5051e00d814686d714341e182e58d421aa40ef42e384f6173215bc22d2acd0ad603a80c8855707e40d342a98d22467a153cd370527391c61f8ec6841700bc2cb94bc840f17e435c83d281f31cd432c80d98b1a1aaa04dc15702b60752025c04b0ee9022608884e48097026c025828880c3125c26d404b81360a4c152804b00c2168c90c800b28ae0aaa030c293191e012e149835706b20ad4025809b054e081c310404b854a0a4c113808901f2012c0b880ae8097026c152957f01f2524c1dc829306b20d5c1d682270452022406c8621015e1d94009804b0356186c105844f06d6051a025c08905260d5c1ac834b056a0a9411380f9015e0184a519493045209540d1861b054a55fc04d800f05ca026c15285f90b8e0b8c02540d981360a94abf82b5052603e4a4983b906ae0eb4113822901120aa40578765002601b406c81ab056e07640a3861b06d7131c159c6310a9a17e206cc09b054a0eecabf82b501f20954149835706b20d2ca4982b3044e02bc15494a3146e08a41c78089001e078c0d187690fc61fc406c873105cb1bac38282d38b6e08ca06cc2a90ffe018430982a50bf2174c981847519fa0b8c06c40f98906026c15283bb056a) (q (ReplayFast.packedGroup 6 0x3fca4cac99506760c8c82a4995a0f60c848af49819302283a4c2c995130926cea0e86c91c0926c6615839b17ed26be7ca80cf200126b601c802f1ea50e461c883a3197526ae1cd8bce9353135c2a0425f84ee097c7ba4995822a22c24c8c56b260d261608a83b692e728449dd8a0e916302a405083f925251b5e03a86d68f87208423e931280c311fc030416d94d6295c5268a6102da298a3cbc49f15e119666408c891922324c0b68c9880b7016c4b9401980323d5a30ec04b29fd1736261861e8ae3033c7d04105809653f2030c00f00c21cd414489a70bd617b42f280d90ae204141cf87970c5a3502082c061134e1794241800f0e6a17ac06c8571294a17b414485cd24c6261493c8665020a36e22e6c061134e179400787350bd603642b894a50bda1a2c309866500d600147528df10c3a0d3a2b8c00f0c1202e432c446388da0752177c06b1d8e50646fb423188c6274a10cca1107e62812084d4d70a6d0186084828900c220ba084c613294a08644d382a50ae204241188f8905de3fd2118c59704623dcc7c587c31ef108c62cb8231019e3f643c48fde846300bc2cb820b04624412084cf9122123ff48c4912f019e04222b8c219134e0a9415e857123063e247fa89952192033c0e045718432269c152847524460af42f685eb0c325294144800f0ae215cc26d85370a821a0c2de8d73092a16122b8c4830c26281c3c085cd019e3d9210cd4a50512184c9538c0b08ea4fcc4d382a50ae2440c864912904320b144c845719352165c45885ab0b7e208c41487930f0e0d3c86590a90ae2431a458c597220a428445885ac93534424867918d225e45dc1a792690ae1269e14495908cd7282c508866b140907ae50589e7142207ac50249939326441c162912c8f130b143c44299853216b24d2d471141525fe505934714210bbe067897f05dd268e24189048cef279c2048a108bbb19dc83085dd20d926864e98a232aea287a2e6c5cd1ff9267e5d48baf15f607ac5cc499d83ae22424cdca230756274a4ccc255254e09624cacf89008e440a2e6cf431fea00bc7ec85ab1ffa17347fa4993a302464c7c791070b2e1e224c8d1831f121e24881498f8986294a4c6c567049d262e16d839b16d90a6614c88288b1302a40508588815b113c05649898f2e0e7a4c2c98513a10e9e221849a80b70e9c02d498786c238041b4498585b62a724c1c11104c5260616d8b7892ff3e241309102873f0e5c1cf93f0819303240f0492b80821ea23f8c92b0fe125f613588ac92f711fc2fb45df801e177a4bccee7141d25de27c81d492eb15ac1c5497393a20eac50749718e2622a24b7c0ef06311bfe0f0953c873f0e8437f4397873e0e9c1cb8ace92db03cc1f443438686431a163c4dd058e0c62436c05f0a3a21b24b5cc8b07e632920bbd5c502ee0f8a0c4c1891f8525a666383f1168d0bee17d836692cf4b6c375495388a6254ca0b49658c82230a4b1ca8107e629624b0ca89264502de05b8b250812326217bd4ed05ed02de20080b692bf207c0d3495d92ba404c0c48fbc92bb062c0c2908292b71b8c36e87fe92b356f439b863092ab073ca5a49538af219124a8c5d509e5253e0be8502929b4e7418c494b9156136a4a4d2dd05d60b5456448598906065a077c0ef10b1251624185f68f6b20ec2fb47ab890622942fb46f98f561be425a87b4884f1b74135842692772dfc4a28b84926324c45b548bba44615ce8c585731276115c7fb45f38b4218c436e85f28ebf1d7c137944688c3118422644f989f222ea4a0d2fd15b921c607980ef10e20c4a498c2eb1281245639786aa8bb3521c4988914887f561c21f44618bb211824a3c6a70cbf197cade4945971207ac57a4943893e1c624a0c2d5188524feabf854c90cb370cade486390c621941d595808483003c120493d882219f4318493ba3163fd249cc5ef01b124de16e8b6e926b21dc46b49338d920b92498d487267212cc8f2492f8e5e0362496c72f0dd51ffe20887fe8ecf16e43b3492b874e0e5c56f4921924243b22f0c5e10546535c6cd49298bce15ac4524917922e0bac57949198f1a136a452c22d0a990bee1ed82fb0631182e33e84e087532294305409981322464554409987520262492c5a911dd05ce0b988be9247366ca6b941292430b745b683991539247e1f98b9c923b2a8c1f98aac92370b745bd46a596e20b745d546a38d3a1a8c31895bc8d3f1a9434f43d996022f0c5e583d9174124661d58bc6922f2bcc16a8b1c922b473c25a91ca92272d0c67594e119e520ee2d086e31075242676284da91ff15d4a3e47e98b0e1fa2477c26f1c51223e1ba82fd11f51a16342888f21ca116c7e5488f88ae11647e846859f9e438422e90ee873b1a04342858483b709d40ed4133873a04ca38dc71b12112026447880891370ffc44d488f87fe223a15bc483056d117e393845e8afb1a1c2be48ed808223fa475c8eb11dd183636188ec8893183422447cb857a1f2a1a7c04b069d0f7e31a83de80bb1b0402e490f8bd2178c00783d284d708e4135490b83ca55aa412c02f104924261ce941a80cf08240334109809604221fbc3f724b91e2613487888ab7084c2ad44e1aac21382483c04b11111b6e2d586da91f717ac00788fa879b0f2c1e649059f464f9a44bc33d067e41b2444c89716d100462f088890021) (ReplayFast.packedGroup 6 0x2cac599d059101e1fec5994b358bce4c3479a942b0a7200c4244947116632cc416e8ca31972341c94f8cd2966331046268c6b253e316242dcc6305ba33aa311d37325021b545848b2d11aa2cac37c848912062cc428d9059101e1fec42d862316022cce16e84a3187a19b461a485b84fe216c11a858124b12cc659582dd094630e2596c20d165209fc2db874f0b16279a594c23f122e2bbc29189e6964b168c10685ff282e15043a74b23a37635f47d04b2198f2344a57fc28507661e82528c56b0c4502ae0558aff0156168435393ad0c7619842f386dd0dc60b0c0078b0d04fe181c26892c7146628bc52891ea963f0ecc21e4b11a5223bdc2c0874e81570b0c54480aa8aab12cc2589220815702ac2aa82c29533057499e45559206168c00792c700a6088c13f8b130df215546c48a988aab14145198053001e0e3c2f38b1123d6005c39386470dc21b9c2aa87ff101e51d45144b1382ba3d8a580c3b3076a181a055c2c316022c4c0554b1d8eae27a437c4b17896241ba055c5a30be2505cb0085d3243e2bf40ee8afb00a60b943ab827f01552c4e16192c700a628cc13f8b110c0e47ac268864714a228ba588c053071e1aa435084d9076a29f44f0872314521414a8a40ab94664b1c1c7860723d613443238a2f20f62d5c0554b018b4605740208e390242181c07686a90d422c02586c235078200242b587ff2842188a583c5c9046618e2580c00f090e2c042f894172c0218c40ee8afc960329f437086390b92146405c46078c0e136a57fc35905852a2611080528f3b1e745444afd88e2121a56cc5a300820d5c08f812129ca03b454cca990a6d149651989e10a4a28ba1cdcad900d600141cd82a695f707440e481a695f30a141da843c95e7443c7cb919b226e30fc8d94ae38b46499256fc4e5261901de03b8da095b3103c3ab4a8d85ba31a2205cafb08162eba541c3ed08062b8a34dc24b0d360134238488595063fb4546845915560cb48ab401d803a2212552caa503bd190e0628642938327043c08a8c8dab1bf436a46238c460f02567d1ad20ee12b48cd4ac99eee39e2279c4f309b5221e24d9289110e534255fc5a10bce1b7432984870a321e322d9c26b0b9113ce2d08ec51a9218aca1185c90bce16cc4ad446389e6118a55ac5411b122ace0ae82aa955b45a422c8ff095575824806419b8342066c0ea4aa9a6f62584820859d1c45095e12b86008e13002c3844601a0821e5c9bd89610b56011c2ce8600954f240c6a44aa584d61842551c6e10c663c3a494c4110bde24a2550c07f07a92a662ff941704bd0dce1a6811506e52a4e3f484cf25212a4600785ef04661baa546d0d322aa0cb48cf46358c6a4e7253ec00f0bde29f2544c4190719294e5748a5294fb1bac169c70705a529ce49684cf0d7a5422448c903001e0f0c208856b071a3b140e381d71122136c24e84f52909298e84d8185204d167610b859d0b32473a52bc8471afa446a529d0df0f02467a43dc51b10f528b67a593f52031282628781f2937f28244df8a2c949b1a1468b8d19043e16642204a3fa4e2282413a89fe946f110c94842ff9f5a3e0c7cb8f8105fe3ea2506d1e3141928d68b0913d238a0bfc8df452b946a14ac2948bae946b2c0c2938afa945b438c8744a0da38e129c8e74a09a1ee43c48724a0791a222f24ffd1e5239612ac8ef4435886a46d24fbcf6b1f3e129c7d245078a0e147465049c39386324c2838c9492d725ac20183ed19a9162e2c5887a938f1bf44e3491f923e2f124f4ce271c0a27a24f5c9eb0a36147c59249eb965214a464a49e987ca0f8c31994ac93cf385483b49e39a120b7463749d1a396409c22c91da90f721ec287852916a11b4e28889d1193e2bb432586d289fb05d427e49d187e61444667490992120f124e6c7eb1c4e017c4e5cb590a222d424e4c00928f5271e382870d0f1927161a686c50df1270e28d850f193d240e7028e2715b90636481818c93830c9419f878122c526fe25884a521e526f67dd845920e5240e48190f7064a45aa4ddc7050e1a1c443c6487190e20c524d3c4370cc51b16362941c91e3175423688f093274e146b94973847201ac0d1819d0e2625ca4c5c94b24552606058811912ff067c3c749738346067432647b796fe0fc457a47978f6e4b2c84b84ab21090e7610c89a484bf16f428140718f2e0d8a030c06109b20184007825f134e0a244c2839d0906003c030825f134e2614144814912fe044c03885ed0bd6198411a825924f2392c7ff91851f2643447908ee080e3018412f897f0226120c00789a7130a0a2430981a5294a17b40388661120a264c93c852726da25ca4bfc9a704be018400788b191620eda46cd35b175122d614492a68d731ae43b4c769169e405a1cec39d01fd097e144825f0bda56421cec00f073a4c1a12fc06109ae269c1448061001e097c4c0825f134e0a24030898b0906003c30984750bca17ac4c888d90a8215cc9118993116a25fa12fd4a50826097a4dcca1f011a2c324d4ca6501162d024ccc8b72a0233ba4c5c48326ca262c4cc828900c2003c35a89818bca17ac4c889809317184c4d486b5057e2664144899300c2120c48288b509ae25fe5ba897e9303120c4bc898b130126a603086b50bda26a21cdcd37019e35e21c8c39114920e6c64149b790fe47a24dacf87019e)))) (q (q (ReplayFast.packedGroup 6 0xb1c05380f1058214942ff93270c461ee41b385411389149605582c7014e02940ae823900d60344069887c858f02ac279851701e202ac1608525047201ac2ff93270e6e188c3dc825306ce004c00a804d0ace254c1638afd0e0e4e72311c23900d60dec4ac8f6e8a4b02ac07882578c8a095a28bc0f101560b04292828510ba188c33382c1010208f411680a70196179c2f7831b001e0a9423b80d101a64fcc37f8367257657f435386e90dba1b8c4ad83c50f1a052444394d10a2e2b3c17f8a3518e200043a5928d0852543237fc0a5013e03bc26695eb2bb221ac96d82e48ccf03c431180ab0582149414280a7014a05741a2834d06b608b42f7800f12121a8405c8b0689e70b04279462381560b04279852581e202ac00782c1054a08e4035869b0a4a032c06880d30cce0d9c7b786228ccf029c11c806b02ba1bfa292c0ab01e214949a5800f0d36199c243469b8dba1b8c32985b28ccf191411c806b0bce17bc00782c106ce3dbca0e86670eb21a6c1dc83bb09b617144e384c88c8b08e403589828a4b03c4055856710fe095c11c806b001e149432286a70dc62afc26d464585820d9c7b7825329ee160418c864525021d640e88afc8a4b51941d7824a84af21fc0ae953c81e302ac078825705820a14053805289e70a140294257815603c405382c104ae17fc27985ff0fd22194a1c84a289e708e40358263033e057407480ed002a08e4035843d049e0ed491d4257815603c405382c10bde095c292934b001e180446a86a709e60f0a46ac0a70582128a300c3752881149605582c101e2029c2f78257047201ac07d8263034a067c07680e703c217bc11c806b071e121c23785250d4e269a292c6d5099228cc396852484af13640ae934b0472095c371866306de14f600b805284af014c96383b328820bda078c0ab058203c412b828510ba18041e386a70a824dcc29e460182ba1504432853d963a14ac4f34257815603c412b88650c021d5c713853d163a00f4ab48e4901d20f8a300c0f10fd217fca1c80ab058203c4432937305ee150446644ef9abe128e17b92c684af057c0ae886509a2150411c806b0fd217fc12b80d10d761be212bc56704a60ecc12740f5aad2582c07380e9100903c605582c1054a03d407884a3050a0f1c353885d26e613bc481825689df4aeca7687b6894703c407a84a323ee0dd435394411c4e1afc29c892c89474aec25143ed802e1ffa078c5e70bde02ac16082a501e20a140ae8159001e136430040f181560b04040815d047a057c0ac80f50bde003c15284d909a20fb41d984ef019611dc0688805036603c4311c6c501de1334022895c81e34aec59588d501960b04040823d001e0a9417b80f1008a25744f58489166503c605284cd02fa03c429c86f889df020411e856710fe53dc12985810b6a198c944843f8a9a1be21f6c081047a0f041ba805308ee24c4a7681b38dc610fc33140f5836602ac1f680a5013e003c16082a501ea0a1442e83c7077e1a9c3508419071a4dcc27740f5854a0b0406586230bce003c9b9899f08ee03d435386a90d422a943708a730df103d61e184db06f2090c6a480f51009267e1e383bf0d4e0dd4363c2f7126106ce0ae80ab001e0fb404f80a507f2179c2f782c1054a13640d982850c0321741e0856b071a4eb4277c9030c0106ce26884d907da0574055800f013e02941fc81ff054a0b0406586230bde0204068880502c61b1c1d98017036613bc02282470b9210dc4aec79726f607044b044ef814a003c0be82530a72160433186f88367240c0d9849d05ee13bc466c9eb13cd1b1e5778917047e146c98f462380d603846fb88471a6d0fb61c79471146502ae36382c3015650ac1f683572c5608841ac820d0c460a7c1c788cd0e562c9429e48cdac56032c5778917047e25242918f3d12ba17648fc8103005e09ec097949921151b1e31180ab07da0b0c1ab962b107e50ac1a583e304420d64106838f119a1b1a494d1a9201211648cd48cdac560a7c594872b9252229435083c48e4343aca4c90f48d8f51c436382eb19d62d546898cd30a5a2332363cbc5133e21cc390462387da02aca15838f28ca4c34161820d069616441f18623122e0fc4363929905aa316a363c2eb126d188ea388aee87db02aca1582c307da188c1068ad92c564f7c2d1829f10ca17c4a0b96010ba61b1c1728757165a136c26186f88c470fb416180ab2856057455993df09a221943f48b2509361be21f6c2c301560a7c23b83ed1a4e1b8c21f43ed815611dc161942b2502168c1c786232c56046ca728ab301f6499471c8a990a0a224458084cf13c61cac55382dd161a0fb4655951515c12c3656a951519092a9e997880f0ed62a9c1f68c5725622b0a553cac12a2a30d24f1d4710e57278c42d8b310916332c63587e719f1188e055942b2502188c39584a391aa128c595489189b6181c55383c28947128c16e8ac1186e444c58a472b8c464dcc05582c301960e3c4488505161a2bbc58d827f166a1cac54a4b35a09241bc83c8f53187e40fa395c2dd0e56041ca488ac6961b0e3ca38489181560b0ca15847726e6188c2d185e70daa2c245948b2d044609fc5648a731121188e05582c328564a042f385a3041a4be414f838f261a136426880c11e6a188c28286e10dce14e4018848912062c341d98b3511aa) (ReplayFast.packedGroup 6 0x1f400881b505820afc1838204836b007411c806b00fa004426a83c50ac2158c1bd83790c6217fc2f8824f0b46004c02682c303ba0a44151401d8022120403e8095002200740da82fb015207f411c806b28fe090c1bc85b908e6193217dc011036a07f413f82c30bae15740bf41b5803a09fc00884d523ee047c251401d84fe08e4035807d00220eb40da81fd060e0afc2eb817f0bfe1fa4129801d009a013c24a41b5875a09fc03e8011036a0eb413f807d00220b0c11c806b0ac617fc129843d002600544e482fa860f0b0c3228f6f036908162ff898c836b17fc3f48253002a0134027856703fa1914148871482ff06b493f88be815713541e3407d80fa0044240805280fb01f41608285047201ac00780110e6617bc26a80ab099608e403582c1001e1ccc1d6869b0aba158c239848115221bac12b824706ce1d8c1ef864c80fb00442f784d500fa0884a3f841102fe11cc0d9417f801e004403e822128fe09fc2f385ef0ad61ccc2ae8a7c80fb135400787330bde0a1411c806b00fa02aea3f824506f608cc00b81de80fb0a1411c806b0586132c00787330bce0eb434d855d0ac611cc2408a910dd6091c35f82b5051e22fc4464011854a02ac15e82bf0bae0044065829f285601f40bf8149261a01d4061828f040a56f42ff81b5115e13640ae84d1156a1cdc2fd83a71551081605582bf002250ac0bf82bd261a01d414780c100fa084494784d902ba010c56f855b060e0f020bfc07d01560afc008942b053e175c15e821102fe0814a7294010be214dc03a80c30b2250f41478933078d081605582bf002205fc9ef807d0196175c15e82a5071e11dcade85ff0be2488c2c981dd10ba23249eb872d10ee274434289171292295c97541dd849e09344e483751ede1b1a0bfc07d01560afc008942b053e0af4108838f02fe53940fd940d0a0a1b84373872b01f625f41e3885d099e081457781dd129105fe03e80ab057e004497c942b057a11dc911817f078e0efc9b984cf0d521a9c350899f071a250c53e417f8156004415f8477244601f4a15829f01960af410882a5071e0c6c39592c9047e2bbc48b894902fe04bc8fc407d80fa0ed41dd84ef01560af414282bf002250ac14f85d708ee17fcade85db099e1aa457c825303f6005448085410837206c37c407d89de02ac15e8285057e0044a15829f0bfe01f40af8b1e80fb02ac15f8011057a13bc2eb95bd08ee488c2ff8737050a50ac14f80cb09b612f420d83c323ee0dec6a48aa500fa229ca72407d854a150408f82f7119a01f405b441b850a4be4a15829f075a094c009841b13920a3c2a0836725fa381437c407d8d0a29343be873b00fa14a428d88f280fb2744591807d08b23d2c6be901889df17bc05582bd050a0afc008942b053e175c10884770bb613bc1dd83bd0e5e16340ef84cf0d4e153435e950929ca047c37c44ef8156004415e8285057e11dc2ed92230bde50ac14f85d7042214f40d984ef261a05740af83b300ea10f414785b5251e153407bc0f70df113be2f7828504aa50ac14f80cb054a0f0c8fb84db048a0dec94784bd0b921534147877529ca1c242c58fb505ee13ba29ec5ef050a4be4a15829f07721a6c26d850d29ca1b5426492c91c0a0d9c94788c48a1b229437389ba89df05fc0e4878108db2c8c8e541c98e423db20bfc58b0d0a29344e8877d16461cec43d89d100fa1164516407d82164fd48e8401181560af4008807d02fe014c26c86a7050a0eec1da94f7001200543f4812109dd05fe029801700fb004405582bd0392505403e84871b3611b4a0985e102fe1b2428682e50e6e491c1bb96210789149651f826f1419145e93880cf205107260e480528897127c51b836687cf2344a3888c883930f9c05582bd050a004422583b50391112e3308737047201ac15f82bd0fd22bf40e4807507660dec1ba828f09b6077c3648d492536128a1f3c0ab00220eb415e81c905090dae11c806b0b02530422a41c98bfe121c57e80c704a5004605582bf057a121c00881c9282a519c6cd844b08da1af4172836b078e14340bf828e86d7366ca0a8285282617840bf837506d50726008848703920f9c353853c87cf014c243801103922c24282838f002e13642678a33258e28bc39189e103bb04bc20641c98bde02ac15f82bd08e207440ee8075018e0a3c35f83e705ca4eb40e483c707820574021855a83931afc1f3828523ee03dc0ae8aff0dce1be2008c4870bde02ac15f82bd04220044353869b0ca60a1428c851715fa14942258d9a8023121c2f780ab057e0af40e4941528ce366c225846d0d7a0b9400885259b365054a0985e107b617f428683c48023084414294130bc20f6c1a688c10086091c00841c9890e072402945178422074403a828f251e0c1c1a680430c8512560cd89c8839317bc15f82bd04220ee414283bb075a136c0e4870d0a322c24a7b95e50992004c31b8495051e4e5429c41c9847201ac15f82bd08e207440e481d700ea10f414785b50d7e4a3c264854d0a023812163c7e90bfe1684a45960108e103c62ff869f0f7102ae07880ab0582145c16380a70a4a0a1442e86670a8214ac31186a70f71188e37c862313cd199e160885d050a029c052815d068a15041ad80cb06360344069811d03c226fc2958efd1a9e0084796462393d22342292c5170156)) (q (ReplayFast.packedGroup 6 0x1fa446a87dd099e4a446b948d580a654a4a0b48cb944e290c51e87e71481230650689fe917f1fc438f8bc08a171f74446892c866314ac468843485bf055429284ff0a1500ce01982df066a0cc487b407f95f601fa457c5992b9617023b3c9bd20dd032667f80c902391a8e0d7920302221d9a288c6a30f71141e2838ca50a22327a41cc11f163905560aa89be89ff146c28785271a1905563b189ff107246ec0aa91d488a713545498afd09fe114a44bca4b036e28f2446c5e70dce24e243bc87709911e2e2f1878a80cb074c032488ba73207f2441c34d1531046e0ba811a8c170ec4305487b809a092a260c5d315450dc61088370826b04d4260486d8bce222a3e3c5bd11f11ef610787bc8f17083c3c5438184260e02380c03d0e0101960e2806485c700bc171467f90da272a15cc67f0af24a42157c1fd28de47ca0c5c36700861f1a0c4cf3d04f6062c0c4900a855b0ab415c82ae90ef073c0eb8aa08dff15ac37f402180423e5a2b8c571202521ae7b68f7109623da240bc9d3142e212451147afa32a3ffc7c980cf03e11d063a08a488f0716e40d644ef80162cf218ac4db09de48aa189c31512da0c4a0c3d05f22ea061c7f944ef89de136a395c0e709910c4607583108c6b47fc8c24311a8de18d418843ef87de2ffa390cb0b17fe304c4ab8ab68dff26741c446fd809631b2154c2a92339149629289be8d03175c45c93308a6b1d94058934b063110fe3cb896104ea4dea079c315062603cc940442385ee07f41d9831487c74e44a37813b0a9d0ede17b83a580960d021a1c04b165d0ab615682ae86832f845f38be317d228245ef4325910a0c94342433797f62af4a8a8c2a80474dd4008802282471604340957c8047008c54481228047004401192c70bc24eec8f54263847201ac131432784720a0a16fd0db067246d2112d2c703fb07f419b82250f5e40c2112c335066640ea0fec343112e43441a0902e80470044011416f8dfa26ea011c02302460b0411281fd09ae14d40d681af02de48d2112d2c70246008c0298223058217bc2f3800f044a0edc0868157090e190c144823900d6066c04d8b09240e2bf2112c22501f628cc8f583a513c21c9c9a793cd1452049c09080eb109908961d286fe82470a2c02940ab953a0eac5bc402380a6004439587210046047c16f86fe80af0cd419890f721d211747ea4033a19a45d2011c01100460af4145402389a2008c00883270e56015c9528017051608945198011001e048c0558b250a8200cc4f341238822179c940884b0ad62b7421f405788220044007815b136e240416182250446108c90b812303a2006c07580572616212c1f187050bce17543ab88f90a82162c21a47758f460fa2390c72b258d0c9e39587210e5600443ba8715057a4b1c8f58a290c8e0e548bc906d15e20c9c3629152866f0cdc198833920f51dd639580230022003c48089b702ae056c38a82230246485c07580e9258e121c144823904a653dc03585ff0b6a153447892c90b161dd48a89195065245d23bac51714751d8e4fb92708e97091c02845838ad6160a0dac75713d22bc2011c02300a502de05b8a528047135c395802303691cae00895de8e472654ae9471580220a2a02dd019204e3f4441c8f4a8047008c26b84cb00221c54391805b00e11c8e2f785e7001e15acada84d719fe272498484e104560a3a02dc36906c60884160849f00fa016a38ac01109ae047c38a82df93ae0b7c1d2d1eb074a278216fca490e460b7c1d58ac08e470eac56a402389ae132c00887230e560884160822b105e01c408e80ed19fe03a4a5484530aba15cc011472b80221ccc1b4836101d64b6c2ae86ea8e47135c390c01115ae047c38ad2c70dff47ac391954c8db303bc18846c793e2297c1f889fa82e330e416e8c9680ff05c403f44fb8b021d8427d460da73a563a0bbc60d02ee09241e946b9847201ac3d0469b869a2c4a33fcef702ea2c420f9c1f114be29d452a81f314f5199e96385e113c21e0c51941f18db207c22ceca51078112d625a8b16842f167410b90e90b2a439a326c4c5098625da31bc40f0f460b921a3c3c316020d1c26d433f881e0c420bec17d04bd0c9619f83252bed18be05c82408c0f31d41f882dd18a917f65a185fb85ba2c622f0c9f91471176e11082848b2700f408e83b923d1156e31783128a7b14f408588cb08ae3d1a29ec26d0d0913ce1e1894b0c0d062e0c3818b20f113be6a489411295128e5c28a011712190428e8fb287ef28045028a1107ee282a24ac8451e7a09ec53143df8bb209bc3e241f19502144453b405583e201521edd42b08790f5e2e4862b0c4e4b9a1c6cf81019e3f9a1bad115223e12dc82243078232220a17dca81149e0f5c52c41dd9202108c40b8122803b0f6c40a40118022135c00e40f19eb2033c7e0407da6f6033c35c401d803a01f404a81dd01020b040788864852310441df40f186b608f407841dd803a01f43f495bd0bae0b0c1ac938c803b0044240801d09e600442408053003a0a14111822100fa025400881dd28fe10440fe855d2412480c0d780510cfd0776008848103b90816555919e83bb01f400e82850f9608841cd85a30be2174cb0082e5036b047c96380ab0e4656b48f540ab96b64b1a00ec01d047201ac03e809501e2219200ec0110902007400880ab003a) (q (ReplayFast.packedGroup 6 0x174733936b00ae26dc086826280af0a94161922303b6150405b81550ae6015c725820483b7134411c806b146e055c0ad810d03b6055493f92cf0359076e11c806b1b1214dc4c98814822f05b423a86190c3603dc26b805d09a2045c1d9815d02be076c0f98081058221fc11e875d03b907ce0f982bd04fe0e6c10c82fd11f61c1418942198a822c7410c83e50e0a1b0c47d42198a8223344f38b45116e12d49bf82fa83e7150412a82a5050a0b0c05b922311660774300875d0536284c41641dd8a820bdc46686f90eae535c1d341db82b2057c0ae81b501020b0411e828512e606ac0e88175093a1be20dac15d156a06ba08bc0f709a205b423a86190c36135c2f285eb0c260174007828b057a045c4588541030f076c2a08b1d0e46233208bc00f0512045c11c806b05160b0415e830d04aa056c0ab81dd047201ac51b814906222cec0c381ad240e05d428581b50ae62ba43d741b5947607cc3b180cf2765061e1888b3b01f608e403585051b12066c21e881100ee169c3568187036a0864323864b197e10bc66b42199f2646148cb8a5b1e421a3a0dac391147607d4969880f0fea07cc38f81b5074633d20f9c33506460b5c4d741b58976081418e8aac830f07cc0da8a5b283e061a0f9c391147607d40c3941f0e3d061e16d8c46822f212c122838081ef03dc02e83c702da03dc08b805d057a09fc0c341b5912e29120c3c47f1121045e0b680f700ba003c30d861908fe136c14283c3047201ac122837911cd03de0b6805d030e17942f58117057a4a9c11a935700c2105c431800f0c36186423f84db02de1e3410c81b501ed045e0b6805d030e218c2f285eb001e186c30c847f08ea4dac03084db047205bc03581df044a0b7c0f981fd07ba045a16fc0090016114418a824a844b14dc3e786c107ee37741578740830f0a2c11182bd0582061a03fc1af12aa509403f418782da17942f5805d00c208e4035800f0c36186423f84db02de1e340f9821927be20e40c38e271316162c56b9174830f377456b86b3030e26d439189ec843306bc4aa87cf098213220f9c12127d21caa0b6c05d004505562518a4881ef26d446f89a481bb033c804405d80ba089405cc5ed0021017605c815500ba03dc2f285eb001e1cd426c84d50b1a133c112868b0c3211d40b683b103e60af495381af0df217644f4821904f6037415cc2e90d8d086649a862283e70d9c0edc49f0df105b62f285eb001e0efc20887ff111e05b411a81a1801a106a0b6c2f702da07cc2ec83df04de09ec7a6416d835e0b0c911816c8173089405c831b01ee17ac007873509aa362429b815500ba133c34582a50c3211d40ed808105824fcc11e844b04be169c0d041db8e6a003c2f585e50b1a1f3c2a08d89071e069c0e581df09821e5c03e937b04f60e720d0c797087e22bc4b040b981ee17942f5800f0e6a136402e8225077e13542a0853702aa163430c84750f9e1ffc26085bd01720de44b9879700fa4dec13d83f682ab076c0aa822500ba2b8c07b85e50bd6003c39a84d909aa1634267868b054a186423a81a104ae3bb49f988fb261213ec15c82de83430ec4571838f0d160a9400782c3244606841018cff079e112c0ef821907c2224c31b42198a4a0f9a0d0c00f057206820edc15500ba03dc39a84d909aa133c112868b27ca1c2408f8ae30bca0a9430c8475146e11440d0c4fd05bd0556112805d15c603ec07b85e50bd6003c39a84d909aa163426785050a8214dc6c481a5034218643e7815506360ec40ed870b0b7a02e443d87130a95076e1c7868b05ca0bd434682ef123a0864a73840d16e9055657184d90e1213542f585e50b1a1cd430c845281ef0044112405d80ba0894008800f0e6a135434b83bb076a1a2c0aa82c1010208f400885eb04aa003c30c81df050a076c0f980f705ed07ce160800f07ba0a940f985a70df218cc2c243dd87ba32942938c9487bb146c28e8c9883e7176445787c52071076e0ef85370f9e13042de86b30b4e0bdc3cb896103b64dea0aac155057a0894008827f07760174007873509aa1a5c30c88fb03e606bc1cd84430df107ce29b8d890a821b040d381cb05c9055602e82250022003c39a84d50d2e133c1dd83bd076a0e3c34584750586488c142823900d618640ef8155035e05b417b83dd0d6505b615289eb117a1be43ab863325fa126a0aac1df0d5a14143e784c10d660bdc467807d112d017611280110bca003c39a84d50d2e11d426783bb077a0ed412a868b054a047c384845100ba00f40d282c10d364fa427e815480bb004423a85e50e12114408f86190a0e088c15e827f11064fa409088fb1676017431c86ad0a6e142c0f9816d0a2e1b443698cee83e713fc21a851712d62a0ca8181f28a1714dc32c89c30a2e232a283c709023e095415283cf146e114c27e87a502ab26fc0aa850709fe2702229c7cf051d0896007850b001e23541128b7700a508964798453044a003c46a84d909aa23c415e92a70ccd23ce26a845309b2089400788d505160af41608667835e20e4333445388a6003c46a805288a7136408f87090aca1f74112800f11aa0a2c160920308a50896007822511ab17ac2f287158b1a10c2112c4d511aa08942a085370fba15942678d73093e0d8c57e8afb05821c54478c1fd148d0896a0b85a306d2089246ac5410a6e) (ReplayFast.packedGroup 6 0x2f45ba866a80eb237c174807e80b71ab411c863b107e02dc1af936b093e01d402d83010fe224d438f88d680b71504468805a80eb20fc03a83e711920c0405e40b78a821ab42d0863b001e0af41a992a7045602dc0a2806f0d9603c406e84f5116e1bfc5e04145907e003ca6b817700ba1fc445f871f16ea1fda078c54100de037445b89cd04f246ba06ec693108902de2a0807511ca02da064c061047201ac2d080070cb9015e00e86a700ad017e0d3839a80af007402b85a10cba198430d861906de08e42ed4057803a015c1ad8d1a80af015c68d801c80af11fc02b801d0b42186c30c805e817b4b4c38f880f177a52045cb407f92c64b4c38f880f14aa520453a405f86b21a9c32e887510aa10440e9808115660f1202bc01d00ae103c00780070b0a1a9c434405d80be19fa02dc52b159d015e30c861b003a0d6418d85a10a82015c42e88d10a5641dc86d91b31d86443c36d868b10e9015e30c861b003a168411c806b0d4e21d202ad25111b5007602e801d0bda008a00ec057003a05b42f28745254e0af42f5805d001e015423f805b1c4e27a429b807f017a032491b858b0a2d032626d882f078a05bc264920d2412162a05eca031416284450789790ce207dc70d407f82da007423f82bd00b6389c4f482e90a6e07c43b1827b13fd016e02a816d0bca015c00e8745254e017402d854100de01fc45b87eb0616237c1ab84b50aaa467a03fc2b9108901be2a0852b00dd016e02b816d00aa007411585e50e8a4a9c15e85eb00ba003c03f84db105e0f140b780610472186c30c805b00d606bc90481110992187c0aa405b80b614da03fc1b51309016e00784db078a05bc03082390c361864035878d09e213b443b405580ae007411582bd02da17942f5800f0ad6015418081770f39015602b816d003a17943a292a7057a17ac02e805500b501be0f588d101b9016e23f800f0a82016c037838f075e01d431188450d8e3ecc07884b70ae101be2a0806f116e27342ec852b04f21882037c623108a1b1c37785d9241a1a447d9405b86ae0d44915884b09b5015602b816d001e007402e95970bd617942b5822b0e8a4a9c15e8055069623b4182830300c21614124847f004a01fc26d405588fe565c2f585e50ad610443a292a709b655ec0a28357035e14dc264861b0c3213b43c6401d82da11fc02b801d06ce05b402e800f00aa01bc268849f00b600740b6805706d2003c02e805500de06d4040823d06ce134424f831b0c260a9430d861905fa16142d3843f042e4dec4b08797005a50da037c36706d217942f584db078a05bc7b7830511f5015602b801d06ce0da40b6800f0bb6537c02a854100de0c242c28247017a0afc4e240bd801e0b0c14d818a80eb22dc47a88c680df015402b801d29be0d9ca0e805b8a821be202ac05d00ae519426d85db003a537c1b3816d0bca17ac0078055283a54ec362829b048e0afc0c540558bd61794007816f00aa17ac2f2800f02de1714264405592aa132200ec16d08fe015c02a801d010221fc984806f00da54f404d815d07a20d8200ec16d00aa150410b805700ba0b0c03a80bd081e016c0ae815b06c20184180801c80b70b0c207831b09b62724064834d078a535c49181450b16186c02d40c980c253cc12540bd80ea150446284d102ba0d849b5849f066101d616185410c260a9412a85db28ca0a2c11c84db19fe272410183ad069a01ac25e828f29ae094c491858b08ea16042d380c92536009c28b81c90ec627fc8148b2310ce0b8c22c91d080ab05b402b85e50bd6017400781150222136c0b7861b00aa01d41e2836100c238cc13186190586214c0ef407580aa05b42f585e5001e017402b811509b605bc03a864506e6162203ac00f02da17ac02b81190222017408a84db00ea559442f95c5063e1e8a03ac2c300ba015c08a84db028a05b420880550c36085c18d828f282601d40cd805b017a24140c3853d16e9061e28d8904817b02f45058963091d05562b9890480b7184c152800f120a1a144e88a4d0c3209bc3bf84550e7e16142d385be80ab003c0b680570232044402e811509b6186c2f585e502de03ec15285db08ea0a2c2be823904ae0e3c03582c3051a488c30c81df06d61ab42c28247004a0ad414d926f030e13f43c1848903c6015402d815503ba146c28e82db18d105560aa80bd8a361474535405b80b602f467685271a2902f6565872d05b631449e6405b950e149c534405580b61c9c05e8fb30c8207740db82db00aa314a05ec727017a05564b18965150102f6abb880b0f3605544ee80bd13a90556abb880f0fea015425c864114a9016e02d8155019e15c47d3886b0ebe3ec20c3c06b01f614140cd8127030e06840ed81dd82f20b6c56388491899076e20681b785b62b0c29f8acc83432b2c2068c76830f05e40aa8727030e277c527871b1501061e9e689e5292a27620aaca7f150e06dc52e411785d249e207bca0105aa289a06ec0dd1f2d02de7c791872302464c906820a80af03dc268811702da135c2f285eb00ba003c30d861908ea015c0ae83c1082215ac447859d016e4a9c11a8ab5034102de208815902be05740ee81b512e606ac37c81d109f1015e07b84d1022e135c00780571162150405b82bd030d02de0fe936b17122bd420488cc80af05b403084750c32186c08b80f709ae))))) (q (q (q (ReplayFast.packedGroup 6 0x18bc998800d000a061c30e81db085206d425b8dbf065236ca02fc01d0b9e00b435384cf017a1cd426a83bd07760ed430c805f0b460a1403e86b704a501f62d1828519a2173c1c7825300120054090928900f9017e66885cf0d420eec2fc83710ba618c416c81cb00d608e414281a124e6017a03ec04b03b601f45129511143d00b605e8017005a02f4064873108ea17a42f1801d001e11fc0af8155050a03f474f927324321ffc005800d0786368426886eb1a4e15b400384fb035e00142c58f1d095a37620aac0bd01921cc423f802d003a0e3c11c827f10ae01ac3c5817909a205740aa82f7030e1acc00a86bf0f410556025815517d6146c5f1417990ae0f0a0afc0bd01921cc423f802d0bd2178c3098255003a0e3c00786e10ffe057c14292732432003401383c3029213440bc8187867e1d720bcd4071d3e076c45c829d0c3a05e40028429036a12dc3238dc91bbe4a1469041798096153440d866900fa288c7088a1e82bf17a439885e30dc21ffca038505071e08e413f826b00d6243c24682fd09b6057417b81559492012c0858beb17be2f9c20a825d0aad051668780dd97ca2f8c5e68be90fce2f82016c0bd01921cc42f485e30c26095400e800f06360eb41dc8145050a08e4035861908fe037426d878b091a05bc3c682170b02169c19586bd2662055494d89bf0ec600b410e877f0e7e16fc4604155938a0d9a06ec23900d617a42f1873101b9051605e83b9019209541ac835704fe0d2c0078613003a11fc30c84db097a1a0c246868100d600140db861c81fb1c1416940c98c3602f423a801d19a209544bd8619019205740d084db050a08e403580fd27161c241e191f71b421a1ca398d4903be06cc94d88a725fa012c6048a53110a076a07ec0bd003a03240d0815d071e0eb41ad801d0b9e11d414281dd047201ac4bd84db01f6334402580fd028a062c0aa815f098e260428b8179102d055607e818b00d6136c07d929b098a4bf44c0889f030e05520c5d5250a4e30b20c3c1ed066e3ecc424864117f9057e11c806b0992073c0e44145803a25ec03584db0c3214140c387cf066e077c44f84c102aa1c9c0f684c91092049c0d540c98c3200744bd80bd08ea33442e7861303164e2c0648285047201ac0ca83b309a20774344804b03be05640af83b3071e078c37c86bb248a206c0e88765103205120f1c5370f9e229c2ad94f51812108c0854195850a08e4035825509b60f0c8fb84bd1a921a1c0ef88a7042e17640ed9035278a06520edc04b0c09032600e8cd103164e2c30c897b0b9e02f42d1827f24e60dc490c800d019213449448ab50df103261a383c3019213ca0c5c01d12f602f41dc84db075a186402580fd03160a1411c806b01e200742e784750c320a140ee897b047201ac26d81db0df2130c0ef89b306cd076e30c801d12f6076c0c3c705030d07762ea8d2b08a1076e6c4823900d6173c0ef87cf098213240e4c1c70879062e30c801d12f602f41ac87450ba617540e486f9098618c416c81cb000a1d840c541c98e8a17542e985cf19a2168c1b88359097a25ec3098255030e18c40358005036f10a40da84b71b921f646d741b580d63cdc72f87891ab106ce058803d12fd06ae9e68bf68343168c99f418b83562e1c058805d1b29061e4c793de82ef24fc37c416d8b4e0f4a07ecab7181e30545f980fd1825055650c8a1f144a14fc511414585ee012c44c410ba8e22faa07cc01d0bed03c62d0887481bb1b8448c40c990420ddc92340bd803a0b8205bc41d083e46da050c631154901fe2a185470a9233e203ac4590215015e01e8120803b028426c807f00ea0a2c007801d00ae01fc05080b700ea17b411085a10cc618ac3748017258e47ac5148437072a517c00240b78dc61b742f385a11096264431685b2814301d4050807f0515028602b807f00ea007437186dd0bce003c05085cb015309ac14440a180ea0884007801d00ae0af4160822300fe1b8c36e85e70bda1684144823900d606c433181b303be18b4050846b0dfd028636e86e3051209acaf2847307ad01fe05c805680eb015c02dc5ed00a5015e02d801d00ae219202dc057003a1ee45bb805300af007403a805700b60a2411c806b0cc901d602d80572bbd016e02b801d00b619846a087350c5218b4091806f912a018202dc01d00ae016c26c80c880b7015c2f2801d0b4218ec0078061047201ac02d926306aa4dac064868b0e6a16343288609026e1354356847500aa01bc322881f00ea06b490481e3071201fc0aa40758a0a51240bc80bc80df0a9467f8541107e4c2403794d700ba22f405e8b750ced016e02b8061047201ac2f28613003a168431d800f01921a2c39a858d0ca2133c304813709aa03e435685a708ea016c40f807506be4dac02a849f016e02840d584fd03c61b2c180807f8fe2220428e807e8143207c030823900d6141406e80a1034602a438984e10fee22040fa807e81bb257c0f19449017b1c7c9b68a10816f0d7c24f85e500aa4dac356831b054a02dc27e928d120a22bc27f952d230502de40f8061047201ac28287cf0cd602dc05081a301521c4c27080bd178a247c0bc88c2817b07d405e40b792be26d40f1891f0e3e4db203ac6ad00c208e431d82bd06a64a9c59d81af12aa257c282838903c601d445f807f8fe21c7c440407580ea) (ReplayFast.packedGroup 6 0x3d4085c011034103d604b80650776120c00780f5021607ec1da824711fe056207ac00101a2034c64780f5033207844b88284823307ec088d42b0359042e03283bb012e000408f4065812e091c0858e9f090617dc0328001078604440fd848328564be414281ad258a0dec37386e101410446000810b012e091c74f83c30902120c2fb806528560a1402591f706f624fc087800109de4e5c24185f725023a7c23b8da125920c940a2410b812e003c032810b02220464427410b812e0d5c1d6800109062724008810a817f07ec0d68111023202fa0e9c0a7023d01960e9800f012e00f400080d101a603d403281d5013a10641e141d3812e034406981e106ae003c01e8001050a074c2e18713004a22a467f41d381a2034c0f0803d0002029c08e41cb809652c461441c989d20c620b0c7951895025e04b81c92bda05840e48247012e120c14284e911fe50ba0e4c161012e0bdc123819b890601f20b0c097050a05841b383ad048e120c27488ff04a600240098015272e4b6c18c942928560fa20b0c247128905661ed8284827314140d7409780ea323c1a5827f071e0eb41dd8c8f18160b2c2d182c1191e0adc605803f041a04e4168809d090617dc4028b9507aa025a09cc0d3103a049c24180cb021a044c0818b350902044c8fc8a308227012c0b0410f89060422086c04b0002120ca6141098096518c608409f883e0124a694075a856503413f820d0906027c1dd822104520d2c2fb82b728564a3c24181090ac2157403a85f482131a04a1580010906032c26d86830bea1754018874f0096162c390837515e6089453c81091eb2413c61f90828063153429c84c30061042602582dd155e040c582409f8906120423b8247013e1a8435485f711fe168c31881f4813f09fc000848309d223fc2d183711121017e91785c08003017c0ec806b04720004084810d001e027caf588a88213017c00081d30556029c42c800100be074c15581d9257a0ee40408c8f047903fe9ca8108817f238c0cd405f89b200040ff805f022a027c2ef80d10e01027e0009401285602fc06084de80bf027c00080a700be216204bc4e911fe0b3a02fc05f0002388414585150082043404b80ff027222a204bc001021a044c04b883501ff076c0e440978002029c0e5405f89a2025c0ac815d07660ee424183eb00be00041d983b903fe027c05180d1100a16e42a781752bd61b641d2827f05ed027eb158000812f057400080a72c5501f6025877080eb1b543184001800200140ec806b047257ac207841109b2135c03e84830196092414480750102027c1e888eb001e043c07f8d311d1e3a1412b8e6308561edc12082f316b901d614f8001800203440ff824900fa0294007809f042a135c1fc81d50906136404b82c126d601d43938bc70e522f0a03ac16301f602040f14001849209749b5826304ba01f423b809709ae0a940a48483019601d49118001047d01d612e82c300f900060f88685048a345c2cf868504361e143a8800100e9098e12e84d70a8214e403e81ff08ee1344161942b01aa01dc2f380bf00620a8c24f928e84bb07fc124800f012e035412e8e670e7909760ff80d525f202fc470425798e223a204bc07d03fe0faca328249061a025c04f80d110de085204bc07d04920c34145946508ee095426b82a50292032c98d930d2856485c6cc825700ee0af440380310b16096c04b8f8305fe3e5c18e8f8e812f00bc0008f330e9a165c3ad9027012e452a12dc25b2301095e03e8249061a0fac56f80d728ca4c6c6cc921728560a2c12a84d7054a05240658257100e00c42b9858b057a096c12e807580ea3d2a12ec0010e921e4c12e8fe71fde40749b4900884bb00bc20e845923a20aec8a2425ba336458418e8a3484af4c3423b8076849301f4123c4830021091623690e4848324dc5cf422b84f208964e8901f08810876374888c83e722ac915407d89b201f442c41f18a3621e20b0d557161d01f60b0807d051600fc0ff8289047201ac40e8157090623fc0f9407d82c20ee464784d7050a07fc0b083b9076605741c780d12746094c2bf858103e2326c438804b00f9058626c816110b10816a0f8c3317dd058626881ff01aa030405f92f907d608140b0810f04333a7c145420587d607fc06a80c3053e120c0ae83b3077208142fb84e911fe017c2d186890466553c2a688870df108161d981ff01aa0304241810b850a23fc129407d80fa0bdc085407d840a01f210bd17322f212ac8b74021a34646cc01090da840b4aec4044203801e1dd20fac611048102ee8c080bb20d107ce11c806b21f24a9421e41f18aea096a0f6c6bd29a107ae00782331259078e11f8aef2aba245a03ec89b00fa22820edc20d15bd072e0078ade83930a141078ade80bf197c274805e836f1c1437d85f2836b245c11f852315dd06ae62382dd1951065626692f883170fc45a54189899a035208bc189092903de08b80f682f300fc11a415f85b62f520aac04b2a6903f605881a30f1d03264438ac880fb1014203405f91fe1a2441d402d805a00749ba40578a12309a016c01d017a00b402f86a10d4e133c39a8475077a0eec1da8619065601f4142823900d615340ef86b30d7a39e4064805700960d04192861c80af1d9402b40c985ee076a03ec619065617a439a83bb076a184c13f81a12432)) (q (ReplayFast.packedGroup 6 0x4cc423e86810062051c100849f2c0d00c6a0885d70542006c340847d011200c44528830806301e438684c70dae080401840898002175c10881fb0112061ca088c0b02e60a849989521281a07540058013272a49fc38487ab0602131c16b40898f9607ec02a85d7181605cc0bf81a70bfe1fa42fb80112bb60a2c0448f350aba14dc46e840f115a03fc989946f01d6125c94440558b42369c00082bd00220a2c15f942b0bae3b3c12495bd016a1b7423b80550a024be42d081d30ae620bc14e884c83a7175cade8ecf0b42084432b858d051e0e2c14241ab8022087205ac5ed0022007405a8e2104aa00040c380cb0bda17bc2f382a52bbe0a2c14482bd05820a3ca158ad1250206847c391771fe6000c8b740b58bda08fa03ad09f016a01d481d804b003a032c0f38f5c816b02d403a903b0096074c7ae828b04ce032c5b340b583a6065c6f282ba80eb074c6f281ab002201d4953809726e901d60d58f5d1bca3f1406780b500ea00b205ac1d3035600441c785a3009602d498285f700160d2c910945704de4aec82883cb10b22862001c5970005099e84f81e79afa4232001d455000620920e9c1d3059e56420e9d09f00963d7430981d320760a6484641d383ce120c0e941e784fe06aa0e9c02d051106ae836841320f506362ea84eb27da1ec400d84a10aa215e4373861b282d013ea8c8d7308e21c14a53404d847201ac2b3804d009e1f420a0c08d07e2286208ed22b0702125a070c2c1016200f40709542821705041c240e180de0b042d78c8f06ae06940cf811526ea004c030810b089e11fc070410b8e6a20ca070c4db098a35240258c6d01af035c31a919481af035c8c784ab2301035e8ff84a722fd02ce71a82ed1509018e622806b081e018c72f804b058a0f2c07080a717a101be12b810b00de069401e80d7000233fc16080b281af01bc0e981aa80df042c0d2808107a2074c03780d701da3334a04800106c2164c02940d7800a02043d3859f0076012c1e8806f01ae12ac1378ec9052a0f2c3dd8e5e81af01ac00280810f4e0d3c3be879f021606941e8806f1e5239d4196818d1d7a02041e88e7500de3ca408581a5007a057408e80d71e020f2c3dd8e56831b3af473a806b06c23a641b687fc8217042c04083d103a601bc0f3818d04ce032ca07829126e9099e03781e7021602041e887a7000a167c133429180220d82133c18d00d6479c6a741e78e0601bc38586eb03a6079c133829103962c84053852d16350a4628d8267800a099c040810b0f4e012c3c041e7946614742f0410b83a6042c0d5c2c126e9042e622808107a2074c037806b0472032c000829102160e3c9f7828903cd042e002806b021639fc7218c3f1a5d042e002870b0e061bac15381ab0d9e042c75442a7854e01aa0d5c2df1cbe3914194835703550b7e035840f058a0f2c62e4291800a01ac6228e59058a032c796939b1a9d099e12a82f525a223aa0e9c48300d608e4016806080df3cec03740e1881e28ac62d406f85ca038402982e50e161c0c03740e185ca0adc0e982e500020b7c0f382910e22099418d8267019601ac20780a711a237dc69b80e123cd0b7e17280010522032c15b82a505bd074e172800103a60ada148c35b05210b96421832700d503de07b848316d50b8e2bf85750a5e007205fd62b28564be405f42df80d637c469880e1108d0b6604b828a85530aa48b742d7860e21f216ac17b2501048e1828122828f051c36b41a183420b544b483ef0bda181a0d0c1a1090617ec63a42d588122c9a169c6e90f8233442e785d12862081e2d0813702b7174c10341579fea3ffc2588ffa826717bc0c3800f12ea047c16185ed02ae248c6cd941305e2491424294a91d9e07f45248a9f170a04cc5be415790c617b435285731d9e07f449840ad8002056c0ab80ac85a347ac97d92c68597012c13695d084df09bc17682ca84df45b403190c50b3209bc8b1804b06921dfc39f85ad22c90b2e03190c522da012c7c28d7d22c90a5e02482968533166413a82988573000400e406380c6454c209915e856326ac0aa4063a2da0ae48af835720ba0b2c9538ff1030a458c2cb81d90f52002ca2b91250562018c0fa82d1019600b2168c1af22c63fc47c2802d104a50344a88aac859f120c00e42cb9d020aea15cce8105720aee04b802c85734c140ecc1d900210ade42c82e0856b10242018af48557102c5c041b183be04dc9b081b0853b252c417429b801e234a147c72f084e24ba0c3c01d014e58ac00e80a7030e1ba412e4285873e15ca0c3c01d014e061c373825c830f003c00e88d3289a007405381fb0bda00442f385ef01aa4be414f92030dc2061c02093571ec60a2442687a0830f029c0fd80d524061b84a15829f25f21c2400785ef0bce17b4008892f0236095c147828b272a25f470280eb12ea4b9c386818684f318b41aa83e31ec5098eaaf948284bb480caed406f8822210c037425788fe12049ba824989020072073c0e71009091e00785bb2411091620083ff03e909062968523185908561b18367005a025c95341f583ea55ca0ffc12d072653a20fac483022507c62ea846683cf104441741e39312218a0f0c1f703de2b920edc10d0206044a0ecc483005906b64b3836683432c6416d89f282b3079c046818e828b025c42c40f58002136a04bc0970906) (q (ReplayFast.packedGroup 6 0x43938145075607bc05c81a70cde04bcacf8171044201542fe80311216029431d8097152d02e6088814503de00a40808c670e4e02cc000810903fa06040b08671025a54fc0b8822100aa17f40188a8f014a18ec05c8a968303044408080b3000204240c081870bf9058608081608303014c088810103fa00a400b86870302147c289885b0e66077c35e8192822304440808a8d19e506060c080290202319c0a2872703fa255c0e181a12a0a05c20d3cce105ba317a0c9cce705ba31820a2c10101660004ae641118d9a040405980010052319c08481fd0222216c0f083fb02e201540a282dd15ce0eac4894145958a56a458c4111820202cc000802918ce051456881110812373c3df882b047504460a2810101660804000802918ce04240c982dd192e2b9c0888b428327000461c8ac51632044643080a70a0a04420a2c101016604240fe8055028a17ec0f34145820202cc0148c670002051416e95a715cd051600095a7158900a6014810189060b3c30e4029828a064c08480b300020b7464b8ae70742133c670812f0052095c05381fb2856216c0d3872d01f64f32014c0b30002064c16e8ae7028a325c5a181010802047c014414583fa0eec0c982db2bbe05120f3c1fd016601545a1419383fa079c0598001158a012c5e98b77187213541d081fd00962f4c0f380b316ee30e40008ac518c61cb40c941fd934608fa0c9c4cf0326317a0f3c04b059e2f4a040c62b1a4d0196040836680530194014824a80cb00a40258f5320f209ec837801d0f02032c818800300c90516025810f143501961608fba805307f400e80cb09063d4c10a8fbb006200a42d190710092094c02c8753105241bc0a2876720f2117482f94170b2e01940f3807484a709dc008905e842b07f400e80cb1ea60b0483790310b3e0b2c024907083fb014c007825320de051483c8f53135a41c40fe82d320ee115c83993f308ea07c20fec0530b2e417c03a81fd0d22249432a9031097a323c10a84ab093e41d20fec31b191e07f2129c7670baa3d4c83c827b1f76033c025800f20de051422e905f20ee1f0403a82530d2240c42d185f50e2a120c511425380a641bc3c087670956063483a4145a0de00b40658f5320e201240a2825304aa51542cb907884a700b47a990710092120c00880cb20de08f4818859f05950516029802d0906004412981f10289094e029802d090600442fb906f20e6115c0328144847b00149824081800a0d8a037c0530dd21442035c0310039014e029808100de08f40358005191d01ae029808100de08f4160806b04720a2415b405384a601ac11c828900c20a7c0294253853e00b2125c10f0c39017e168800115ad011e023802f0b2e16ac02f42498b42119409b41e78d2209f46b641d38f9a0a5a031c0490b6209847384005805a076442c835903b200b4005848300c6168c0f3834b0636025c2fa806b1ab200146aa8d371a5a34bc2e385ab083a166c1e64063805a002c24180cb03a6079c1a5835904924a9c04b8005049612dc031424b852601aa124c1d306ae58aa0e9c24b03a60d64124802c84970b040f380b103b7120c0ed4249853e025a108ca230442283a0f3c1d306b20d5c01680cb012e002c03580051b5e377c61f8d2083a700b4241801110b106d63ab822111a1039e073953c81d3157c372854081cf03a4073887e8367003c16a41ab8b2e16b20bfc06f036505ce0628498816f108405b400b8906002a0b7caf9051504d609a93c082af1c144c741478b9a206a050c095058d022654d800113f901e6124897a80cb1ba483b4031890600c202ac2210906029c018c00b058500860008097077d002e01885f7011200c49ef800b0062302c03292f900220a943e5808900aa4dac03c868b00420c3c050852b1179008602a808900621f2c008806500424dac000892080434dac01081330812245a099c91b1791028615a8b8908022c0a03cc00126d60284ab1886300420aac03c857308f6488a050c00126d620bc03c847b11761a9203cc079274e15ca03cd36b27ad00868ba916f096245e2005c0310bae302c032800125f20a7c00882a50f96022402a80cb051a504c151800b00261b5c100936b11a201e41ec82a9004220bc2b9815722ee000c7c34021800200c403285d70546004c60592f9053e1b5c100805501121f2c008800b26d6234403c80a10036032c1c28699062e0c6c3f1823f10e6008203cd36b00f2020c050c2e3049d01e64458a971275019600880310f960a2a018c065002201940188055057a022400085d700f2028435f82a309de07f4145893081431bac399828b126206d4019407980ca302ca15805500622c2415e8089000208441b0836901421afc18083092a3a24b42e4873326d604cc00483452792577c6cd80790d4904ce26d828b04961a0a050c06500aa0af41b480890002175c67f82a280f320bc2b94065a6621afc0188055125a01e402a85d70542004ca088da711fe168c129819700ca0a1a03cc0552662175c150807929b6065c005935f28220b62018c0310142104402a8da70b460b640cb40a1806210442eb82110bde15ac050403198160a7c01885ef0002175c108813302de1634a1a41338062028645282bd0dce1b8460580010bae084497c942b08ee0044050828b04b206ac0994031811200042eb94110542) (ReplayFast.packedGroup 6 0x336c0c5804f0a810b4e98985431982004431d86f5037e06e43788dad09fa33bc155c2ab16810b262a285430596152467d811b08ee11d41648ce485a303c4003845908ba3c42165c11b0a92151c239847f09020b242658cd8859303c4003801108b2117407c8f10858f004431d854903721bc42a184d1099e2bac0428d02858b08bc0f842bf8b421b8c30d85f08567175415395bc85570ff43b9429b802209e623a847701f104de09b86608237046c003410184f2040209cc08d14ed03c600882ab08ee11d407880f98dd203e2078c139000e03c40d7829a85570aac00382b3057b0a9c24342b3800e03c409c829b0a8a150c155854919f605d4a0642ab899604e214dcdc5099615242a182ab05362d2a155c54305560a6c5a042ab88ee150c14d89f5011e08bc0fa429b830a3aba09cc0070a8e150c09c829b169a01fc23b8cdf011a29c214dc5490a8e12042398b4919b2023453641398a9215142a38139053611cc2988cf6853715142a385431a0a01fc299823b88ee11d407c413981e204e477140f181e2001a0b6c5a105363b52078ced11dd24fe43ea87e101e23b5c08dc0110b42175415382950bea08bc00e844d08a2000408d8cfe81e30044222844708b6393477185a10dd2039a04dd3f90436355a003c0071afd01de31280e30925001e01480110b420aac6b0842b00ee0a546ce86190c36001c11d800f01e2419c18d868b0d3a359c47781d502d901de00885a10556358437486dd0dc6365c0078457094a362c6c885d529aa4d349fb80ed046e183c27b82bb2a9e01dc228809b030e33fa156c45700510aae1558d97096635fa155cd7f095a3644008823d8aba18ac37482952862229c30c8136846b37840708e18815b00f40d280ad017100e601780391a45062e2a3854319bd00460c582ab002208f42cd8235055a0d9415384ab1e1617542fa8f250b46383477c8d4b0b524fe413a873b05910ab62558d90846b062c1558011047a08d42cd8547056600b46ba8d9d1b0a1dec68e426183da126a11ac18b002208f4155859b0a9215142a182610baa0a9c2fa85a3096208d4005848108ee33ec60d84eb055908d62748547005a0af4239823509d63cbc77f8d510ef63a8215ec48700ee132c2b18266854f15242a18483053611d423f8cdb011e29ba130c2a7031608f42cd836509623c44008818b047a17dc27484b71ba24a6c94884cf09a2130c643802304c2047a11ec011031615242a385431dd23b4469e85950ef63a2c0168097090211dc11e8bb304ea37f215ac19305224a6c26184ed02890aa630d86e70bed074eabf804b0a92151c2a185f50bf2186c00781d30d7a08dc60b8479183d074e2a485450a86306423c8c2280230a940e9829b0021074e0c582ab03a63a2c2098eae83a712c415a8d97005212c42558f1f055203b422c8f1103a60aee30c861b028d074e77f80111d42354413b80cf03a6086a15ac4ab056a36440c68d8b057635bc22387df0fa636149fc8d9c8577002c00e42b589560ad475f818d0052116475c42b58956007424180110052116415a84131d350ad60c684131d2909ce91893f884e309c4694827d1c3109c613982711aad0aae155801d05560b0415385490a860a6424084771a020bac5d942ab85560ace2a48543090211dc0258c1a85570a9c9ba42a9896212dc6ed42a780960a6a0c5cd5b1e0e3ce40c58e1d27f21f6c3c3804b2465062e025818b053715242a1848308fe11d400e8c1a8317168c2a485450a860a6c15e801d045e12047658cfb1c4e332415394170236062a153c2c11b4600a478c84591ddd0a6e02585490a864dd423b8481183508d62a28543184629dc1738d08843715242a3946a8077012c01d85490a8e09b4024821b1cfa10ca117c477003907361c1837d00c1007e12a801f0536216200fc2a704aa00040fd838f10c619f411795db014e075c06080830712093c0e685750b0208d49ab800d003d08be12a822f24ea0732117c00104aa218c153838f25f2020c11781cc854f00041cb829b00020954151c04b0751099632b86d504c90a86007957f0361056628d850f184503be3b78158804b07ec44e860300ca03bc0124251828a1af4128416587ea0592124c32f1cb60cb430a41e983d207d2029c05304910a7e029896e831b014c0c6429d80a6538a14cc05305b102fe02980be815b014c05641b180a606c214bc05305a5091e0298246812f014c04b417780a605da07ec05301f903c602980f0852b014c288429380a61932148c053146d0a3e029850c850f014c552414780a6051a142c05308c505be029816e84ff014c3e840ef80a603ba0dbc053036d099e02986ba84c3014c3d5425380a62292128c05308c1092e02987b4847f014c246423b80a6199211bc0530f190886029869e842b014c402409b80a6026a103c05310210806029825083fb014c1bf41ef80a610da0f3c0530f15078602987bc83bf014c159400780a6001a09bc053026d075602986308387014c2a641a780a6152a0d0c05309b9064e02984428303014c17e417180a620da0b0c053046d051602981de8223014c0ea410980a61c72080c3551b31039e2eb800b003a17e205cc05301cd02ce0f294c8814b014c103843080ab330c22f82f10c760192010c053004100c602981f90eed00a602981fd005204040848c670166)))) (q (q (ReplayFast.packedGroup 6 0x12c8fc812d142e120c1758bf880070e3c025803b00b247e409680030e2e2f7a001c03b00b2147c025838f23f204b450b848317f21ca40f2810325a6203c3b58151012e18ec3f981bb101a1dbc0c7814904aa0eec01b8bfb0006098a02cc04b143e120c0e5403b809600ec029ca1f00022ae201dc04b0076147c00083bd0772288cac58a148077012c08689d2806f00ec086804b0c26072c081838f0e5247e401b92eb2a2a04ac09480870122244448694d2809f02245b2922516c100ee309838f0096287c4e989fd23f204b450b83ad0e2e0d0a01bc72929b247e2008c00f002200dc32780398dba014a01bc2cf0022168439a869d03aa17e2008c483059e1adc39a802d0d561f7433e801105160804030402b8d561f7433e894c80231cd424182c1191e4a9c00286ab0fba19f435b86b90511001e0158ed10056001c00880371dfe02b401d4037805600e4008804f000e4d342628037003a05fa027c02b094a3be201dcdcb095a08f477c40398966372a01bc0ed007a00041a2800f0332067c45484e502860442015c02b006e3b7401c8e0d0b3e00ec6a54039805600dc01c8f0b000e00442d285d50582074a01cc20d005600dc76e800700220b04014829708ae3c7a01bc0371a7a086c3ed87470faa1f84008862b000e302c7268063088e38ac76b820f0eb21754a4584f5057e09aa01bc039002200dc18d80590136355c3ed87530f0e013c9c38ea70102386202cc0390022355c02c8ea7010209b470c405984ee355a027c049005e001c02c8e03270e032c11a4037807200dc008862b000e198c3538ea70136355c3ed802f0ea6013ca298e030292378401e93e8809f001c12a817904e100e601b80110c56165c2d493f90e76208c01c8663009e1a2c35385c104e237cc9f08d32807300e418d93f90fb61e1c008807700e634a41ad8d9f1a6501de01c831b27f21f6c3c38011196201dc6d484b3047a384a03bc31b27f21f6c3c38cb1007200a40088007015a03b470984571c0e4fcc15d82c480734fe43ed87530b2e00442a3808106ba00e403980771b76195413e943280ef4fe43ed875300221c3c259823d1d4101ce0088d23096608f46a8404f800e004433181790d1609542e040378b42004201ac00f003a0a5a015c04f0022150c0398dc501be12a4771855d1d5e00d4736862d00ee00dc03f8d3d0fb61f5c01587870e86124c2b480851bfa349c1a98e8b02962b4a042c0a1043d00de02780731b8a00442548ee31d5e00d4736862d00ee157406f85490a8e02146fe80a1018a00dc10f877d0e761fb4249856f1a7a012421c40c58b323ba2050c011001e0a9414b4085802218b42a385430b4a0d4c33184d3193901de008833d066637f46938e8a80e7013c2448007015a01cc03b87ef0fa601fe10d8d3c80e703ec00885450a8e150c736879101d64d046a480732792135c6824073800e00446e2803d02420d54736404f894a12b4244804f006b00d403b404f800e0284017821b00921f6c39d87530f0e208c06280e91b6a376c109804f007e36a413a92331d6e06aa027c55d000e15242a1807f1a9201cc042804f058e32ca042c0110c7615140dc86f10a8632dc26884cf15da021468540738aba00443748540809f11240d1804f050a01cc1ea407f8aba004413c807e81d3001c00885490a8a151c01e80ad1cf6084c3c880eb268204046a493c90c8633da062c0071bc202b479740a1800e348c0568d50806b1fbc3e9809a800f03142ae80f10022001c25984ad1e3e18ac77f8f2f27f216843ed87530f0e35443878ea10d4e020433194791c25001e05080f1000e376c22e8dcb1bc203c42cb8007006a09cc21640c58a8a150c06280e916a2152467d800708ee04e467240e981fe031400380110a92151c2a180f90236265c66f8cdb08ee26a460781370c5613b42a080e9098605142f78518826f150c2a38cdf09a22b946a48cad002218ec37884cf151e33b208dc00701f2024c07f811b02da004208dc00701e211640508dd1030a3ae207cc0c50a92150c5a580f908ee27d207cc0ff0022032c07c80c50a86152423a8b4a81ff031400380ff090611d42a485431696336c0468a6e81ff03fc15285490a86046c66d854301fe0a9408d8007018a11dc4d4411b802207c416840ff81fe000423b80c5014203c400385490a862d2c66d8aeb08ba040c6ed40ff818a001c2a1801d018f26e460740c5814206bc14d85490a8a150c67d80c5018e14cc00382b30021031e2a485430a8a33ec0ba80a1000e204c15e40c58a861524003801119b60b44153806e814303c400380110a92150c08d82cb014211641688d450b421ba4739854101fe3ae40628cc901ce0f2c72940c58236028414d82d0814300440c582c90596046c2a4854319b6265c05080c52592321c063862b2522146432d84d1023d031e0e885490a8611c466d40c58596150c164811b01424bf466080fb002218ec37a81bf03721bc467782ab0022062c31580a10596150c4cb854919b64a44164811b26061c1c2388173018e2274267866081430b2c2a189970a92336c008818b0c560b2408d84ed05a6150406285a10142119423840c5818e0314237889d026d0b4e374801083170b24165811b01f600442a485430316336c16982d50dbe140c0e8951908e10b5607d811b05960b242a182d30a92) (q (ReplayFast.packedGroup 6 0x159415a84b700750206373800100960adcabf8081056a021a038c0b1000231fca9e8084802f002437480370dce005c33d802309d201c4042c1db007501c600586e10996183429c8001001e1b9c374811f139233fc116825308ee0ad43438da1130e01044a740178012022400b84d90096020200bc0890dd215943738071056a085c374808900e203ec18d863d006e141404284d509b2022c0fa80c703064b4c407876b029e005a045c08b0052023c4fa89ef2a2a273a045c08b0126298453389db14ca04bc8fa40718dd201c2044c0370dd2008c0009434806f17a4007803708ca243c0e185b500c100de2f6957f0b0200242f6800f0042120c3738851047e11fc0c9847500c20774025802903ea1c6401b853902c64a949e980fb02aa53ec392955d02824b0a043c0090dd200ec43681da810b0024000848300960adc3b888ff0ff2272406d40819516047c01d407f814e097203bd4af17b501ce46c851b0a4e2f12031d5d9027a065202bc7191a2205f2029c52100ad01461a2849f00c900ee830906b00a601447dc803b0052116483285d51d9e00ec0c68af080a701447dc8f510c26033c13d820b20c50146028902f1ea241ac13a859f0516012c05e80cb2bd2418a028c03b007e168c16092a72afe0aa40ef8289009b1c14a9c804d01a608541c18206809b1c1402680fd26ea073435c403b80763ee4834802908ba418201dd06120d2014c01d847500a1014e1178051a7e60ab4832403ba0c241a42fb8009005202c422b847727e6419201cc04b090607140fd81f52a9229e4a6394db033500ae167802b0906012c4cd815507560412015c0090056161c2bc82cf0bf100ae241801d005600242e7402b801e0e3c30c80390b0a029433e802b05120a2ca99935e8057003c2c2838f0c32029401c803b0cfa1a7414585a306e20a24a1f87350056019201dc38f001200e416787350906003c01d84310cf61f742b2867d05220a2c2d180d90baa35cc028804b005208c40af850f082610d2028c55d1b0500ee1c78039059e16bc14540398906007401c87350076014449e85d31129014601c838f00a210c433e82a280a3078401dc38f00c100e61678906806f11fc26d40318486042a012c15325c900862c785e30bd2160401c892e8033120c0618160802f2adc04689d28013009401080090032095c37480310b5e06bc64780170096001432b86dd0dc618ec01d8c6d2afe0554a7d8037028a1c9408286690d2a4ad4920403b8cae3ab426d4031806200ec004802100320144abf81ee80a316849ba80110cc500c601d80311816002437480210032095c0289537005a1b8c2d086530cae003c1af85350b0615fc2e8811d09b5014603180088077006400780090dd21b8c36e85a1035e00ec386805100a6018e1ad828a80a7189c38685a10dba1b8c0168663289a0a0c21d86b880a356e40d8403b80121b7437180212afe0512018c0090dd200c401d929c800f001c3aa403b82ba0a2a00bd5b9241d00260108031004a00640078257007600249ba957f0e62228c2f485e30dc2018c11b84da801300649ba803b00620094398800900ca1b8400b81810152243a00bc0250062228c00b400980760094028803111461cc400786e10b46178c9af800905120fb435c405180620a2c012403b80a600ec02881ae80a701cc018801900a501ce01880250032003c39886ed161217a4998828b1d3e010407084750daa1bac901920904a208cc3a586a280c7009408a80310431016e0fc92a50351014e36a8915004501462f680190eca1cc436a90430cea05da01dc01926e900c600c802c804b009400c82e0804b006402d40218032007200fc13b0061006602880250076014c5ca81750c2e008400781fb2a1622a4022831b01a2027405180a70002032c12b804b005205640318657229e02ec00f888918da006412183530215018e007848300ca1b5427488590a760a7a028c0250076014c5ca81750042003c0fd950b1152011418d80a70196095c002805104aa025c8a7804b00520066946801902b2018c25695e71f41018e8e28fad0852574200cd5e700310146012803b03f6542c0298063172a05d40008257078a01448a7923a80a30084068802500a600ec00781fb2a1622a40008063000a54dc3e4805080c700143978657076206b2029c0210076029c029835b00b3025c42c4053804200ec0cc821503f6009406882470002095c13284da809f1f74496403b8042029c2418c8f007606dc37185a1054100ee14c8858804b095c01081a50146003c04e80d104fe0f5420c8533014e0094241800b0dc21ba4647860d09d203cc1db402580420274051800f01a209fc20c81a5033a029c241825700760094032801525b6002c30681c880770f540008f168043000412b962b023214cca0080bf030e030c28280010906002c27486e70dc21ba474f90b90c1a4e440a2804b01ba47cc04b80210cfa0f1a01bc68b0aa62682001c38f2afe012c001803703ca040c01d8a1f23f2147c96981bb025e203450e876f0d0e064488994e1080228645128a1506560eb45b3403b890600dc01d819b0e2e072a01dc48300060eb40cb40378006012c029851f021a0e3c4e983af29662852001c38f0096000c0278037005a012c241800105d62aea01bc04b071e000c0278037143e120c5eb8c28806f) (ReplayFast.packedGroup 6 0x2392019c073036a10d2018c5370f8e38c200fc483004617fc01c801500f2000c009828b0be2174c3f4800b003e093403582590062013c6c48050803f120c01185ff002a009403c801f00060a2c00985f10ba6505c15280cb0cfa55f424f8d83008201cc01980530f3200f2020c00326d500f633e868b05160964041807301ee073cad9804c803f03d400ac003099e132c01280230906004cb0085f10ba6505c2ff80010e6e005408e81450582130c6c180290ae6017caef882e802b120c001828b0996008c00996010bfe00541268259097a17c42e994170002032c39b882f0052051400f84c31b06010a00ac4cb023a133c39b40138006004c26784810b460a2c2bb80390906008c2ff80012b760104126824f245635240f98687002a030439b8063050e07ec01e9228808312040118003002600942d1828b04b201cc24b84cf097a002c00080cb105e010c21293de8027000c24080250b460a2c2bb80390906008c3f480950bfe0004022824d04b2136c3ee804f00a24f7c0fd801304ce4a4424f8591008203da009cd890002360c5788f3508a2004c0d34051910e035a027c00100a101160018025009e12042d1828b0072120c01185ff054a000406584db0fba19f4abe824f093e01140098da11b06014e4608763038226fa027c003090200942418023012a000401d84da809b0a94a728a068073008c11d403184b203d43ee80f707d2261a011c4770006008c01285ef00621cbc355867903d500c6012804d0006000401880231612003c02795df105e048c2e485b7030e002c02983611ede0b0c075803880a7000c01180012bbe120c04c882f030e179c2f782c125f221341a88053022e245a029c2dd0155013e0018001006212040058ad710c60a2c9b78223036623f2026c003004600940008187009a02e42ee404d804a000c0118001030e179c05a857308a233fc2ee40258006120c01285f70046013a012c2b7090617dc025810f0006008c24080090906009412a800109b612f400180cb03ea14a402182dd00ed010e8c98f8f230e51848c0400383b201640ec80430902002402580cb000607d2021c4830bee120c3dc8043001e0b8c11040438906251a01cc0012a7900c601186d4804f050c0c44025804a30a42409374804b00e426c803108260adc9fe8039004a0214007892715760e641d08bf925e22fb433e936f101e202c406876b0ff61e6c3d987e510021dbc5ec937505b61fe4618804d0c7e19240298c05222607d40fd805505e20c0c9e188a9037605ac0b4804302c612bc0a692f901aa0a742728c1d004e027c23440439562309415b867d001e4dbc5f68303115207ec97c81710c1622742bd804280ab19f49b7838903ae04f4454940080a72f6433e83c9061e53cc180812718420e1c11c805300aa12fc37b867300ae309436488212aca0a340fa82cd037a0a0202bc4e709c606f40b382cc80ab122424587c31849014e37986af097e309424487c2809b00e4018839917f20e845f687f918624ff49ba92f1101e1fd42099381009a1ab43588489180a12e4ab281da809b4bc4406882b270257e43588c25180a0c043e14025871e009201ccc2f00624dd41d5810c80634ff4012c00f25e2492c15b880f00ae1dac41e805517da01b40268bf929e60c04610803126ea043401c92b101f60d7c113817b29b60094aa4404da4964bc4407883d00aa2fb4036805707921eb43fd808503ee01c455d810d14420b6c26c8c2f08be18ec0408c2100a6525461886bf009902069bb866d01c604d2038d24b25e2203c41e805517da01b43d682b7269e30bc1448239296d01b602b82b72afe0eb49ba806d17f101569258055288501b604b863b08be30bc0fe83bb0d7e511202bca79180a00241f98c3080a7154c39b805317da015692580090489014e61784d115764bc4925880f00121dac3d6883d03ea29e4a798bf9016603ec02a404d802e1baa020c24900820ce402b403f916e23d44cc401f8a4e120c099401185720adc0ae81150002007410c400588fe323c241803f015e01b400786b50d6e012c0088071000a00ac00f808105b61db2002c6b5056e08a40028483007e003c35b85b9287600a4004804b2946186c2e7874502b607549ce88b5009a1d3c0299175010e120c02582db2895021e5e883f317b9011e1348046810b095415b408180960ac203ec4cb02ad01d61c781e280e3012ca7d406b86360aba031c2930211015e191833b2059010603a826f0642092201ec369152e015c020803d00d5015e02b802d00ae0adc020803d000250ac04b835b023e07ec0048af702de198202bc2b700820a2a028c483124100ee0318082806f023404781f48047000424180170012002c37386e10dd214142ae883f0c1a008c01b85650c7a19ec01d88f715b61564407880d0ed61dbc0258113021a01f40ff816517e100ee24188ff09d214e4000800f130e168c2fa85d50076089c0288056807724ac3d48065001a068201bc001002e136c37e868704a63772011c55d0002003c011821d09b5008e00586e10aba18342f785e70002005c00784cf051e377456b40178aba00dc00b85e70bde003c10e80230002061c26d828f023e00ec54a82dd020d008e00e801780121ba400b80711ffe3fd401184ab1ff1008e03880171fea00dc37386e9010a020401140859ffe))) (q (ReplayFast.packedGroup 4 0x18640308483001e008442b81e70a52012c636876d09a2145c0c98260801300a4025800b00060a2c002952900c2120c007850503be00d42da800d0042215c0048017121e07743b6853903ea26c40f48193006e097c969876902c603bc406400d80060184005952903be16d43828483006a0a2c0078cd10bf217542a0807d1b1214dc6c1951f0f8e127c0068065243100662ea807b1cf236842fc81250036051a008c02b0022016a00ac5730baa002c15b957f051254a42fa85f90c3611d442b82510b6a0772009c0010179002e000801c800700b4000c0030002120c0658013090201bc00585f7049607c4004869d09b612f434384c30dfa36b42c580850085002e15280130906000c037848108ee002c00080cb052a1b8c00486dd001e00542e4826b0512006406481ed1006136c2c5868b0cae007c01d8312803f01d412d91072326011c7c7401984d6120c34184cf045a210200ac01309060a5400785e70dc612042d080010b02189c327862b0032136c973813f038e009a009c48300461fa404a85ff004a002c0099417002a01e400f82c12856080c0198255007200c403f40398a8206d43a7805d125200a2019c025003e004c0058483004617fc160942b040600e400a80790be2174ca0b87e9012a000c018888729ca00cc01f80290456) (q (ReplayFast.packedGroup 2 0x8940fa800d01ce17e412085c703d2001c50f8a25001e102471784d90d220844102400f933624f41184007816e012c2b88037071a165c80c8f4b203a082403480490b5206ac066802f1046209c3c9873b0ef21ce4033875124ee4fd417c84910262001c70180e4801b012c001828b000a005400881f50c36) (ReplayFast.packedGroup 1 0x5800100964c7423a800b0906184c00186190c36004c12a828b2a520014025802908fe002400a80190022)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35755 : (runProg 6 (evenMask 217) (s35755,get4 s35755 0) p35755).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H4_R1_H1_R1_H3_R1_H2_R1_H4_R1.H2 := by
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
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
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
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z257 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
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
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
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
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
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
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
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
  have Z671 := (m.sepC 13 (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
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
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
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
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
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
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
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
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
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
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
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
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1875 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2087 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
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
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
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
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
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
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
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
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2550 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2608 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2718 := (m.upC 52 0 [48, 60, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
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
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2929 := (m.upC 56 0 [60, 48, 40] (by decide))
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
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2979 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2982 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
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
  have Z3035 := (m.upC 58 0 [62, 50, 42] (by decide))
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
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3139 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3149 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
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
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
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
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3370 := (m.bitC 4 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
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
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3865 := (m.bitC 60 0 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3898 := (m.poolC true [11] [16, 32] 0 1 (by decide))
  have Z3938 := (m.poolC true [37] [16, 32] 0 1 (by decide))
  have Z3950 := (m.poolC true [42] [16, 32] 0 1 (by decide))
  have Z3954 := (m.poolC true [44] [16, 32] 0 1 (by decide))
  have Z3958 := (m.poolC true [47] [16, 32] 0 1 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3993 := (m.poolC true [7, 25] [16] 0 0 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z3997 := (m.poolC true [7, 26] [16] 0 0 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4261 := (m.poolC true [21, 26] [16] 0 0 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4263 := (m.poolC true [21, 26] [32] 0 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4301 := (m.poolC true [21, 55] [16] 0 0 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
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
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5919 := (m.poolC false [34] [30, 46] 1 0 (by decide))
  have Z5943 := (m.poolC false [51] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5983 := (m.poolC false [3, 27] [46] 0 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6055 := (m.poolC false [5, 27] [46] 0 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6119 := (m.poolC false [9, 24] [46] 0 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6123 := (m.poolC false [9, 27] [46] 0 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6187 := (m.poolC false [17, 27] [46] 0 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6258 := (m.poolC false [18, 34] [30] 1 0 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6262 := (m.poolC false [18, 36] [30] 1 0 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6308 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6319 := (m.poolC false [20, 36] [46] 0 0 (by decide))
  have Z6320 := (m.poolC false [20, 36] [46] 0 1 (by decide))
  have Z6326 := (m.poolC false [20, 40] [30] 1 0 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6419 := (m.poolC false [24, 36] [46] 0 0 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6435 := (m.poolC false [24, 45] [46] 0 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6462 := (m.poolC false [27, 36] [30] 1 0 (by decide))
  have Z6463 := (m.poolC false [27, 36] [46] 0 0 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6471 := (m.poolC false [27, 40] [46] 0 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [27, 45] [30] 1 0 (by decide))
  have Z6479 := (m.poolC false [27, 45] [46] 0 0 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6498 := (m.poolC false [29, 34] [30] 1 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6502 := (m.poolC false [29, 36] [30] 1 0 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6510 := (m.poolC false [29, 40] [30] 1 0 (by decide))
  have Z6511 := (m.poolC false [29, 40] [46] 0 0 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6518 := (m.poolC false [29, 45] [30] 1 0 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6531 := (m.poolC false [29, 57] [46] 0 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 45] [30] 1 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 40] [30] 1 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 45] [30] 1 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6614 := (m.poolC false [36, 45] [30] 1 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6658 := (m.poolC false [40, 45] [30] 1 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 45] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 24, 45] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [17, 29, 40] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [18, 29, 36] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [18, 33, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [18, 34, 45] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [18, 45, 57] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [20, 27, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [20, 29, 36] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [20, 34, 45] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [20, 36, 45] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [20, 45, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [24, 27, 45] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [24, 29, 36] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [24, 29, 40] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [24, 36, 45] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 36] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 36, 40] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 45] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 40, 45] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  intro h24 h32 h42 h87 h88 h94 h96 h100 h102 h104 h106 h108 h118
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u36 := (R u100 Z1818 100)
  have u99 := (R u108 (R u104 (R u100 Z1849 100) 104) 108)
  have u98 := (R u108 (R u104 (R u100 Z1855 100) 104) 108)
  have u116 := (R u108 (R u104 (R u100 Z1861 100) 104) 108)
  have u68 := (R u108 (R u104 (R u100 Z1862 100) 104) 108)
  have u40 := (R u104 Z2030 104)
  have u44 := (R u108 Z2242 108)
  have u49 := Z2507
  have u113 := Z2508
  have u54 := (R u118 Z2753 118)
  have u63 := Z3230
  have u127 := Z3231
  have u31 := (R u63 (R u32 (R u15 Z1563 15) 32) 63)
  have good : Claims4 f s35755 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3733,(R (R Z6982 u94 94) u98 98),(R u1 Z3 1)⟩,⟨(R u79 Z793 79),Z4770,(R u79 Z793 79),(R u79 Z793 79)⟩,⟨(R u32 Z1512 32),Z5358,(R u32 Z1512 32),(R u32 Z1512 32)⟩,⟨(R u63 Z2814 63),(R Z6198 u99 99),(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨Z247,Z3996,(R Z7131 u98 98),Z247⟩,⟨(R (R Z1017 u68 68) u88 88),Z4900,(R (R Z1017 u68 68) u88 88),(R (R Z1017 u68 68) u88 88)⟩,⟨(R u104 (R u100 Z2074 100) 104),(R Z5512 u102 102),(R u104 (R u100 Z2074 100) 104),(R u104 (R u100 Z2074 100) 104)⟩,⟨(R u127 Z3057 127),Z6446,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨Z471,Z4248,(R Z7321 u94 94),Z471⟩,⟨Z1262,Z5071,Z1262,Z1262⟩,⟨Z2345,Z5832,Z2345,Z2345⟩,⟨(R u127 Z3251 127),(R Z6588 u99 99),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨Z671,(R Z4480 u102 102),(R Z7648 u98 98),Z671⟩,⟨Z1382,(R Z5226 u102 102),Z1382,Z1382⟩,⟨(R u113 Z2531 113),(R Z6064 u98 98),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3491,(R Z6789 u68 68),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3774,Z7015,(R u65 Z31 65)⟩,⟨Z901,Z4796,Z901,Z901⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5405,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2921 49),Z6234,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨Z281,(R Z4062 u87 87),Z7176,Z281⟩,⟨(R Z1072 u87 87),Z4924,(R Z1072 u87 87),(R Z1072 u87 87)⟩,⟨(R Z2134 u106 106),Z5580,(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨(R u108 Z3107 108),Z6479,(R u108 Z3107 108),(R u108 Z3107 108)⟩⟩,⟨⟨(R Z509 u106 106),Z4296,(R Z7412 u94 94),(R Z509 u106 106)⟩,⟨Z1291,Z5102,Z1291,Z1291⟩,⟨Z2362,(R Z5958 u68 68),Z2362,Z2362⟩,⟨(R u63 (R u32 Z3268 32) 63),Z6660,(R u63 (R u32 Z3268 32) 63),(R u63 (R u32 Z3268 32) 63)⟩⟩,⟨⟨Z710,(R Z4620 u102 102),(R (R Z7697 u94 94) u99 99),Z710⟩,⟨(R u32 Z1406 32),Z5256,(R u32 Z1406 32),(R u32 Z1406 32)⟩,⟨(R u118 (R u113 Z2572 113) 118),Z6098,(R u118 (R u113 Z2572 113) 118),(R u118 (R u113 Z2572 113) 118)⟩,⟨Z3555,(R (R Z6844 u68 68) u98 98),Z3555,Z3555⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3863,(R Z7058 u98 98),(R u65 Z69 65)⟩,⟨Z941,Z4818,Z941,Z941⟩,⟨Z1879,(R Z5427 u87 87),Z1879,Z1879⟩,⟨(R u42 Z2977 42),Z6292,(R u42 Z2977 42),(R u42 Z2977 42)⟩⟩,⟨⟨(R u79 Z331 79),Z4126,(R Z7218 u99 99),(R u79 Z331 79)⟩,⟨(R u118 Z1121 118),(R Z4952 u87 87),(R u118 Z1121 118),(R u118 Z1121 118)⟩,⟨(R Z2214 u44 44),(R Z5676 u102 102),(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R u127 Z3162 127),(R Z6512 u94 94),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u79 Z555 79),(R Z4338 u87 87),(R Z7452 u98 98),(R u79 Z555 79)⟩,⟨Z1307,(R Z5161 u102 102),Z1307,Z1307⟩,⟨(R (R Z2400 u102 102) u106 106),(R (R Z5994 u68 68) u99 99),(R (R Z2400 u102 102) u106 106),(R (R Z2400 u102 102) u106 106)⟩,⟨Z3321,(R Z6716 u68 68),Z3321,Z3321⟩⟩,⟨⟨(R u15 Z735 15),Z4710,(R (R Z7745 u98 98) u116 116),(R u15 Z735 15)⟩,⟨(R Z1442 u96 96),Z5307,(R Z1442 u96 96),(R Z1442 u96 96)⟩,⟨(R Z2671 u36 36),(R Z6128 u94 94),(R Z2671 u36 36),(R Z2671 u36 36)⟩,⟨Z3616,Z6897,Z3616,Z3616⟩⟩⟩,⟨⟨⟨Z194,Z3886,(R Z7108 u98 98),Z194⟩,⟨(R u24 Z976 24),(R Z4870 u102 102),(R u24 Z976 24),(R u24 Z976 24)⟩,⟨(R (R Z1950 u40 40) u54 54),(R (R Z5476 u87 87) u102 102),(R (R Z1950 u40 40) u54 54),(R (R Z1950 u40 40) u54 54)⟩,⟨(R Z3014 u106 106),Z6348,(R Z3014 u106 106),(R Z3014 u106 106)⟩⟩,⟨⟨(R u1 Z420 1),Z4190,(R Z7249 u98 98),(R u1 Z420 1)⟩,⟨(R u32 (R u24 Z1193 24) 32),Z4999,(R u32 (R u24 Z1193 24) 32),(R u32 (R u24 Z1193 24) 32)⟩,⟨Z2313,(R Z5804 u102 102),Z2313,Z2313⟩,⟨(R u118 Z3211 118),(R Z6554 u98 98),(R u118 Z3211 118),(R u118 Z3211 118)⟩⟩,⟨⟨(R Z612 u68 68),(R Z4388 u102 102),(R Z7593 u98 98),(R Z612 u68 68)⟩,⟨(R Z1336 u94 94),Z5195,(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨(R u108 (R u104 Z2497 104) 108),Z6031,(R u108 (R u104 Z2497 104) 108),(R u108 (R u104 Z2497 104) 108)⟩,⟨Z3405,(R Z6749 u68 68),Z3405,Z3405⟩⟩,⟨⟨(R u79 Z757 79),Z4748,Z7839,(R u79 Z757 79)⟩,⟨Z1493,Z5328,Z1493,Z1493⟩,⟨(R u113 Z2745 113),(R Z6159 u116 116),(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3665,(R Z6935 u94 94),Z3665,Z3665⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3756,(R Z6988 u94 94),(R u65 Z19 65)⟩,⟨(R u49 (R u1 Z830 1) 49),Z4778,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u32 Z1516 32),Z5362,(R u32 Z1516 32),(R u32 Z1516 32)⟩,⟨(R u127 Z2834 127),Z6204,(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨Z257,(R Z4016 u102 102),(R Z7139 u99 99),Z257⟩,⟨(R (R (R Z1021 u68 68) u88 88) u116 116),Z4904,(R (R (R Z1021 u68 68) u88 88) u116 116),(R (R (R Z1021 u68 68) u88 88) u116 116)⟩,⟨Z2083,(R Z5523 u102 102),Z2083,Z2083⟩,⟨Z3068,(R Z6454 u98 98),Z3068,Z3068⟩⟩,⟨⟨(R u42 Z479 42),Z4258,(R Z7340 u116 116),(R u42 Z479 42)⟩,⟨Z1268,Z5076,Z1268,Z1268⟩,⟨Z2350,Z5863,Z2350,Z2350⟩,⟨(R u127 Z3255 127),(R Z6600 u99 99),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨Z690,Z4502,(R (R Z7657 u99 99) u116 116),Z690⟩,⟨Z1390,Z5234,Z1390,Z1390⟩,⟨(R u113 Z2535 113),Z6070,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3498,(R (R Z6819 u68 68) u98 98),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3800,Z7033,(R u1 Z36 1)⟩,⟨Z905,(R Z4800 u87 87),Z905,Z905⟩,⟨(R u42 Z1729 42),Z5412,(R u42 Z1729 42),(R u42 Z1729 42)⟩,⟨(R u113 Z2943 113),(R Z6254 u98 98),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨Z290,(R Z4086 u102 102),Z7190,Z290⟩,⟨(R u24 Z1078 24),Z4934,(R u24 Z1078 24),(R u24 Z1078 24)⟩,⟨(R u42 Z2143 42),Z5585,(R u42 Z2143 42),(R u42 Z2143 42)⟩,⟨(R u108 Z3116 108),Z6490,(R u108 Z3116 108),(R u108 Z3116 108)⟩⟩,⟨⟨(R u15 Z513 15),Z4302,(R Z7424 u98 98),(R u15 Z513 15)⟩,⟨Z1295,Z5111,Z1295,Z1295⟩,⟨(R u42 Z2366 42),(R Z5963 u68 68),(R u42 Z2366 42),(R u42 Z2366 42)⟩,⟨(R u63 Z3272 63),Z6670,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨Z719,Z4640,(R Z7708 u94 94),Z719⟩,⟨(R u32 Z1412 32),(R Z5281 u102 102),(R u32 Z1412 32),(R u32 Z1412 32)⟩,⟨(R u49 Z2597 49),Z6103,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3566,(R Z6859 u68 68),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3868,(R Z7071 u94 94),(R u1 Z92 1)⟩,⟨Z963,Z4824,Z963,Z963⟩,⟨Z1911,(R Z5431 u87 87),Z1911,Z1911⟩,⟨(R u42 Z2982 42),(R Z6308 u94 94),(R u42 Z2982 42),(R u42 Z2982 42)⟩⟩,⟨⟨(R Z349 u87 87),Z4136,(R Z7228 u98 98),(R Z349 u87 87)⟩,⟨(R u24 Z1133 24),(R Z4963 u87 87),(R u24 Z1133 24),(R u24 Z1133 24)⟩,⟨(R Z2241 u99 99),Z5683,(R Z2241 u99 99),(R Z2241 u99 99)⟩,⟨(R u127 Z3166 127),(R Z6530 u94 94),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z565,(R Z4350 u87 87),Z7467,Z565⟩,⟨Z1314,Z5166,Z1314,Z1314⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z6006 u68 68),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3351,(R Z6723 u68 68),Z3351,Z3351⟩⟩,⟨⟨(R u79 Z744 79),Z4724,(R Z7758 u98 98),(R u79 Z744 79)⟩,⟨Z1447,Z5311,Z1447,Z1447⟩,⟨(R u49 Z2717 49),(R Z6134 u99 99),(R u49 Z2717 49),(R u49 Z2717 49)⟩,⟨Z3632,(R Z6906 u94 94),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u1 Z213 1),Z3954,Z7114,(R u1 Z213 1)⟩,⟨Z980,(R Z4874 u102 102),Z980,Z980⟩,⟨(R Z2002 u40 40),(R (R Z5480 u87 87) u102 102),(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨Z3018,(R Z6408 u94 94),Z3018,Z3018⟩⟩,⟨⟨(R u65 Z437 65),Z4204,(R Z7256 u98 98),(R u65 Z437 65)⟩,⟨(R u32 (R u24 Z1199 24) 32),(R Z5027 u102 102),(R u32 (R u24 Z1199 24) 32),(R u32 (R u24 Z1199 24) 32)⟩,⟨Z2319,(R Z5810 u102 102),Z2319,Z2319⟩,⟨(R u118 Z3220 118),(R (R Z6559 u98 98) u116 116),(R u118 Z3220 118),(R u118 Z3220 118)⟩⟩,⟨⟨(R u15 Z630 15),Z4408,Z7611,(R u15 Z630 15)⟩,⟨(R Z1340 u94 94),Z5206,(R Z1340 u94 94),(R Z1340 u94 94)⟩,⟨(R u49 Z2511 49),Z6036,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3433,(R (R Z6754 u68 68) u98 98),Z3433,Z3433⟩⟩,⟨⟨(R u32 (R u15 Z761 15) 32),Z4752,(R u32 (R u15 Z761 15) 32),(R u32 (R u15 Z761 15) 32)⟩,⟨(R Z1497 u94 94),Z5335,(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R u118 Z2790 118),Z6170,(R u118 Z2790 118),(R u118 Z2790 118)⟩,⟨Z3684,(R Z6943 u116 116),Z3684,Z3684⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3761,(R Z6995 u98 98),(R u65 Z23 65)⟩,⟨(R u113 (R u65 Z856 65) 113),Z4783,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5387 u102 102),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R Z2855 u87 87),Z6218,(R Z2855 u87 87),(R Z2855 u87 87)⟩⟩,⟨⟨Z265,Z4036,Z7148,Z265⟩,⟨Z1043,Z4909,Z1043,Z1043⟩,⟨Z2099,(R Z5553 u102 102),Z2099,Z2099⟩,⟨Z3086,(R Z6460 u99 99),Z3086,Z3086⟩⟩,⟨⟨Z491,Z4263,(R Z7352 u94 94),Z491⟩,⟨Z1282,Z5086,Z1282,Z1282⟩,⟨(R u42 Z2354 42),Z5869,(R u42 Z2354 42),(R u42 Z2354 42)⟩,⟨(R u127 Z3259 127),Z6615,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨Z694,(R Z4592 u102 102),Z7677,Z694⟩,⟨(R u32 Z1395 32),Z5243,(R u32 Z1395 32),(R u32 Z1395 32)⟩,⟨(R u113 Z2540 113),Z6079,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3506,(R (R Z6826 u68 68) u116 116),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3830,(R Z7042 u94 94),(R u1 Z40 1)⟩,⟨Z912,(R Z4808 u87 87),Z912,Z912⟩,⟨(R Z1786 u36 36),Z5416,(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u113 Z2953 113),(R Z6260 u99 99),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R Z297 u102 102),Z4100,Z7194,(R Z297 u102 102)⟩,⟨Z1084,Z4938,Z1084,Z1084⟩,⟨(R u42 Z2153 42),(R Z5623 u102 102),(R u42 Z2153 42),(R u42 Z2153 42)⟩,⟨(R u63 Z3128 63),(R (R Z6496 u94 94) u98 98),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u15 Z525 15),(R Z4314 u87 87),(R (R Z7434 u94 94) u98 98),(R u15 Z525 15)⟩,⟨Z1299,Z5125,Z1299,Z1299⟩,⟨Z2378,(R Z5982 u68 68),Z2378,Z2378⟩,⟨(R u127 Z3292 127),(R Z6692 u116 116),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R Z723 u94 94),Z4680,(R Z7722 u94 94),(R Z723 u94 94)⟩,⟨Z1424,Z5286,Z1424,Z1424⟩,⟨(R u49 Z2610 49),Z6112,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3579,(R (R Z6878 u68 68) u116 116),Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R (R Z139 u68 68) u99 99),Z3875,Z7081,(R (R Z139 u68 68) u99 99)⟩,⟨Z967,Z4835,Z967,Z967⟩,⟨(R Z1920 u102 102),(R Z5441 u87 87),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨Z2995,(R Z6314 u99 99),Z2995,Z2995⟩⟩,⟨⟨(R u104 Z383 104),(R Z4156 u102 102),Z7237,(R u104 Z383 104)⟩,⟨(R u24 Z1185 24),(R Z4970 u102 102),(R u24 Z1185 24),(R u24 Z1185 24)⟩,⟨(R u108 (R u100 Z2277 100) 108),Z5701,(R u108 (R u100 Z2277 100) 108),(R u108 (R u100 Z2277 100) 108)⟩,⟨(R Z3198 u54 54),(R (R Z6535 u98 98) u99 99),(R Z3198 u54 54),(R Z3198 u54 54)⟩⟩,⟨⟨(R Z589 u44 44),(R Z4358 u87 87),Z7574,(R Z589 u44 44)⟩,⟨Z1322,Z5183,Z1322,Z1322⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z6015 u68 68),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3357,(R Z6736 u68 68),Z3357,Z3357⟩⟩,⟨⟨(R u79 Z748 79),Z4734,(R Z7772 u99 99),(R u79 Z748 79)⟩,⟨Z1456,(R Z5315 u87 87),Z1456,Z1456⟩,⟨(R u118 (R u113 Z2727 113) 118),Z6139,(R u118 (R u113 Z2727 113) 118),(R u118 (R u113 Z2727 113) 118)⟩,⟨Z3642,Z6913,Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u65 Z226 65),Z3980,(R (R Z7119 u94 94) u99 99),(R u65 Z226 65)⟩,⟨Z984,Z4890,Z984,Z984⟩,⟨(R Z2029 u99 99),(R Z5500 u87 87),(R Z2029 u99 99),(R Z2029 u99 99)⟩,⟨(R u63 Z3025 63),(R Z6414 u99 99),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u65 Z447 65),Z4224,Z7279,(R u65 Z447 65)⟩,⟨Z1235,Z5054,Z1235,Z1235⟩,⟨Z2329,(R Z5814 u102 102),Z2329,Z2329⟩,⟨(R u63 Z3235 63),(R Z6568 u98 98),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u79 Z646 79),(R Z4436 u102 102),(R Z7635 u94 94),(R u79 Z646 79)⟩,⟨(R Z1364 u31 31),(R (R Z5213 u87 87) u102 102),(R Z1364 u31 31),(R Z1364 u31 31)⟩,⟨(R u49 Z2518 49),Z6050,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3456,(R Z6763 u68 68),Z3456,Z3456⟩⟩,⟨⟨(R u15 Z765 15),Z4756,(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R u32 Z1503 32),Z5340,(R u32 Z1503 32),(R u32 Z1503 32)⟩,⟨(R u118 (R Z2800 u102 102) 118),Z6186,(R u118 (R Z2800 u102 102) 118),(R u118 (R Z2800 u102 102) 118)⟩,⟨Z3703,Z6970,Z3703,Z3703⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3765,(R Z7005 u99 99),(R u65 Z27 65)⟩,⟨Z886,Z4787,Z886,Z886⟩,⟨(R u32 (R Z1629 u31 31) 32),Z5392,(R u32 (R Z1629 u31 31) 32),(R u32 (R Z1629 u31 31) 32)⟩,⟨(R u118 (R u104 Z2888 104) 118),(R Z6223 u116 116),(R u118 (R u104 Z2888 104) 118),(R u118 (R u104 Z2888 104) 118)⟩⟩,⟨⟨Z272,Z4048,Z7162,Z272⟩,⟨Z1048,Z4920,Z1048,Z1048⟩,⟨Z2128,(R Z5558 u102 102),Z2128,Z2128⟩,⟨(R Z3096 u44 44),Z6470,(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨Z502,(R Z4280 u102 102),(R Z7361 u98 98),Z502⟩,⟨Z1287,(R (R Z5093 u87 87) u102 102),Z1287,Z1287⟩,⟨Z2358,(R Z5943 u116 116),Z2358,Z2358⟩,⟨Z3264,Z6627,Z3264,Z3264⟩⟩,⟨⟨Z702,(R Z4608 u102 102),(R (R Z7689 u94 94) u98 98),Z702⟩,⟨(R u32 Z1400 32),(R Z5249 u102 102),(R u32 Z1400 32),(R u32 Z1400 32)⟩,⟨(R u49 Z2545 49),Z6088,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3525,(R (R (R Z6836 u68 68) u94 94) u116 116),Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3858,Z7049,(R u1 Z44 1)⟩,⟨Z917,(R Z4812 u87 87),Z917,Z917⟩,⟨Z1791,(R (R Z5422 u87 87) u102 102),Z1791,Z1791⟩,⟨Z2961,Z6278,Z2961,Z2961⟩⟩,⟨⟨(R u15 Z308 15),Z4116,Z7201,(R u15 Z308 15)⟩,⟨Z1093,Z4948,Z1093,Z1093⟩,⟨(R (R u42 Z2159 42) u44 44),Z5647,(R (R u42 Z2159 42) u44 44),(R (R u42 Z2159 42) u44 44)⟩,⟨(R u127 Z3151 127),(R Z6503 u94 94),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u79 Z543 79),(R Z4322 u87 87),(R (R Z7441 u94 94) u116 116),(R u79 Z543 79)⟩,⟨Z1303,Z5136,Z1303,Z1303⟩,⟨(R (R Z2396 u102 102) u106 106),(R (R Z5988 u68 68) u94 94),(R (R Z2396 u102 102) u106 106),(R (R Z2396 u102 102) u106 106)⟩,⟨Z3317,(R Z6707 u116 116),Z3317,Z3317⟩⟩,⟨⟨(R u15 Z730 15),Z4696,(R (R Z7735 u98 98) u99 99),(R u15 Z730 15)⟩,⟨Z1434,Z5300,Z1434,Z1434⟩,⟨Z2652,Z6122,Z2652,Z2652⟩,⟨Z3602,Z6889,Z3602,Z3602⟩⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3880,(R Z7098 u99 99),(R Z164 u36 36)⟩,⟨Z972,Z4845,Z972,Z972⟩,⟨Z1931,(R Z5450 u87 87),Z1931,Z1931⟩,⟨Z3006,Z6334,Z3006,Z3006⟩⟩,⟨⟨(R u1 Z408 1),Z4178,(R Z7242 u94 94),(R u1 Z408 1)⟩,⟨(R u24 Z1189 24),Z4987,(R u24 Z1189 24),(R u24 Z1189 24)⟩,⟨(R u108 (R u100 Z2288 100) 108),(R Z5790 u102 102),(R u108 (R u100 Z2288 100) 108),(R u108 (R u100 Z2288 100) 108)⟩,⟨(R Z3202 u54 54),(R Z6540 u98 98),(R Z3202 u54 54),(R Z3202 u54 54)⟩⟩,⟨⟨(R u108 Z601 108),(R Z4366 u87 87),(R Z7582 u94 94),(R u108 Z601 108)⟩,⟨Z1329,Z5189,Z1329,Z1329⟩,⟨(R Z2478 u40 40),(R Z6026 u68 68),(R Z2478 u40 40),(R Z2478 u40 40)⟩,⟨Z3373,(R Z6744 u68 68),Z3373,Z3373⟩⟩,⟨⟨(R u79 Z752 79),Z4738,Z7807,(R u79 Z752 79)⟩,⟨(R Z1471 u31 31),(R Z5324 u87 87),(R Z1471 u31 31),(R Z1471 u31 31)⟩,⟨(R u113 Z2738 113),Z6154,(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3649,Z6920,Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u65 Z237 65),Z3988,(R (R Z7125 u94 94) u116 116),(R u65 Z237 65)⟩,⟨(R u24 Z988 24),Z4895,(R u24 Z988 24),(R u24 Z988 24)⟩,⟨(R u104 Z2064 104),(R Z5505 u87 87),(R u104 Z2064 104),(R u104 Z2064 104)⟩,⟨(R u127 Z3049 127),Z6434,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨Z455,Z4236,(R Z7291 u116 116),Z455⟩,⟨Z1254,Z5061,Z1254,Z1254⟩,⟨Z2340,Z5824,Z2340,Z2340⟩,⟨(R u63 (R Z3247 u31 31) 63),(R Z6579 u99 99),(R u63 (R Z3247 u31 31) 63),(R u63 (R Z3247 u31 31) 63)⟩⟩,⟨⟨(R u79 Z657 79),Z4456,(R Z7642 u94 94),(R u79 Z657 79)⟩,⟨Z1375,(R Z5220 u87 87),Z1375,Z1375⟩,⟨(R u113 Z2527 113),(R Z6058 u94 94),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3465,(R Z6781 u68 68),Z3465,Z3465⟩⟩,⟨⟨(R u79 Z785 79),Z4766,(R u79 Z785 79),(R u79 Z785 79)⟩,⟨Z1508,Z5349,Z1508,Z1508⟩,⟨(R u118 (R Z2804 u102 102) 118),(R Z6192 u94 94),(R u118 (R Z2804 u102 102) 118),(R u118 (R Z2804 u102 102) 118)⟩,⟨Z3718,Z6976,Z3718,Z3718⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3735,(R (R Z6983 u94 94) u99 99),(R u1 Z8 1)⟩,⟨(R Z810 u96 96),Z4771,(R Z810 u96 96),(R Z810 u96 96)⟩,⟨(R u32 Z1513 32),Z5359,(R u32 Z1513 32),(R u32 Z1513 32)⟩,⟨(R u63 Z2815 63),(R Z6200 u99 99),(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨Z249,Z3997,(R Z7133 u98 98),Z249⟩,⟨(R (R Z1018 u88 88) u116 116),Z4901,(R (R Z1018 u88 88) u116 116),(R (R Z1018 u88 88) u116 116)⟩,⟨(R u104 (R u100 Z2075 100) 104),Z5517,(R u104 (R u100 Z2075 100) 104),(R u104 (R u100 Z2075 100) 104)⟩,⟨(R u127 Z3061 127),Z6448,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u42 Z472 42),Z4250,(R Z7333 u98 98),(R u42 Z472 42)⟩,⟨Z1264,Z5072,Z1264,Z1264⟩,⟨Z2347,Z5833,Z2347,Z2347⟩,⟨(R u127 Z3252 127),(R (R Z6590 u99 99) u116 116),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨Z685,Z4484,(R (R Z7649 u98 98) u116 116),Z685⟩,⟨Z1387,Z5229,Z1387,Z1387⟩,⟨(R u113 Z2532 113),(R Z6066 u99 99),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3493,(R Z6814 u68 68),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3793,Z7023,(R u65 Z32 65)⟩,⟨Z902,Z4797,Z902,Z902⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5408,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2929 49),Z6242,(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨Z284,(R Z4064 u87 87),(R Z7177 u94 94),Z284⟩,⟨(R Z1075 u87 87),Z4925,(R Z1075 u87 87),(R Z1075 u87 87)⟩,⟨Z2135,Z5581,Z2135,Z2135⟩,⟨(R u108 Z3109 108),Z6480,(R u108 Z3109 108),(R u108 Z3109 108)⟩⟩,⟨⟨(R Z510 u106 106),Z4298,(R Z7420 u116 116),(R Z510 u106 106)⟩,⟨Z1292,Z5103,Z1292,Z1292⟩,⟨Z2363,(R Z5959 u68 68),Z2363,Z2363⟩,⟨(R u63 Z3269 63),(R Z6662 u116 116),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨Z712,Z4628,(R (R Z7701 u94 94) u99 99),Z712⟩,⟨(R u32 Z1407 32),Z5257,(R u32 Z1407 32),(R u32 Z1407 32)⟩,⟨(R u118 (R u113 Z2574 113) 118),Z6099,(R u118 (R u113 Z2574 113) 118),(R u118 (R u113 Z2574 113) 118)⟩,⟨Z3557,(R (R (R Z6845 u68 68) u98 98) u116 116),Z3557,Z3557⟩⟩⟩,⟨⟨⟨(R (R Z87 u68 68) u98 98),Z3864,Z7062,(R (R Z87 u68 68) u98 98)⟩,⟨Z951,Z4821,Z951,Z951⟩,⟨Z1887,(R Z5428 u87 87),Z1887,Z1887⟩,⟨Z2978,Z6298,Z2978,Z2978⟩⟩,⟨⟨(R u79 Z335 79),Z4128,Z7223,(R u79 Z335 79)⟩,⟨(R (R Z1123 u88 88) u94 94),(R Z4954 u87 87),(R (R Z1123 u88 88) u94 94),(R (R Z1123 u88 88) u94 94)⟩,⟨(R u108 Z2218 108),(R Z5677 u102 102),(R u108 Z2218 108),(R u108 Z2218 108)⟩,⟨(R u127 Z3163 127),(R Z6518 u94 94),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u79 Z556 79),(R Z4340 u87 87),(R Z7457 u99 99),(R u79 Z556 79)⟩,⟨Z1308,(R Z5162 u102 102),Z1308,Z1308⟩,⟨(R u63 (R u15 Z2411 15) 63),(R (R Z5996 u68 68) u99 99),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3324,(R Z6719 u68 68),Z3324,Z3324⟩⟩,⟨⟨(R (R u15 Z741 15) u31 31),Z4712,(R Z7747 u98 98),(R (R u15 Z741 15) u31 31)⟩,⟨(R Z1443 u96 96),Z5308,(R Z1443 u96 96),(R Z1443 u96 96)⟩,⟨(R Z2672 u36 36),(R Z6130 u98 98),(R Z2672 u36 36),(R Z2672 u36 36)⟩,⟨Z3618,(R Z6898 u116 116),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),Z3898,(R Z7109 u99 99),(R u1 Z200 1)⟩,⟨(R u24 Z977 24),(R Z4871 u102 102),(R u24 Z977 24),(R u24 Z977 24)⟩,⟨Z1977,(R (R Z5477 u87 87) u102 102),Z1977,Z1977⟩,⟨(R Z3015 u106 106),Z6402,(R Z3015 u106 106),(R Z3015 u106 106)⟩⟩,⟨⟨(R u1 Z426 1),(R Z4194 u87 87),(R Z7251 u98 98),(R u1 Z426 1)⟩,⟨(R u32 (R u24 Z1196 24) 32),Z5001,(R u32 (R u24 Z1196 24) 32),(R u32 (R u24 Z1196 24) 32)⟩,⟨Z2316,(R Z5806 u102 102),Z2316,Z2316⟩,⟨(R u118 Z3214 118),(R Z6555 u98 98),(R u118 Z3214 118),(R u118 Z3214 118)⟩⟩,⟨⟨Z618,Z4392,(R Z7596 u98 98),Z618⟩,⟨(R Z1337 u94 94),Z5202,(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨(R u108 (R u104 Z2498 104) 108),Z6032,(R u108 (R u104 Z2498 104) 108),(R u108 (R u104 Z2498 104) 108)⟩,⟨Z3417,(R Z6751 u68 68),Z3417,Z3417⟩⟩,⟨⟨Z758,Z4749,(R Z7841 u116 116),Z758⟩,⟨(R Z1494 u94 94),(R Z5331 u102 102),(R Z1494 u94 94),(R Z1494 u94 94)⟩,⟨(R u118 Z2781 118),(R Z6160 u116 116),(R u118 Z2781 118),(R u118 Z2781 118)⟩,⟨Z3672,(R Z6936 u98 98),Z3672,Z3672⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3758,(R (R Z6989 u94 94) u116 116),(R u65 Z20 65)⟩,⟨(R u49 (R u1 Z831 1) 49),Z4780,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1519,(R Z5384 u102 102),Z1519,Z1519⟩,⟨(R u127 Z2837 127),Z6210,(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨Z261,Z4020,(R Z7141 u99 99),Z261⟩,⟨(R (R (R Z1022 u68 68) u88 88) u116 116),Z4905,(R (R (R Z1022 u68 68) u88 88) u116 116),(R (R (R Z1022 u68 68) u88 88) u116 116)⟩,⟨(R u42 Z2084 42),Z5528,(R u42 Z2084 42),(R u42 Z2084 42)⟩,⟨Z3071,(R Z6455 u98 98),Z3071,Z3071⟩⟩,⟨⟨Z480,Z4260,(R (R Z7343 u94 94) u98 98),Z480⟩,⟨Z1273,(R Z5079 u102 102),Z1273,Z1273⟩,⟨Z2351,Z5864,Z2351,Z2351⟩,⟨(R u127 Z3256 127),Z6607,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨Z691,Z4504,Z7663,Z691⟩,⟨Z1392,Z5235,Z1392,Z1392⟩,⟨(R u113 Z2536 113),Z6071,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3500,(R (R Z6820 u68 68) u99 99),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3809,Z7038,(R u1 Z37 1)⟩,⟨Z907,(R Z4801 u87 87),Z907,Z907⟩,⟨(R u42 Z1730 42),Z5413,(R u42 Z1730 42),(R u42 Z1730 42)⟩,⟨(R u113 Z2946 113),(R Z6255 u98 98),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨Z294,(R Z4088 u102 102),(R Z7191 u94 94),Z294⟩,⟨(R u24 Z1079 24),Z4935,(R u24 Z1079 24),(R u24 Z1079 24)⟩,⟨(R u42 Z2144 42),Z5595,(R u42 Z2144 42),(R u42 Z2144 42)⟩,⟨(R Z3119 u116 116),Z6492,(R Z3119 u116 116),(R Z3119 u116 116)⟩⟩,⟨⟨(R u15 Z517 15),Z4304,Z7426,(R u15 Z517 15)⟩,⟨Z1296,Z5112,Z1296,Z1296⟩,⟨(R u42 Z2367 42),(R Z5966 u68 68),(R u42 Z2367 42),(R u42 Z2367 42)⟩,⟨(R u63 (R u32 Z3273 32) 63),Z6672,(R u63 (R u32 Z3273 32) 63),(R u63 (R u32 Z3273 32) 63)⟩⟩,⟨⟨(R Z720 u94 94),Z4644,(R Z7711 u94 94),(R Z720 u94 94)⟩,⟨(R u32 Z1413 32),(R Z5282 u102 102),(R u32 Z1413 32),(R u32 Z1413 32)⟩,⟨(R u49 Z2598 49),Z6104,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3572,(R Z6862 u68 68),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3869,(R Z7072 u98 98),(R u1 Z104 1)⟩,⟨(R Z964 u87 87),Z4825,(R Z964 u87 87),(R Z964 u87 87)⟩,⟨Z1912,(R (R Z5434 u87 87) u102 102),Z1912,Z1912⟩,⟨(R u42 Z2984 42),(R Z6310 u98 98),(R u42 Z2984 42),(R u42 Z2984 42)⟩⟩,⟨⟨Z353,Z4140,Z7230,Z353⟩,⟨(R u24 Z1135 24),(R Z4964 u87 87),(R u24 Z1135 24),(R u24 Z1135 24)⟩,⟨(R u108 (R u100 Z2273 100) 108),Z5694,(R u108 (R u100 Z2273 100) 108),(R u108 (R u100 Z2273 100) 108)⟩,⟨Z3175,(R Z6531 u94 94),Z3175,Z3175⟩⟩,⟨⟨Z579,(R Z4352 u87 87),(R Z7483 u116 116),Z579⟩,⟨Z1316,Z5168,Z1316,Z1316⟩,⟨(R u127 (R u79 Z2437 79) 127),(R Z6007 u68 68),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨Z3352,(R Z6727 u68 68),Z3352,Z3352⟩⟩,⟨⟨(R u79 Z745 79),Z4728,(R (R Z7763 u98 98) u116 116),(R u79 Z745 79)⟩,⟨Z1452,Z5312,Z1452,Z1452⟩,⟨(R u49 Z2718 49),(R Z6135 u99 99),(R u49 Z2718 49),(R u49 Z2718 49)⟩,⟨Z3633,(R Z6907 u98 98),Z3633,Z3633⟩⟩⟩,⟨⟨⟨Z218,Z3958,(R Z7115 u116 116),Z218⟩,⟨(R u24 Z981 24),(R Z4875 u102 102),(R u24 Z981 24),(R u24 Z981 24)⟩,⟨(R u104 Z2006 104),(R Z5495 u87 87),(R u104 Z2006 104),(R u104 Z2006 104)⟩,⟨(R u63 Z3019 63),(R Z6410 u98 98),(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨(R u65 Z440 65),Z4206,(R Z7261 u99 99),(R u65 Z440 65)⟩,⟨(R u32 (R u24 Z1200 24) 32),Z5032,(R u32 (R u24 Z1200 24) 32),(R u32 (R u24 Z1200 24) 32)⟩,⟨Z2326,(R Z5811 u102 102),Z2326,Z2326⟩,⟨(R Z3226 u94 94),(R (R Z6560 u98 98) u116 116),(R Z3226 u94 94),(R Z3226 u94 94)⟩⟩,⟨⟨(R u15 Z632 15),Z4412,Z7629,(R u15 Z632 15)⟩,⟨Z1341,(R Z5208 u87 87),Z1341,Z1341⟩,⟨(R u49 Z2512 49),Z6038,(R u49 Z2512 49),(R u49 Z2512 49)⟩,⟨Z3434,(R Z6758 u68 68),Z3434,Z3434⟩⟩,⟨⟨(R u15 Z762 15),(R Z4753 u87 87),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z1499,Z5336,Z1499,Z1499⟩,⟨(R u118 Z2792 118),Z6174,(R u118 Z2792 118),(R u118 Z2792 118)⟩,⟨Z3686,Z6945,Z3686,Z3686⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3762,(R Z6997 u98 98),(R u65 Z24 65)⟩,⟨(R u113 (R u65 Z857 65) 113),(R Z4784 u87 87),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u32 (R u24 Z1617 24) 32),(R Z5388 u102 102),(R u32 (R u24 Z1617 24) 32),(R u32 (R u24 Z1617 24) 32)⟩,⟨Z2859,Z6219,Z2859,Z2859⟩⟩,⟨⟨Z267,Z4038,Z7151,Z267⟩,⟨Z1044,Z4917,Z1044,Z1044⟩,⟨Z2109,(R Z5554 u102 102),Z2109,Z2109⟩,⟨(R Z3092 u44 44),Z6462,(R Z3092 u44 44),(R Z3092 u44 44)⟩⟩,⟨⟨Z496,Z4266,(R Z7356 u98 98),Z496⟩,⟨Z1283,Z5087,Z1283,Z1283⟩,⟨(R u42 Z2355 42),Z5870,(R u42 Z2355 42),(R u42 Z2355 42)⟩,⟨(R u127 Z3260 127),Z6616,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨Z695,(R Z4600 u102 102),(R Z7682 u116 116),Z695⟩,⟨Z1397,Z5244,Z1397,Z1397⟩,⟨Z2541,Z6080,Z2541,Z2541⟩,⟨Z3517,(R Z6828 u68 68),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3843,(R Z7043 u98 98),(R u1 Z41 1)⟩,⟨Z913,(R Z4809 u87 87),Z913,Z913⟩,⟨(R Z1787 u36 36),Z5417,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u113 Z2955 113),Z6262,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R Z298 u102 102),Z4104,Z7196,(R Z298 u102 102)⟩,⟨(R u24 Z1087 24),Z4939,(R u24 Z1087 24),(R u24 Z1087 24)⟩,⟨(R u42 Z2154 42),Z5628,(R u42 Z2154 42),(R u42 Z2154 42)⟩,⟨(R u63 Z3139 63),(R (R Z6498 u94 94) u99 99),(R u63 Z3139 63),(R u63 Z3139 63)⟩⟩,⟨⟨(R u15 Z530 15),(R Z4316 u87 87),(R (R Z7435 u94 94) u99 99),(R u15 Z530 15)⟩,⟨Z1300,(R Z5129 u102 102),Z1300,Z1300⟩,⟨Z2384,(R Z5983 u68 68),Z2384,Z2384⟩,⟨(R u127 Z3293 127),Z6698,(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨(R u15 Z726 15),Z4684,(R (R Z7727 u94 94) u116 116),(R u15 Z726 15)⟩,⟨Z1428,Z5288,Z1428,Z1428⟩,⟨(R u113 Z2633 113),Z6118,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3589,(R Z6880 u68 68),Z3589,Z3589⟩⟩⟩,⟨⟨⟨Z158,Z3876,Z7095,Z158⟩,⟨(R Z969 u87 87),Z4836,(R Z969 u87 87),(R Z969 u87 87)⟩,⟨(R Z1922 u102 102),(R Z5442 u87 87),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨Z2998,Z6319,Z2998,Z2998⟩⟩,⟨⟨(R u104 Z394 104),Z4160,(R (R Z7238 u94 94) u98 98),(R u104 Z394 104)⟩,⟨(R u24 Z1186 24),Z4975,(R u24 Z1186 24),(R u24 Z1186 24)⟩,⟨(R u108 Z2278 108),Z5702,(R u108 Z2278 108),(R u108 Z2278 108)⟩,⟨(R Z3199 u54 54),(R (R Z6536 u98 98) u99 99),(R Z3199 u54 54),(R Z3199 u54 54)⟩⟩,⟨⟨(R Z590 u44 44),(R Z4360 u87 87),Z7577,(R Z590 u44 44)⟩,⟨Z1323,Z5186,Z1323,Z1323⟩,⟨Z2454,(R Z6016 u68 68),Z2454,Z2454⟩,⟨Z3359,(R (R Z6737 u68 68) u94 94),Z3359,Z3359⟩⟩,⟨⟨(R u79 Z749 79),Z4735,(R Z7783 u99 99),(R u79 Z749 79)⟩,⟨Z1464,(R (R Z5318 u87 87) u102 102),Z1464,Z1464⟩,⟨(R u118 (R u113 Z2731 113) 118),Z6140,(R u118 (R u113 Z2731 113) 118),(R u118 (R u113 Z2731 113) 118)⟩,⟨Z3644,(R Z6914 u116 116),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3982,(R Z7120 u94 94),(R u65 Z227 65)⟩,⟨Z985,Z4891,Z985,Z985⟩,⟨(R u104 (R u100 Z2061 100) 104),(R Z5502 u87 87),(R u104 (R u100 Z2061 100) 104),(R u104 (R u100 Z2061 100) 104)⟩,⟨(R u63 Z3035 63),Z6419,(R u63 Z3035 63),(R u63 Z3035 63)⟩⟩,⟨⟨(R u65 Z449 65),Z4230,Z7282,(R u65 Z449 65)⟩,⟨Z1236,(R Z5058 u87 87),Z1236,Z1236⟩,⟨Z2330,(R Z5815 u102 102),Z2330,Z2330⟩,⟨(R u63 Z3237 63),(R Z6570 u99 99),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u79 Z647 79),Z4440,(R Z7637 u94 94),(R u79 Z647 79)⟩,⟨(R Z1366 u31 31),(R Z5216 u87 87),(R Z1366 u31 31),(R Z1366 u31 31)⟩,⟨(R u49 Z2524 49),Z6054,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3458,(R Z6767 u68 68),Z3458,Z3458⟩⟩,⟨⟨(R u32 (R u15 Z766 15) 32),(R Z4759 u102 102),(R u32 (R u15 Z766 15) 32),(R u32 (R u15 Z766 15) 32)⟩,⟨(R u32 Z1504 32),(R Z5343 u102 102),(R u32 Z1504 32),(R u32 Z1504 32)⟩,⟨(R u118 Z2801 118),Z6187,(R u118 Z2801 118),(R u118 Z2801 118)⟩,⟨Z3708,(R Z6971 u94 94),Z3708,Z3708⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3767,Z7010,(R u65 Z28 65)⟩,⟨Z887,(R Z4790 u102 102),Z887,Z887⟩,⟨Z1659,Z5393,Z1659,Z1659⟩,⟨(R u118 (R u104 Z2899 104) 118),Z6230,(R u118 (R u104 Z2899 104) 118),(R u118 (R u104 Z2899 104) 118)⟩⟩,⟨⟨Z273,Z4052,(R Z7167 u116 116),Z273⟩,⟨Z1057,Z4921,Z1057,Z1057⟩,⟨(R Z2130 u106 106),Z5561,(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨(R Z3097 u44 44),Z6471,(R Z3097 u44 44),(R Z3097 u44 44)⟩⟩,⟨⟨Z506,Z4282,(R Z7366 u99 99),Z506⟩,⟨Z1288,(R Z5098 u87 87),Z1288,Z1288⟩,⟨(R u42 Z2359 42),(R Z5954 u68 68),(R u42 Z2359 42),(R u42 Z2359 42)⟩,⟨(R u63 Z3265 63),Z6628,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨Z704,(R Z4610 u102 102),(R (R Z7693 u94 94) u98 98),Z704⟩,⟨(R u32 Z1401 32),Z5252,(R u32 Z1401 32),(R u32 Z1401 32)⟩,⟨(R u49 Z2549 49),(R Z6090 u116 116),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3536,(R (R Z6838 u68 68) u94 94),Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3859,Z7052,(R u1 Z45 1)⟩,⟨Z922,Z4813,Z922,Z922⟩,⟨Z1873,(R Z5423 u87 87),Z1873,Z1873⟩,⟨Z2965,(R Z6282 u116 116),Z2965,Z2965⟩⟩,⟨⟨(R u15 Z309 15),Z4120,Z7215,(R u15 Z309 15)⟩,⟨Z1108,Z4949,Z1108,Z1108⟩,⟨(R (R u42 Z2162 42) u44 44),Z5648,(R (R u42 Z2162 42) u44 44),(R (R u42 Z2162 42) u44 44)⟩,⟨(R u127 Z3152 127),(R Z6504 u94 94),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u79 Z544 79),(R Z4324 u87 87),(R Z7443 u94 94),(R u79 Z544 79)⟩,⟨Z1304,Z5137,Z1304,Z1304⟩,⟨(R Z2397 u106 106),(R (R Z5990 u68 68) u98 98),(R Z2397 u106 106),(R Z2397 u106 106)⟩,⟨Z3318,(R Z6708 u116 116),Z3318,Z3318⟩⟩,⟨⟨(R u15 Z731 15),Z4700,(R (R Z7737 u98 98) u99 99),(R u15 Z731 15)⟩,⟨Z1435,Z5301,Z1435,Z1435⟩,⟨Z2658,Z6123,Z2658,Z2658⟩,⟨Z3613,(R Z6890 u94 94),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R Z165 u36 36),Z3881,Z7101,(R Z165 u36 36)⟩,⟨Z973,Z4846,Z973,Z973⟩,⟨Z1933,(R Z5451 u87 87),Z1933,Z1933⟩,⟨Z3009,Z6336,Z3009,Z3009⟩⟩,⟨⟨(R u1 Z411 1),Z4180,(R Z7244 u94 94),(R u1 Z411 1)⟩,⟨(R u32 (R u24 Z1190 24) 32),Z4988,(R u32 (R u24 Z1190 24) 32),(R u32 (R u24 Z1190 24) 32)⟩,⟨(R u108 (R Z2291 u106 106) 108),(R Z5792 u102 102),(R u108 (R Z2291 u106 106) 108),(R u108 (R Z2291 u106 106) 108)⟩,⟨(R Z3203 u54 54),(R Z6546 u98 98),(R Z3203 u54 54),(R Z3203 u54 54)⟩⟩,⟨⟨(R u108 Z604 108),(R Z4368 u87 87),(R Z7584 u94 94),(R u108 Z604 108)⟩,⟨Z1330,Z5191,Z1330,Z1330⟩,⟨(R (R Z2479 u40 40) u44 44),(R Z6027 u68 68),(R (R Z2479 u40 40) u44 44),(R (R Z2479 u40 40) u44 44)⟩,⟨Z3375,(R (R Z6745 u68 68) u116 116),Z3375,Z3375⟩⟩,⟨⟨(R u79 Z753 79),(R Z4742 u102 102),(R Z7812 u116 116),(R u79 Z753 79)⟩,⟨Z1490,(R Z5325 u87 87),Z1490,Z1490⟩,⟨(R u113 Z2739 113),Z6155,(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3651,(R Z6921 u94 94),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u65 Z238 65),(R Z3990 u87 87),(R Z7127 u94 94),(R u65 Z238 65)⟩,⟨(R u24 Z989 24),Z4897,(R u24 Z989 24),(R u24 Z989 24)⟩,⟨(R u104 Z2065 104),(R Z5506 u87 87),(R u104 Z2065 104),(R u104 Z2065 104)⟩,⟨(R u127 Z3050 127),Z6435,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨Z459,Z4238,(R Z7296 u94 94),Z459⟩,⟨Z1257,(R Z5064 u102 102),Z1257,Z1257⟩,⟨Z2342,Z5828,Z2342,Z2342⟩,⟨(R u127 Z3248 127),(R Z6580 u99 99),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u79 Z658 79),Z4460,(R (R Z7643 u98 98) u99 99),(R u79 Z658 79)⟩,⟨Z1376,(R Z5221 u87 87),Z1376,Z1376⟩,⟨(R u113 Z2528 113),(R Z6060 u94 94),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3467,(R (R Z6782 u68 68) u94 94),Z3467,Z3467⟩⟩,⟨⟨(R u79 Z786 79),Z4767,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z1509,Z5350,Z1509,Z1509⟩,⟨(R u118 (R Z2805 u102 102) 118),(R Z6194 u98 98),(R u118 (R Z2805 u102 102) 118),(R u118 (R Z2805 u102 102) 118)⟩,⟨Z3719,Z6978,Z3719,Z3719⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3737,(R Z6984 u94 94),(R u1 Z12 1)⟩,⟨(R u49 (R u1 Z821 1) 49),Z4772,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R u32 Z1514 32),Z5360,(R u32 Z1514 32),(R u32 Z1514 32)⟩,⟨(R u63 Z2820 63),Z6202,(R u63 Z2820 63),(R u63 Z2820 63)⟩⟩,⟨⟨Z251,Z4000,(R (R Z7134 u98 98) u116 116),Z251⟩,⟨(R (R (R Z1019 u68 68) u88 88) u116 116),Z4902,(R (R (R Z1019 u68 68) u88 88) u116 116),(R (R (R Z1019 u68 68) u88 88) u116 116)⟩,⟨(R u104 Z2076 104),Z5518,(R u104 Z2076 104),(R u104 Z2076 104)⟩,⟨(R u127 Z3062 127),(R Z6450 u94 94),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u42 Z475 42),(R Z4254 u87 87),(R Z7334 u99 99),(R u42 Z475 42)⟩,⟨Z1265,(R Z5073 u87 87),Z1265,Z1265⟩,⟨Z2348,Z5853,Z2348,Z2348⟩,⟨(R u127 Z3253 127),(R Z6598 u99 99),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨Z688,Z4492,(R Z7651 u98 98),Z688⟩,⟨Z1388,Z5231,Z1388,Z1388⟩,⟨(R u113 Z2533 113),(R Z6067 u99 99),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3495,(R Z6817 u68 68),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3794,Z7026,(R u65 Z34 65)⟩,⟨Z903,Z4798,Z903,Z903⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5409,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2932 49),Z6246,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨Z285,Z4072,(R Z7178 u98 98),Z285⟩,⟨Z1076,Z4931,Z1076,Z1076⟩,⟨(R u42 Z2141 42),Z5583,(R u42 Z2141 42),(R u42 Z2141 42)⟩,⟨Z3110,(R Z6482 u116 116),Z3110,Z3110⟩⟩,⟨⟨(R Z511 u106 106),Z4300,Z7422,(R Z511 u106 106)⟩,⟨Z1293,(R Z5106 u102 102),Z1293,Z1293⟩,⟨Z2364,(R Z5960 u68 68),Z2364,Z2364⟩,⟨(R u63 Z3270 63),(R Z6663 u116 116),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨Z715,Z4632,(R (R (R Z7702 u94 94) u99 99) u116 116),Z715⟩,⟨Z1410,(R Z5279 u102 102),Z1410,Z1410⟩,⟨(R u113 Z2576 113),Z6100,(R u113 Z2576 113),(R u113 Z2576 113)⟩,⟨Z3560,(R (R Z6847 u68 68) u98 98),Z3560,Z3560⟩⟩⟩,⟨⟨⟨Z88,Z3865,Z7064,Z88⟩,⟨Z952,Z4822,Z952,Z952⟩,⟨Z1893,(R Z5429 u87 87),Z1893,Z1893⟩,⟨(R u42 Z2979 42),Z6302,(R u42 Z2979 42),(R u42 Z2979 42)⟩⟩,⟨⟨(R u79 Z341 79),(R Z4130 u87 87),Z7226,(R u79 Z341 79)⟩,⟨(R u24 Z1130 24),(R (R Z4957 u87 87) u102 102),(R u24 Z1130 24),(R u24 Z1130 24)⟩,⟨(R u108 Z2219 108),(R Z5678 u102 102),(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨(R u127 Z3164 127),(R Z6520 u94 94),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u79 Z557 79),(R Z4346 u87 87),Z7464,(R u79 Z557 79)⟩,⟨Z1309,(R Z5163 u102 102),Z1309,Z1309⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z5998 u68 68),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3325,(R (R Z6720 u68 68) u94 94),Z3325,Z3325⟩⟩,⟨⟨(R u79 Z742 79),Z4716,(R Z7755 u98 98),(R u79 Z742 79)⟩,⟨(R Z1445 u96 96),Z5309,(R Z1445 u96 96),(R Z1445 u96 96)⟩,⟨(R Z2673 u36 36),(R Z6131 u98 98),(R Z2673 u36 36),(R Z2673 u36 36)⟩,⟨Z3619,Z6900,Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),(R Z3938 u102 102),Z7110,(R u1 Z201 1)⟩,⟨Z978,(R Z4872 u102 102),Z978,Z978⟩,⟨Z1989,(R (R Z5478 u87 87) u102 102),Z1989,Z1989⟩,⟨(R Z3016 u106 106),Z6404,(R Z3016 u106 106),(R Z3016 u106 106)⟩⟩,⟨⟨Z429,(R Z4196 u87 87),(R Z7253 u98 98),Z429⟩,⟨(R u32 (R u24 Z1197 24) 32),(R Z5025 u102 102),(R u32 (R u24 Z1197 24) 32),(R u32 (R u24 Z1197 24) 32)⟩,⟨Z2317,(R Z5807 u102 102),Z2317,Z2317⟩,⟨Z3215,(R Z6556 u98 98),Z3215,Z3215⟩⟩,⟨⟨(R u15 Z621 15),Z4400,(R Z7604 u99 99),(R u15 Z621 15)⟩,⟨Z1338,Z5204,Z1338,Z1338⟩,⟨(R u49 Z2509 49),Z6034,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3418,(R Z6752 u68 68),Z3418,Z3418⟩⟩,⟨⟨(R u15 Z759 15),Z4750,(R Z7850 u116 116),(R u15 Z759 15)⟩,⟨(R Z1495 u94 94),Z5332,(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R u118 Z2783 118),Z6166,(R u118 Z2783 118),(R u118 Z2783 118)⟩,⟨Z3680,(R Z6937 u99 99),Z3680,Z3680⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3759,(R Z6991 u94 94),(R u65 Z21 65)⟩,⟨(R u113 (R u65 Z847 65) 113),Z4781,(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨Z1525,(R Z5385 u102 102),Z1525,Z1525⟩,⟨(R u127 Z2846 127),Z6211,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨Z262,Z4028,(R Z7144 u99 99),Z262⟩,⟨Z1023,(R Z4906 u87 87),Z1023,Z1023⟩,⟨(R u42 Z2086 42),Z5529,(R u42 Z2086 42),(R u42 Z2086 42)⟩,⟨Z3073,(R Z6456 u98 98),Z3073,Z3073⟩⟩,⟨⟨Z486,Z4261,(R Z7345 u94 94),Z486⟩,⟨Z1274,Z5084,Z1274,Z1274⟩,⟨Z2352,Z5865,Z2352,Z2352⟩,⟨(R u127 Z3257 127),Z6608,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z692,Z4508,(R Z7664 u116 116),Z692⟩,⟨Z1393,(R Z5238 u102 102),Z1393,Z1393⟩,⟨(R u113 Z2537 113),Z6072,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3501,(R Z6823 u68 68),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3823,Z7040,(R u1 Z38 1)⟩,⟨Z908,(R (R Z4804 u87 87) u102 102),Z908,Z908⟩,⟨(R Z1735 u36 36),Z5414,(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R u113 Z2947 113),(R Z6256 u98 98),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R Z295 u102 102),Z4092,(R Z7192 u98 98),(R Z295 u102 102)⟩,⟨Z1081,Z4936,Z1081,Z1081⟩,⟨(R u42 Z2145 42),(R Z5621 u102 102),(R u42 Z2145 42),(R u42 Z2145 42)⟩,⟨Z3124,(R (R Z6494 u94 94) u98 98),Z3124,Z3124⟩⟩,⟨⟨(R u15 Z518 15),Z4306,Z7430,(R u15 Z518 15)⟩,⟨Z1297,Z5114,Z1297,Z1297⟩,⟨Z2368,(R Z5970 u68 68),Z2368,Z2368⟩,⟨(R u63 (R u32 Z3274 32) 63),(R Z6690 u116 116),(R u63 (R u32 Z3274 32) 63),(R u63 (R u32 Z3274 32) 63)⟩⟩,⟨⟨(R Z721 u94 94),Z4648,(R Z7719 u94 94),(R Z721 u94 94)⟩,⟨Z1422,(R Z5283 u102 102),Z1422,Z1422⟩,⟨(R u49 Z2606 49),Z6106,(R u49 Z2606 49),(R u49 Z2606 49)⟩,⟨Z3575,(R Z6870 u68 68),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3873,Z7074,(R u65 Z126 65)⟩,⟨(R Z965 u87 87),(R Z4829 u102 102),(R Z965 u87 87),(R Z965 u87 87)⟩,⟨(R Z1918 u102 102),(R Z5439 u87 87),(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨Z2987,(R Z6311 u98 98),Z2987,Z2987⟩⟩,⟨⟨(R u24 Z359 24),Z4142,Z7234,(R u24 Z359 24)⟩,⟨(R Z1155 u31 31),(R Z4965 u87 87),(R Z1155 u31 31),(R Z1155 u31 31)⟩,⟨(R u108 Z2275 108),Z5695,(R u108 Z2275 108),(R u108 Z2275 108)⟩,⟨Z3177,(R Z6532 u94 94),Z3177,Z3177⟩⟩,⟨⟨(R Z587 u44 44),(R Z4354 u87 87),Z7485,(R Z587 u44 44)⟩,⟨Z1317,Z5179,Z1317,Z1317⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z6008 u68 68),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3353,(R Z6731 u68 68),Z3353,Z3353⟩⟩,⟨⟨(R u79 Z746 79),Z4732,(R Z7765 u98 98),(R u79 Z746 79)⟩,⟨Z1453,(R Z5313 u87 87),Z1453,Z1453⟩,⟨(R u49 Z2719 49),(R Z6136 u99 99),(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3639,(R Z6908 u99 99),Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3976,Z7117,(R u65 Z221 65)⟩,⟨(R u24 Z982 24),Z4877,(R u24 Z982 24),(R u24 Z982 24)⟩,⟨(R u104 Z2007 104),(R Z5496 u87 87),(R u104 Z2007 104),(R u104 Z2007 104)⟩,⟨(R u63 Z3023 63),(R Z6411 u98 98),(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨(R u65 Z441 65),Z4208,(R Z7264 u99 99),(R u65 Z441 65)⟩,⟨(R u32 (R u24 Z1202 24) 32),Z5047,(R u32 (R u24 Z1202 24) 32),(R u32 (R u24 Z1202 24) 32)⟩,⟨Z2327,(R Z5812 u102 102),Z2327,Z2327⟩,⟨(R u63 Z3232 63),(R Z6566 u98 98),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u15 Z634 15),Z4420,(R Z7631 u116 116),(R u15 Z634 15)⟩,⟨Z1343,(R Z5209 u87 87),Z1343,Z1343⟩,⟨(R u49 Z2514 49),Z6042,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3437,(R Z6760 u68 68),Z3437,Z3437⟩⟩,⟨⟨(R u15 Z763 15),Z4754,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R u32 Z1501 32),Z5337,(R u32 Z1501 32),(R u32 Z1501 32)⟩,⟨(R u118 Z2794 118),Z6182,(R u118 Z2794 118),(R u118 Z2794 118)⟩,⟨Z3697,(R Z6960 u94 94),Z3697,Z3697⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3763,(R (R Z6998 u98 98) u116 116),(R u65 Z25 65)⟩,⟨Z864,Z4785,Z864,Z864⟩,⟨(R u32 (R u24 Z1620 24) 32),(R Z5389 u102 102),(R u32 (R u24 Z1620 24) 32),(R u32 (R u24 Z1620 24) 32)⟩,⟨(R u24 Z2866 24),Z6220,(R u24 Z2866 24),(R u24 Z2866 24)⟩⟩,⟨⟨Z268,Z4040,Z7159,Z268⟩,⟨Z1045,Z4918,Z1045,Z1045⟩,⟨Z2121,(R Z5555 u102 102),Z2121,Z2121⟩,⟨(R Z3094 u44 44),Z6463,(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨Z497,Z4268,(R Z7358 u98 98),Z497⟩,⟨Z1285,(R Z5088 u87 87),Z1285,Z1285⟩,⟨Z2356,Z5871,Z2356,Z2356⟩,⟨(R u127 Z3261 127),(R Z6618 u116 116),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨Z696,(R Z4604 u102 102),Z7684,Z696⟩,⟨Z1398,Z5245,Z1398,Z1398⟩,⟨(R u49 Z2543 49),Z6086,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3519,(R (R (R Z6829 u68 68) u94 94) u98 98),Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3847,(R Z7044 u99 99),(R u1 Z42 1)⟩,⟨Z914,(R Z4810 u87 87),Z914,Z914⟩,⟨(R Z1788 u36 36),(R Z5418 u87 87),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u113 Z2956 113),Z6270,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R Z299 u102 102),Z4108,Z7198,(R Z299 u102 102)⟩,⟨(R u24 Z1088 24),Z4940,(R u24 Z1088 24),(R u24 Z1088 24)⟩,⟨(R u42 Z2155 42),Z5640,(R u42 Z2155 42),(R u42 Z2155 42)⟩,⟨(R u63 Z3140 63),(R (R Z6500 u94 94) u99 99),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u15 Z531 15),(R Z4318 u87 87),(R Z7436 u94 94),(R u15 Z531 15)⟩,⟨Z1301,Z5134,Z1301,Z1301⟩,⟨Z2390,(R Z5984 u68 68),Z2390,Z2390⟩,⟨(R u127 Z3295 127),Z6700,(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨(R u15 Z727 15),Z4688,(R Z7729 u94 94),(R u15 Z727 15)⟩,⟨Z1429,Z5298,Z1429,Z1429⟩,⟨(R u113 Z2635 113),Z6119,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3591,Z6884,Z3591,Z3591⟩⟩⟩,⟨⟨⟨Z162,Z3878,(R Z7096 u94 94),Z162⟩,⟨Z970,Z4837,Z970,Z970⟩,⟨Z1923,(R (R Z5445 u87 87) u102 102),Z1923,Z1923⟩,⟨Z3002,Z6320,Z3002,Z3002⟩⟩,⟨⟨(R (R Z400 u68 68) u88 88),Z4168,(R (R Z7239 u94 94) u99 99),(R (R Z400 u68 68) u88 88)⟩,⟨(R u32 (R u24 Z1187 24) 32),Z4976,(R u32 (R u24 Z1187 24) 32),(R u32 (R u24 Z1187 24) 32)⟩,⟨(R u108 (R u100 Z2285 100) 108),Z5704,(R u108 (R u100 Z2285 100) 108),(R u108 (R u100 Z2285 100) 108)⟩,⟨Z3200,(R Z6538 u98 98),Z3200,Z3200⟩⟩,⟨⟨(R Z591 u44 44),(R Z4362 u87 87),(R (R Z7578 u94 94) u98 98),(R Z591 u44 44)⟩,⟨Z1324,Z5187,Z1324,Z1324⟩,⟨(R (R Z2475 u40 40) u44 44),(R (R Z6018 u68 68) u116 116),(R (R Z2475 u40 40) u44 44),(R (R Z2475 u40 40) u44 44)⟩,⟨Z3370,(R (R Z6738 u68 68) u98 98),Z3370,Z3370⟩⟩,⟨⟨(R u79 Z750 79),(R Z4736 u87 87),(R Z7793 u99 99),(R u79 Z750 79)⟩,⟨Z1465,(R Z5322 u87 87),Z1465,Z1465⟩,⟨(R u118 (R u113 Z2732 113) 118),Z6146,(R u118 (R u113 Z2732 113) 118),(R u118 (R u113 Z2732 113) 118)⟩,⟨Z3645,Z6916,Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u65 Z232 65),Z3984,(R Z7122 u94 94),(R u65 Z232 65)⟩,⟨Z986,Z4893,Z986,Z986⟩,⟨(R u104 (R u100 Z2062 100) 104),(R Z5503 u87 87),(R u104 (R u100 Z2062 100) 104),(R u104 (R u100 Z2062 100) 104)⟩,⟨(R u63 Z3037 63),Z6426,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u65 Z450 65),Z4232,(R Z7287 u116 116),(R u65 Z450 65)⟩,⟨Z1241,Z5059,Z1241,Z1241⟩,⟨Z2338,(R Z5816 u102 102),Z2338,Z2338⟩,⟨(R u63 Z3239 63),(R Z6572 u99 99),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R u79 Z648 79),Z4448,(R Z7639 u94 94),(R u79 Z648 79)⟩,⟨Z1369,(R Z5218 u87 87),Z1369,Z1369⟩,⟨(R u113 Z2525 113),Z6055,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3460,(R (R Z6768 u68 68) u94 94),Z3460,Z3460⟩⟩,⟨⟨(R u15 Z767 15),Z4764,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z1506,Z5346,Z1506,Z1506⟩,⟨(R u118 (R Z2802 u102 102) 118),Z6188,(R u118 (R Z2802 u102 102) 118),(R u118 (R Z2802 u102 102) 118)⟩,⟨Z3710,(R Z6972 u98 98),Z3710,Z3710⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3769,Z7012,(R u65 Z29 65)⟩,⟨Z888,Z4793,Z888,Z888⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5394,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2912,Z6231,Z2912,Z2912⟩⟩,⟨⟨Z275,Z4056,Z7169,Z275⟩,⟨(R Z1070 u87 87),(R Z4922 u87 87),(R Z1070 u87 87),(R Z1070 u87 87)⟩,⟨(R Z2131 u106 106),Z5573,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u108 Z3100 108),Z6472,(R u108 Z3100 108),(R u108 Z3100 108)⟩⟩,⟨⟨(R Z507 u106 106),Z4284,Z7387,(R Z507 u106 106)⟩,⟨Z1289,(R Z5099 u87 87),Z1289,Z1289⟩,⟨(R u42 Z2360 42),(R Z5955 u68 68),(R u42 Z2360 42),(R u42 Z2360 42)⟩,⟨(R u63 Z3266 63),Z6658,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨Z706,(R Z4612 u102 102),(R (R (R Z7694 u94 94) u98 98) u116 116),Z706⟩,⟨Z1404,Z5254,Z1404,Z1404⟩,⟨(R u49 Z2550 49),(R Z6091 u116 116),(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3547,(R (R Z6840 u68 68) u98 98),Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3860,Z7053,(R u65 Z66 65)⟩,⟨Z934,Z4814,Z934,Z934⟩,⟨Z1874,(R Z5425 u87 87),Z1874,Z1874⟩,⟨(R u42 Z2968 42),(R Z6284 u116 116),(R u42 Z2968 42),(R u42 Z2968 42)⟩⟩,⟨⟨(R u15 Z320 15),Z4122,(R Z7216 u94 94),(R u15 Z320 15)⟩,⟨(R u118 Z1109 118),Z4950,(R u118 Z1109 118),(R u118 Z1109 118)⟩,⟨Z2189,Z5650,Z2189,Z2189⟩,⟨(R u127 Z3153 127),(R Z6510 u94 94),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u79 Z550 79),(R (R Z4334 u87 87) u102 102),(R Z7449 u98 98),(R u79 Z550 79)⟩,⟨Z1305,(R Z5159 u102 102),Z1305,Z1305⟩,⟨(R Z2398 u102 102),(R (R Z5991 u68 68) u98 98),(R Z2398 u102 102),(R Z2398 u102 102)⟩,⟨Z3319,(R Z6713 u68 68),Z3319,Z3319⟩⟩,⟨⟨(R u15 Z732 15),Z4704,(R Z7742 u98 98),(R u15 Z732 15)⟩,⟨Z1440,Z5302,Z1440,Z1440⟩,⟨Z2669,Z6124,Z2669,Z2669⟩,⟨Z3614,(R Z6891 u98 98),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R Z166 u36 36),Z3882,Z7106,(R Z166 u36 36)⟩,⟨Z974,Z4847,Z974,Z974⟩,⟨Z1942,(R Z5453 u87 87),Z1942,Z1942⟩,⟨(R Z3012 u106 106),(R Z6338 u116 116),(R Z3012 u106 106),(R Z3012 u106 106)⟩⟩,⟨⟨(R u1 Z414 1),Z4184,(R (R Z7245 u94 94) u116 116),(R u1 Z414 1)⟩,⟨(R u32 (R u24 Z1191 24) 32),Z4989,(R u32 (R u24 Z1191 24) 32),(R u32 (R u24 Z1191 24) 32)⟩,⟨Z2300,(R Z5802 u102 102),Z2300,Z2300⟩,⟨(R u118 Z3208 118),(R Z6547 u98 98),(R u118 Z3208 118),(R u118 Z3208 118)⟩⟩,⟨⟨(R u108 Z607 108),Z4372,(R (R Z7585 u94 94) u116 116),(R u108 Z607 108)⟩,⟨Z1334,Z5192,Z1334,Z1334⟩,⟨(R u108 (R u104 Z2491 104) 108),(R Z6028 u68 68),(R u108 (R u104 Z2491 104) 108),(R u108 (R u104 Z2491 104) 108)⟩,⟨Z3378,(R Z6747 u68 68),Z3378,Z3378⟩⟩,⟨⟨(R u79 Z754 79),Z4743,Z7814,(R u79 Z754 79)⟩,⟨Z1491,(R Z5326 u87 87),Z1491,Z1491⟩,⟨(R u113 Z2743 113),Z6156,(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3661,Z6933,Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u65 Z239 65),(R Z3992 u87 87),(R (R Z7128 u98 98) u99 99),(R u65 Z239 65)⟩,⟨Z990,Z4898,Z990,Z990⟩,⟨(R u104 Z2066 104),(R Z5507 u87 87),(R u104 Z2066 104),(R u104 Z2066 104)⟩,⟨(R u127 Z3051 127),Z6436,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u42 Z463 42),Z4240,(R Z7297 u98 98),(R u42 Z463 42)⟩,⟨Z1259,Z5069,Z1259,Z1259⟩,⟨Z2343,Z5830,Z2343,Z2343⟩,⟨(R u127 Z3249 127),(R Z6586 u99 99),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u79 Z659 79),Z4464,(R Z7644 u98 98),(R u79 Z659 79)⟩,⟨Z1377,Z5222,Z1377,Z1377⟩,⟨(R u113 Z2529 113),(R Z6062 u98 98),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3488,(R (R Z6783 u68 68) u98 98),Z3488,Z3488⟩⟩,⟨⟨(R u79 Z788 79),Z4768,(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z1510,Z5351,Z1510,Z1510⟩,⟨Z2806,(R Z6195 u98 98),Z2806,Z2806⟩,⟨Z3721,(R Z6979 u116 116),Z3721,Z3721⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3738,(R Z6986 u94 94),(R u1 Z18 1)⟩,⟨(R u49 (R u1 Z827 1) 49),(R Z4775 u102 102),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u32 Z1515 32),Z5361,(R u32 Z1515 32),(R u32 Z1515 32)⟩,⟨(R u63 Z2826 63),Z6203,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨Z256,Z4002,(R Z7136 u98 98),Z256⟩,⟨(R (R Z1020 u68 68) u116 116),Z4903,(R (R Z1020 u68 68) u116 116),(R (R Z1020 u68 68) u116 116)⟩,⟨(R u104 (R Z2080 u102 102) 104),Z5519,(R u104 (R Z2080 u102 102) 104),(R u104 (R Z2080 u102 102) 104)⟩,⟨(R u127 Z3063 127),(R Z6452 u94 94),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u42 Z478 42),(R Z4256 u87 87),Z7339,(R u42 Z478 42)⟩,⟨Z1267,Z5074,Z1267,Z1267⟩,⟨(R u42 Z2349 42),Z5857,(R u42 Z2349 42),(R u42 Z2349 42)⟩,⟨(R u127 Z3254 127),(R Z6599 u99 99),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z689,Z4500,(R Z7656 u99 99),Z689⟩,⟨Z1389,Z5232,Z1389,Z1389⟩,⟨(R u113 Z2534 113),(R Z6068 u99 99),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3496,(R (R Z6818 u68 68) u94 94),Z3496,Z3496⟩⟩⟩,⟨⟨⟨Z35,Z3799,(R Z7031 u116 116),Z35⟩,⟨Z904,(R Z4799 u87 87),Z904,Z904⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5411,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2940 113),(R Z6250 u94 94),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨Z287,Z4076,(R Z7185 u116 116),Z287⟩,⟨(R u24 Z1077 24),Z4933,(R u24 Z1077 24),(R u24 Z1077 24)⟩,⟨(R u42 Z2142 42),Z5584,(R u42 Z2142 42),(R u42 Z2142 42)⟩,⟨(R u108 Z3113 108),(R Z6483 u116 116),(R u108 Z3113 108),(R u108 Z3113 108)⟩⟩,⟨⟨Z512,Z4301,(R Z7423 u94 94),Z512⟩,⟨Z1294,Z5109,Z1294,Z1294⟩,⟨(R u42 Z2365 42),(R Z5962 u68 68),(R u42 Z2365 42),(R u42 Z2365 42)⟩,⟨(R u63 (R u32 Z3271 32) 63),(R Z6664 u116 116),(R u63 (R u32 Z3271 32) 63),(R u63 (R u32 Z3271 32) 63)⟩⟩,⟨⟨(R Z718 u94 94),Z4636,(R Z7706 u94 94),(R Z718 u94 94)⟩,⟨(R u32 Z1411 32),(R Z5280 u102 102),(R u32 Z1411 32),(R u32 Z1411 32)⟩,⟨Z2594,Z6102,Z2594,Z2594⟩,⟨Z3561,(R (R Z6852 u68 68) u99 99),Z3561,Z3561⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3866,Z7067,(R u1 Z91 1)⟩,⟨Z953,Z4823,Z953,Z953⟩,⟨Z1897,(R Z5430 u87 87),Z1897,Z1897⟩,⟨(R u42 Z2981 42),(R Z6306 u94 94),(R u42 Z2981 42),(R u42 Z2981 42)⟩⟩,⟨⟨(R u79 Z344 79),(R Z4132 u87 87),(R Z7227 u94 94),(R u79 Z344 79)⟩,⟨(R u24 Z1132 24),(R Z4962 u87 87),(R u24 Z1132 24),(R u24 Z1132 24)⟩,⟨(R u108 Z2225 108),(R Z5679 u102 102),(R u108 Z2225 108),(R u108 Z2225 108)⟩,⟨(R u127 Z3165 127),(R (R Z6522 u94 94) u116 116),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨Z562,(R Z4348 u87 87),(R Z7465 u116 116),Z562⟩,⟨Z1312,(R Z5164 u102 102),Z1312,Z1312⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z6000 u68 68),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3328,(R (R Z6721 u68 68) u98 98),Z3328,Z3328⟩⟩,⟨⟨(R u79 Z743 79),Z4720,(R (R Z7756 u98 98) u116 116),(R u79 Z743 79)⟩,⟨(R Z1446 u96 96),Z5310,(R Z1446 u96 96),(R Z1446 u96 96)⟩,⟨Z2700,(R Z6132 u98 98),Z2700,Z2700⟩,⟨Z3620,Z6902,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u1 Z211 1),Z3950,Z7112,(R u1 Z211 1)⟩,⟨Z979,(R Z4873 u102 102),Z979,Z979⟩,⟨(R Z2001 u40 40),(R (R Z5479 u87 87) u102 102),(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R Z3017 u106 106),(R Z6406 u94 94),(R Z3017 u106 106),(R Z3017 u106 106)⟩⟩,⟨⟨(R u65 Z434 65),Z4200,(R (R Z7254 u98 98) u116 116),(R u65 Z434 65)⟩,⟨(R u24 Z1198 24),(R Z5026 u102 102),(R u24 Z1198 24),(R u24 Z1198 24)⟩,⟨Z2318,(R Z5808 u102 102),Z2318,Z2318⟩,⟨(R u118 Z3217 118),(R (R Z6558 u98 98) u116 116),(R u118 Z3217 118),(R u118 Z3217 118)⟩⟩,⟨⟨(R u15 Z622 15),Z4404,Z7608,(R u15 Z622 15)⟩,⟨(R Z1339 u94 94),Z5205,(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨(R u49 Z2510 49),Z6035,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3432,(R (R Z6753 u68 68) u94 94),Z3432,Z3432⟩⟩,⟨⟨(R u15 Z760 15),Z4751,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R Z1496 u94 94),Z5334,(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R u118 Z2788 118),Z6168,(R u118 Z2788 118),(R u118 Z2788 118)⟩,⟨Z3682,Z6942,Z3682,Z3682⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3760,(R Z6993 u98 98),(R u65 Z22 65)⟩,⟨(R u113 (R u65 Z853 65) 113),Z4782,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5386 u102 102),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u127 Z2849 127),Z6212,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨Z263,Z4032,Z7146,Z263⟩,⟨Z1038,Z4908,Z1038,Z1038⟩,⟨(R u42 Z2087 42),Z5531,(R u42 Z2087 42),(R u42 Z2087 42)⟩,⟨Z3082,(R Z6458 u99 99),Z3082,Z3082⟩⟩,⟨⟨Z488,Z4262,(R Z7349 u94 94),Z488⟩,⟨Z1277,Z5085,Z1277,Z1277⟩,⟨(R u42 Z2353 42),Z5868,(R u42 Z2353 42),(R u42 Z2353 42)⟩,⟨(R u127 Z3258 127),Z6614,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨Z693,Z4512,Z7674,Z693⟩,⟨Z1394,Z5241,Z1394,Z1394⟩,⟨(R u113 Z2538 113),Z6078,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3505,(R Z6825 u68 68),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3829,Z7041,(R u1 Z39 1)⟩,⟨Z911,(R Z4807 u87 87),Z911,Z911⟩,⟨Z1782,Z5415,Z1782,Z1782⟩,⟨(R u113 Z2952 113),(R Z6258 u99 99),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R Z296 u102 102),Z4098,(R Z7193 u99 99),(R Z296 u102 102)⟩,⟨Z1082,(R Z4937 u87 87),Z1082,Z1082⟩,⟨(R u42 Z2146 42),(R Z5622 u102 102),(R u42 Z2146 42),(R u42 Z2146 42)⟩,⟨(R u63 Z3127 63),(R (R Z6495 u94 94) u98 98),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u15 Z519 15),Z4308,(R Z7431 u116 116),(R u15 Z519 15)⟩,⟨Z1298,Z5124,Z1298,Z1298⟩,⟨Z2377,(R Z5978 u68 68),Z2377,Z2377⟩,⟨(R u127 Z3291 127),(R Z6691 u116 116),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R Z722 u94 94),Z4676,(R (R Z7720 u94 94) u116 116),(R Z722 u94 94)⟩,⟨Z1423,(R Z5284 u102 102),Z1423,Z1423⟩,⟨(R u49 Z2608 49),Z6110,(R u49 Z2608 49),(R u49 Z2608 49)⟩,⟨Z3578,(R Z6873 u68 68),Z3578,Z3578⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3874,Z7078,(R u65 Z128 65)⟩,⟨(R Z966 u87 87),Z4834,(R Z966 u87 87),(R Z966 u87 87)⟩,⟨(R Z1919 u102 102),(R Z5440 u87 87),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨Z2992,(R Z6312 u98 98),Z2992,Z2992⟩⟩,⟨⟨(R u24 Z365 24),Z4144,(R Z7235 u116 116),(R u24 Z365 24)⟩,⟨(R u32 (R u24 Z1184 24) 32),Z4966,(R u32 (R u24 Z1184 24) 32),(R u32 (R u24 Z1184 24) 32)⟩,⟨(R u108 (R u100 Z2276 100) 108),Z5698,(R u108 (R u100 Z2276 100) 108),(R u108 (R u100 Z2276 100) 108)⟩,⟨Z3196,(R (R Z6534 u98 98) u99 99),Z3196,Z3196⟩⟩,⟨⟨(R Z588 u44 44),(R Z4356 u87 87),(R Z7567 u94 94),(R Z588 u44 44)⟩,⟨Z1318,Z5180,Z1318,Z1318⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z6014 u68 68),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3355,(R Z6735 u68 68),Z3355,Z3355⟩⟩,⟨⟨(R u79 Z747 79),Z4733,(R (R Z7767 u98 98) u116 116),(R u79 Z747 79)⟩,⟨Z1455,(R Z5314 u87 87),Z1455,Z1455⟩,⟨(R Z2724 u54 54),Z6138,(R Z2724 u54 54),(R Z2724 u54 54)⟩,⟨Z3641,Z6909,Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3978,(R (R Z7118 u94 94) u98 98),(R u65 Z225 65)⟩,⟨(R u24 Z983 24),Z4879,(R u24 Z983 24),(R u24 Z983 24)⟩,⟨(R u104 Z2013 104),(R Z5499 u87 87),(R u104 Z2013 104),(R u104 Z2013 104)⟩,⟨(R u63 Z3024 63),(R Z6412 u98 98),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4220 u102 102),Z7268,(R u65 Z446 65)⟩,⟨(R u24 Z1205 24),Z5051,(R u24 Z1205 24),(R u24 Z1205 24)⟩,⟨Z2328,(R Z5813 u102 102),Z2328,Z2328⟩,⟨(R u63 Z3233 63),(R Z6567 u98 98),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u79 Z645 79),Z4424,(R (R Z7633 u94 94) u98 98),(R u79 Z645 79)⟩,⟨Z1355,(R Z5210 u87 87),Z1355,Z1355⟩,⟨(R u49 Z2515 49),Z6043,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3452,(R (R Z6761 u68 68) u116 116),Z3452,Z3452⟩⟩,⟨⟨(R u32 (R u15 Z764 15) 32),Z4755,(R u32 (R u15 Z764 15) 32),(R u32 (R u15 Z764 15) 32)⟩,⟨(R u32 Z1502 32),Z5339,(R u32 Z1502 32),(R u32 Z1502 32)⟩,⟨(R u118 Z2797 118),Z6184,(R u118 Z2797 118),(R u118 Z2797 118)⟩,⟨Z3699,Z6967,Z3699,Z3699⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3764,(R Z7000 u98 98),(R u65 Z26 65)⟩,⟨Z885,Z4786,Z885,Z885⟩,⟨(R u32 (R u24 Z1621 24) 32),Z5391,(R u32 (R u24 Z1621 24) 32),(R u32 (R u24 Z1621 24) 32)⟩,⟨(R (R Z2880 u40 40) u54 54),(R Z6222 u116 116),(R (R Z2880 u40 40) u54 54),(R (R Z2880 u40 40) u54 54)⟩⟩,⟨⟨Z270,Z4044,(R Z7160 u116 116),Z270⟩,⟨Z1046,Z4919,Z1046,Z1046⟩,⟨Z2125,(R Z5556 u102 102),Z2125,Z2125⟩,⟨(R Z3095 u44 44),Z6464,(R Z3095 u44 44),(R Z3095 u44 44)⟩⟩,⟨⟨Z499,(R Z4278 u102 102),(R (R Z7359 u98 98) u116 116),Z499⟩,⟨Z1286,(R Z5090 u87 87),Z1286,Z1286⟩,⟨Z2357,(R Z5919 u99 99),Z2357,Z2357⟩,⟨(R u127 Z3263 127),Z6626,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨Z697,(R Z4606 u102 102),(R Z7686 u116 116),Z697⟩,⟨(R u32 Z1399 32),Z5246,(R u32 Z1399 32),(R u32 Z1399 32)⟩,⟨(R u49 Z2544 49),Z6087,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3521,(R (R Z6835 u68 68) u94 94),Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3854,Z7047,(R u1 Z43 1)⟩,⟨Z915,(R Z4811 u87 87),Z915,Z915⟩,⟨(R Z1789 u36 36),(R Z5419 u87 87),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u113 Z2958 113),Z6272,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨Z300,Z4112,(R Z7199 u116 116),Z300⟩,⟨(R u24 Z1090 24),(R Z4943 u102 102),(R u24 Z1090 24),(R u24 Z1090 24)⟩,⟨(R u42 Z2156 42),Z5643,(R u42 Z2156 42),(R u42 Z2156 42)⟩,⟨Z3149,(R Z6502 u94 94),Z3149,Z3149⟩⟩,⟨⟨(R u79 Z539 79),(R Z4320 u87 87),(R Z7440 u94 94),(R u79 Z539 79)⟩,⟨Z1302,Z5135,Z1302,Z1302⟩,⟨(R (R Z2395 u102 102) u106 106),(R (R Z5986 u68 68) u94 94),(R (R Z2395 u102 102) u106 106),(R (R Z2395 u102 102) u106 106)⟩,⟨(R Z3316 u96 96),(R Z6706 u116 116),(R Z3316 u96 96),(R Z3316 u96 96)⟩⟩,⟨⟨(R u15 Z728 15),Z4692,(R (R Z7733 u98 98) u99 99),(R u15 Z728 15)⟩,⟨Z1430,Z5299,Z1430,Z1430⟩,⟨(R (R Z2645 u99 99) u116 116),Z6120,(R (R Z2645 u99 99) u116 116),(R (R Z2645 u99 99) u116 116)⟩,⟨Z3596,Z6886,Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3879,(R Z7097 u98 98),(R Z163 u36 36)⟩,⟨(R u24 Z971 24),(R Z4840 u102 102),(R u24 Z971 24),(R u24 Z971 24)⟩,⟨Z1929,(R Z5448 u87 87),Z1929,Z1929⟩,⟨Z3004,Z6326,Z3004,Z3004⟩⟩,⟨⟨Z406,Z4176,(R Z7240 u94 94),Z406⟩,⟨(R u24 Z1188 24),Z4977,(R u24 Z1188 24),(R u24 Z1188 24)⟩,⟨(R u108 (R u100 Z2286 100) 108),Z5707,(R u108 (R u100 Z2286 100) 108),(R u108 (R u100 Z2286 100) 108)⟩,⟨(R Z3201 u54 54),(R Z6539 u98 98),(R Z3201 u54 54),(R Z3201 u54 54)⟩⟩,⟨⟨(R u108 Z595 108),(R Z4364 u87 87),(R Z7580 u94 94),(R u108 Z595 108)⟩,⟨Z1328,Z5188,Z1328,Z1328⟩,⟨(R Z2477 u44 44),(R (R Z6019 u68 68) u116 116),(R Z2477 u44 44),(R Z2477 u44 44)⟩,⟨Z3372,(R Z6742 u68 68),Z3372,Z3372⟩⟩,⟨⟨(R u79 Z751 79),Z4737,Z7804,(R u79 Z751 79)⟩,⟨(R Z1470 u31 31),(R Z5323 u87 87),(R Z1470 u31 31),(R Z1470 u31 31)⟩,⟨(R u118 (R u113 Z2733 113) 118),Z6148,(R u118 (R u113 Z2733 113) 118),(R u118 (R u113 Z2733 113) 118)⟩,⟨Z3647,Z6917,Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3986,(R Z7124 u94 94),(R u65 Z233 65)⟩,⟨(R u24 Z987 24),Z4894,(R u24 Z987 24),(R u24 Z987 24)⟩,⟨(R u104 (R u100 Z2063 100) 104),(R Z5504 u87 87),(R u104 (R u100 Z2063 100) 104),(R u104 (R u100 Z2063 100) 104)⟩,⟨(R u127 Z3045 127),Z6428,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u65 Z452 65),Z4234,Z7289,(R u65 Z452 65)⟩,⟨Z1242,Z5060,Z1242,Z1242⟩,⟨Z2339,Z5823,Z2339,Z2339⟩,⟨(R u63 Z3241 63),(R Z6578 u99 99),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u79 Z656 79),Z4452,(R (R Z7640 u94 94) u116 116),(R u79 Z656 79)⟩,⟨Z1371,(R Z5219 u87 87),Z1371,Z1371⟩,⟨(R u113 Z2526 113),Z6056,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3463,(R (R Z6776 u68 68) u116 116),Z3463,Z3463⟩⟩,⟨⟨(R u32 (R u15 Z768 15) 32),Z4765,(R u32 (R u15 Z768 15) 32),(R u32 (R u15 Z768 15) 32)⟩,⟨Z1507,Z5348,Z1507,Z1507⟩,⟨(R u118 (R Z2803 u102 102) 118),(R Z6190 u94 94),(R u118 (R Z2803 u102 102) 118),(R u118 (R Z2803 u102 102) 118)⟩,⟨Z3716,Z6974,Z3716,Z3716⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3773,(R Z7013 u116 116),(R u65 Z30 65)⟩,⟨Z889,Z4795,Z889,Z889⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5404,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2920 49),Z6232,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨Z276,Z4058,(R Z7171 u116 116),Z276⟩,⟨(R Z1071 u87 87),Z4923,(R Z1071 u87 87),(R Z1071 u87 87)⟩,⟨(R Z2133 u106 106),Z5577,(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨Z3101,Z6478,Z3101,Z3101⟩⟩,⟨⟨(R Z508 u106 106),Z4294,Z7394,(R Z508 u106 106)⟩,⟨Z1290,(R Z5101 u87 87),Z1290,Z1290⟩,⟨(R u42 Z2361 42),(R Z5956 u68 68),(R u42 Z2361 42),(R u42 Z2361 42)⟩,⟨(R u63 Z3267 63),Z6659,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨Z708,(R Z4616 u102 102),(R (R Z7696 u94 94) u98 98),Z708⟩,⟨(R u32 Z1405 32),Z5255,(R u32 Z1405 32),(R u32 Z1405 32)⟩,⟨(R u49 Z2551 49),(R Z6092 u116 116),(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3553,(R (R Z6842 u68 68) u98 98),Z3553,Z3553⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3861,(R Z7057 u94 94),(R u65 Z67 65)⟩,⟨Z940,(R Z4817 u102 102),Z940,Z940⟩,⟨Z1875,(R Z5426 u87 87),Z1875,Z1875⟩,⟨(R u42 Z2971 42),Z6290,(R u42 Z2971 42),(R u42 Z2971 42)⟩⟩,⟨⟨(R u79 Z328 79),Z4124,(R Z7217 u98 98),(R u79 Z328 79)⟩,⟨(R u118 Z1112 118),Z4951,(R u118 Z1112 118),(R u118 Z1112 118)⟩,⟨(R Z2212 u44 44),Z5652,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u127 Z3154 127),(R Z6511 u94 94),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u79 Z551 79),(R (R Z4336 u87 87) u102 102),(R (R Z7450 u98 98) u116 116),(R u79 Z551 79)⟩,⟨Z1306,(R Z5160 u102 102),Z1306,Z1306⟩,⟨(R (R Z2399 u102 102) u106 106),(R (R Z5992 u68 68) u98 98),(R (R Z2399 u102 102) u106 106),(R (R Z2399 u102 102) u106 106)⟩,⟨Z3320,(R Z6714 u68 68),Z3320,Z3320⟩⟩,⟨⟨(R u15 Z734 15),Z4708,(R Z7744 u98 98),(R u15 Z734 15)⟩,⟨(R Z1441 u96 96),Z5303,(R Z1441 u96 96),(R Z1441 u96 96)⟩,⟨(R Z2670 u36 36),(R Z6126 u94 94),(R Z2670 u36 36),(R Z2670 u36 36)⟩,⟨Z3615,Z6895,Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R Z167 u36 36),Z3885,(R Z7107 u94 94),(R Z167 u36 36)⟩,⟨(R u24 Z975 24),Z4848,(R u24 Z975 24),(R u24 Z975 24)⟩,⟨(R Z1946 u40 40),(R (R Z5475 u87 87) u102 102),(R Z1946 u40 40),(R Z1946 u40 40)⟩,⟨Z3013,Z6346,Z3013,Z3013⟩⟩,⟨⟨(R u1 Z415 1),Z4188,(R Z7247 u94 94),(R u1 Z415 1)⟩,⟨(R u24 Z1192 24),Z4990,(R u24 Z1192 24),(R u24 Z1192 24)⟩,⟨Z2312,(R Z5803 u102 102),Z2312,Z2312⟩,⟨Z3209,(R Z6548 u98 98),Z3209,Z3209⟩⟩,⟨⟨(R u108 Z610 108),Z4376,(R Z7587 u94 94),(R u108 Z610 108)⟩,⟨(R Z1335 u94 94),(R Z5193 u87 87),(R Z1335 u94 94),(R Z1335 u94 94)⟩,⟨(R u104 Z2494 104),Z6030,(R u104 Z2494 104),(R u104 Z2494 104)⟩,⟨Z3380,(R Z6748 u68 68),Z3380,Z3380⟩⟩,⟨⟨(R u79 Z755 79),Z4747,(R Z7837 u116 116),(R u79 Z755 79)⟩,⟨Z1492,Z5327,Z1492,Z1492⟩,⟨(R u113 Z2744 113),(R Z6158 u116 116),(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3663,Z6934,Z3663,Z3663⟩⟩⟩,⟨⟨⟨Z244,Z3993,(R Z7129 u98 98),Z244⟩,⟨Z998,Z4899,Z998,Z998⟩,⟨(R u104 (R u100 Z2073 100) 104),Z5509,(R u104 (R u100 Z2073 100) 104),(R u104 (R u100 Z2073 100) 104)⟩,⟨(R u127 Z3056 127),(R Z6438 u116 116),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u42 Z469 42),Z4244,Z7306,(R u42 Z469 42)⟩,⟨Z1260,Z5070,Z1260,Z1260⟩,⟨Z2344,Z5831,Z2344,Z2344⟩,⟨(R u127 Z3250 127),(R Z6587 u99 99),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u79 Z660 79),Z4468,(R Z7646 u98 98),(R u79 Z660 79)⟩,⟨Z1381,Z5223,Z1381,Z1381⟩,⟨(R u113 Z2530 113),(R Z6063 u98 98),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3489,(R Z6785 u68 68),Z3489,Z3489⟩⟩,⟨⟨(R u79 Z789 79),(R Z4769 u87 87),(R u79 Z789 79),(R u79 Z789 79)⟩,⟨(R u32 Z1511 32),(R Z5354 u102 102),(R u32 Z1511 32),(R u32 Z1511 32)⟩,⟨(R u63 Z2808 63),(R Z6196 u98 98),(R u63 Z2808 63),(R u63 Z2808 63)⟩,⟨Z3722,Z6981,Z3722,Z3722⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35755 ok35755)
