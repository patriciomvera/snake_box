import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H4_R1_H1_R1_H4_R1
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
private def s32653 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3457357) (lf 9002983996548232970314) (lf 57349)) (node (lf 3557138437) (lf 9150287701274697891856) (lf 3557138437) (lf 3557138437)) (node (lf 1044953874296258756) (lf 963882483865796684) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 15772246187) (lf 7969903243938975268876) (lf 15772246187) (lf 15772246187))) (node (node (lf 1155085) (lf 107212047745040) (lf 1155085) (lf 1155085)) (node (lf 1466419) (lf 7084360458003596869660) (lf 1466419) (lf 1466419)) (node (lf 7583965201) (lf 1004421473555382284) (lf 7583965201) (lf 7583965201)) (node (lf 8121147479) (lf 990873288056635412) (lf 8121147479) (lf 8121147479))) (node (node (lf 14161240211) (lf 117660831105068) (lf 14161240211) (lf 14161240211)) (node (lf 4362543159) (lf 864793387331960876) (lf 4362543159) (lf 4362543159)) (node (lf 16711885001) (lf 1004410480989077554) (lf 16711885001) (lf 16711885001)) (node (lf 2056381) (lf 7969840210036866383914) (lf 2056381) (lf 2056381))) (node (node (lf 33537319477261) (lf 981891933633462330) (lf 33537319477261) (lf 33537319477261)) (node (lf 516143) (lf 864790090139303988) (lf 516143) (lf 516143)) (node (lf 1892515) (lf 127558314950736) (lf 1892515) (lf 1892515)) (node (lf 3522833) (lf 1098979471933440056) (lf 3522833) (lf 3522833)))) (node (node (node (lf 1597579) (lf 3359067) (lf 8560280160873489334360) (lf 1597579)) (node (lf 860199) (lf 7896017190651223769104) (lf 860199) (lf 860199)) (node (lf 8634058124478159274122) (lf 1117024662405972080) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16175194287) (lf 6789149498030877360148) (lf 16175194287) (lf 16175194287))) (node (node (lf 702640716170477700) (lf 107212048072720) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 4094074931) (lf 8043645193033766928412) (lf 4094074931) (lf 4094074931)) (node (lf 8929206034056095482002) (lf 972882532805312532) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 70926621122665) (lf 765703201487142950) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 12147925125) (lf 927848737299611694) (lf 12147925125) (lf 12147925125)) (node (lf 16711688377) (lf 136352864600108) (lf 16711688377) (lf 16711688377)) (node (lf 138003407855771) (lf 1004418177973239864) (lf 138003407855771) (lf 138003407855771)) (node (lf 1007727) (lf 8560118010396182773810) (lf 1007727) (lf 1007727))) (node (node (lf 103914386137229) (lf 1080971125838446656) (lf 103914386137229) (lf 103914386137229)) (node (lf 9445602264933595545760) (lf 9150503893848021368884) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 15638241477) (lf 1099005865245966440) (lf 15638241477) (lf 15638241477)) (node (lf 3309861) (lf 8117450201319434911804) (lf 3309861) (lf 3309861)))) (node (node (node (lf 1105927) (lf 3211625) (lf 1105927) (lf 1105927)) (node (lf 8633913991695749628042) (lf 7896125277042280857616) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 13758980293) (lf 1080977167783460942) (lf 13758980293) (lf 13758980293)) (node (lf 16175194345) (lf 8560090972305744085012) (lf 16175194345) (lf 16175194345))) (node (node (lf 11745222795) (lf 878307490923020316) (lf 11745222795) (lf 11745222795)) (node (lf 134702859460787) (lf 7896134290838605381660) (lf 134702859460787) (lf 134702859460787)) (node (lf 64327403610133) (lf 891817740720455718) (lf 64327403610133) (lf 64327403610133)) (node (lf 141303956283625) (lf 846767994779959334) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 12416376981) (lf 963877534721294388) (lf 12416376981) (lf 12416376981)) (node (lf 9224227824150620029098) (lf 981902372551442476) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 6241755165) (lf 1044957721713770556) (lf 6241755165) (lf 6241755165)) (node (lf 1958079) (lf 7969939293626715226162) (lf 1958079) (lf 1958079))) (node (node (lf 1319067) (lf 981896882039767116) (lf 1319067) (lf 1319067)) (node (lf 112713432342661) (lf 9150449851752004452406) (lf 112713432342661) (lf 112713432342661)) (node (lf 15503777959) (lf 7969741114352389636108) (lf 15503777959) (lf 15503777959)) (node (lf 3359031) (lf 8560280145480326545468) (lf 3359031) (lf 3359031)))) (node (node (node (lf 1646737) (lf 3473785) (lf 1646737) (lf 1646737)) (node (lf 11745419407) (lf 810733698323677212) (lf 11745419407) (lf 11745419407)) (node (lf 12322920481182758518798) (lf 1004384090159480844) (lf 12322920481182758518798) (lf 12322920481182758518798)) (node (lf 16846315699) (lf 7748479269057321205780) (lf 16846315699) (lf 16846315699))) (node (node (lf 10805715085) (lf 107214463729708) (lf 10805715085) (lf 10805715085)) (node (lf 101717107957927) (lf 837768490630152236) (lf 101717107957927) (lf 101717107957927)) (node (lf 119311441748119) (lf 1004400584847409194) (lf 119311441748119) (lf 119311441748119)) (node (lf 8255332443) (lf 8117540261217354580006) (lf 8255332443) (lf 8255332443))) (node (node (lf 1269787) (lf 1080971125167358006) (lf 1269787) (lf 1269787)) (node (lf 11658617006051033448476) (lf 927837186387722286) (lf 11658617006051033448476) (lf 11658617006051033448476)) (node (lf 1585337443484827680) (lf 1004423676470984774) (lf 1585337443484827680) (lf 1585337443484827680)) (node (lf 3162371) (lf 7748515317645549535288) (lf 3162371) (lf 3162371))) (node (node (lf 4362346525) (lf 136352529055828) (lf 4362346525) (lf 4362346525)) (node (lf 118211393151111) (lf 109963645714490) (lf 118211393151111) (lf 118211393151111)) (node (lf 1117024664621465800) (lf 7969822179145682452492) (lf 1117024664621465800) (lf 1117024664621465800)) (node (lf 3547567) (lf 8117540277710028996676) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 9518817189505810874372) (lf 3490127) (lf 1098993765584617552) (lf 9518817189505810874372)) (node (lf 3691372583) (lf 927820693310373904) (lf 3691372583) (lf 3691372583)) (node (lf 58829979623499) (lf 113263120121934) (lf 58829979623499) (lf 58829979623499)) (node (lf 1974501) (lf 990868890010124300) (lf 1974501) (lf 1974501))) (node (node (lf 42333143965709) (lf 878300893047848976) (lf 42333143965709) (lf 42333143965709)) (node (lf 11289920815357093109778) (lf 9150395794262824747036) (lf 11289920815357093109778) (lf 11289920815357093109778)) (node (lf 63227757764691) (lf 1099000914021089292) (lf 63227757764691) (lf 63227757764691)) (node (lf 16712130791) (lf 8117513229723985657876) (lf 16712130791) (lf 16712130791))) (node (node (lf 46731190509587) (lf 131954482479148) (lf 46731190509587) (lf 46731190509587)) (node (lf 66524816023605) (lf 1080966172666970156) (lf 66524816023605) (lf 66524816023605)) (node (lf 67626206978123) (lf 1004418177570586674) (lf 67626206978123) (lf 67626206978123)) (node (lf 2105565) (lf 7969876238833885413418) (lf 2105565) (lf 2105565))) (node (node (lf 51131384569869) (lf 1116999922454822970) (lf 51131384569869) (lf 51131384569869)) (node (lf 1564847) (lf 918844287226576948) (lf 1564847) (lf 1564847)) (node (lf 1990851) (lf 1004423677276291154) (lf 1990851) (lf 1990851)) (node (lf 3326229) (lf 9002956965054864048184) (lf 3326229) (lf 3326229)))) (node (node (node (lf 1409392645) (lf 3244381) (lf 1409392645) (lf 1409392645)) (node (lf 32438747504683) (lf 837748701165731856) (lf 32438747504683) (lf 32438747504683)) (node (lf 44535388921869) (lf 8855365009061525962828) (lf 44535388921869) (lf 44535388921869)) (node (lf 16040911023) (lf 7748380189865518874644) (lf 16040911023) (lf 16040911023))) (node (node (lf 918820095354028164) (lf 1116999919636250640) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 4094107701) (lf 927851484870721564) (lf 4094107701) (lf 4094107701)) (node (lf 48933972369429) (lf 1098983322371915796) (lf 48933972369429) (lf 48933972369429)) (node (lf 70926621024345) (lf 9002776811174164250662) (lf 70926621024345) (lf 70926621024345))) (node (node (lf 5838659591) (lf 981891932828155950) (lf 5838659591) (lf 5838659591)) (node (lf 67623924949035) (lf 981896874993221676) (lf 67623924949035) (lf 67623924949035)) (node (lf 9224371956933029675162) (lf 1044940129259290680) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 2105591) (lf 7969840214434912895026) (lf 2105591) (lf 2105591))) (node (node (lf 6936696433977169445004) (lf 113263120769102) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 614467) (lf 8855364995867386429492) (lf 614467) (lf 614467)) (node (lf 1892455) (lf 6936642381429482881036) (lf 1892455) (lf 1892455)) (node (lf 3162411) (lf 8117477222917199183932) (lf 3162411) (lf 3162411)))) (node (node (node (lf 1237127) (lf 3482023) (lf 1237127) (lf 1237127)) (node (lf 4094009357) (lf 7896134284241535614992) (lf 4094009357) (lf 4094009357)) (node (lf 13758980237) (lf 9150548944137946316878) (lf 13758980237) (lf 13758980237)) (node (lf 1990771) (lf 7305739396888977145876) (lf 1990771) (lf 1990771))) (node (node (lf 13892968591) (lf 927831143905607708) (lf 13892968591) (lf 13892968591)) (node (lf 134702591025301) (lf 981870486714220572) (lf 134702591025301) (lf 134702591025301)) (node (lf 64327135043605) (lf 105014501179430) (lf 64327135043605) (lf 64327135043605)) (node (lf 136905641238713) (lf 8560136018197622521894) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 14564139159) (lf 1116991674574110772) (lf 14564139159) (lf 14564139159)) (node (lf 1548349) (lf 1117024657037197356) (lf 1548349) (lf 1548349)) (node (lf 14832853149) (lf 122608700489796) (lf 14832853149) (lf 14832853149)) (node (lf 8658034801) (lf 9002983983354093436978) (lf 8658034801) (lf 8658034801))) (node (node (lf 1826977) (lf 113262784577614) (lf 1826977) (lf 1826977)) (node (lf 1026932878448541828) (lf 1117002670965456950) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 7584161893) (lf 765688907835981836) (lf 7584161893) (lf 7584161893)) (node (lf 3359035) (lf 909834882237677636) (lf 3359035) (lf 3359035)))) (node (node (node (lf 5033271307) (lf 3219847) (lf 5033271307) (lf 5033271307)) (node (lf 131403384971407) (lf 109961632120860) (lf 131403384971407) (lf 131403384971407)) (node (lf 1071978770998050958) (lf 1004396184787566604) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 66528305913909) (lf 9002857866071852417044) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 3422724115) (lf 105564055535660) (lf 3422724115) (lf 3422724115)) (node (lf 135802102669479) (lf 927840484519739436) (lf 135802102669479) (lf 135802102669479)) (node (lf 9076798002144061571222) (lf 1004411579963850794) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 2056427) (lf 9003056034351061729318) (lf 2056427) (lf 2056427))) (node (node (lf 10537361555) (lf 878307492936286266) (lf 10537361555) (lf 10537361555)) (node (lf 103916399665309) (lf 6863008549512073887796) (lf 103916399665309) (lf 103916399665309)) (node (lf 942183) (lf 122609103142986) (lf 942183) (lf 942183)) (node (lf 3285391) (lf 9002893914660080746552) (lf 3285391) (lf 3285391))) (node (node (lf 532513) (lf 1080983768276009050) (lf 532513) (lf 532513)) (node (lf 8486430125394151096454) (lf 918844288031883328) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 7449960491) (lf 846753701128798220) (lf 7449960491) (lf 7449960491)) (node (lf 3260741) (lf 9003056050843736145988) (lf 3260741) (lf 3260741))))) (node (node (node (node (lf 1335429) (lf 3277139) (lf 1044956066809086032) (lf 1335429)) (node (lf 127005875364007) (lf 783705505637187600) (lf 127005875364007) (lf 127005875364007)) (node (lf 99740291233316286277107722) (lf 1117005970708299854) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 131957100675276) (lf 8117513225325939146764) (lf 131957100675276) (lf 131957100675276))) (node (node (lf 81000833945388945089052676) (lf 864780748316999696) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 6863008549520194945170) (lf 900822190524940316) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 50033618214931) (lf 1004400583371014164) (lf 50033618214931) (lf 50033618214931)) (node (lf 16577880247) (lf 8560262109091584475156) (lf 16577880247) (lf 16577880247))) (node (node (lf 10182981059645553156114) (lf 878301994572759086) (lf 10182981059645553156114) (lf 10182981059645553156114)) (node (lf 12416639157) (lf 981890277923356716) (lf 12416639157) (lf 12416639157)) (node (lf 12765561280206010400794) (lf 1044957721042681906) (lf 12765561280206010400794) (lf 12765561280206010400794)) (node (lf 2007229) (lf 8117513241818613563434) (lf 2007229) (lf 2007229))) (node (node (lf 86322065875085) (lf 918841539252813888) (lf 86322065875085) (lf 86322065875085)) (node (lf 96718788228421268288241696) (lf 981894682009878580) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 7852597349) (lf 990910678095855704) (lf 7852597349) (lf 7852597349)) (node (lf 3490077) (lf 8560280143281303289912) (lf 3490077) (lf 3490077)))) (node (node (node (lf 4630683653) (lf 3440993) (lf 4630683653) (lf 4630683653)) (node (lf 102816082649227) (lf 918844284810657808) (lf 102816082649227) (lf 102816082649227)) (node (lf 51132727140421) (lf 1080976068271833164) (lf 51132727140421) (lf 51132727140421)) (node (lf 13577380161132323209296) (lf 6936741465019331723284) (lf 13577380161132323209296) (lf 13577380161132323209296))) (node (node (lf 5301739535) (lf 878297595318222876) (lf 5301739535) (lf 5301739535)) (node (lf 4094074901) (lf 1117002669220626460) (lf 4094074901) (lf 4094074901)) (node (lf 64327135158341) (lf 860285396503117862) (lf 64327135158341) (lf 64327135158341)) (node (lf 113643749955258445950812216) (lf 6936804525309719674918) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 1499287) (lf 837768497676632116) (lf 1499287) (lf 1499287)) (node (lf 103916399648923) (lf 963883575726948396) (lf 103916399648923) (lf 103916399648923)) (node (lf 6241869909) (lf 1004410481660166204) (lf 6241869909) (lf 6241869909)) (node (lf 2056439) (lf 9002893911361545863218) (lf 2056439) (lf 2056439))) (node (node (lf 8117414155484147122316) (lf 117661167542358) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 1663171) (lf 1080962874132299828) (lf 1663171) (lf 1663171)) (node (lf 16040927463) (lf 9002677717688710758412) (lf 16040927463) (lf 16040927463)) (node (lf 3391789) (lf 1044938474622943292) (lf 3391789) (lf 3391789)))) (node (node (node (lf 13355835527) (lf 3195253) (lf 13355835527) (lf 13355835527)) (node (lf 61026049810471) (lf 963849490866536464) (lf 61026049810471) (lf 61026049810471)) (node (lf 14832738445) (lf 1117010363385823316) (lf 14832738445) (lf 14832738445)) (node (lf 7718199347) (lf 7969822183543728963604) (lf 7718199347) (lf 7718199347))) (node (node (lf 44532435656717) (lf 963877533110681628) (lf 44532435656717) (lf 44532435656717)) (node (lf 1098979476296319124) (lf 9150566931048665137180) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 48934106587207) (lf 972882534013272102) (lf 48934106587207) (lf 48934106587207)) (node (lf 141303956054201) (lf 8560172046994641551398) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 1515669) (lf 878307492667850806) (lf 1515669) (lf 1515669)) (node (lf 33539064504365) (lf 7600869301964008489006) (lf 33539064504365) (lf 33539064504365)) (node (lf 1827031) (lf 1044942878508122180) (lf 1827031) (lf 1827031)) (node (lf 8657969217) (lf 846777890384609336) (lf 8657969217) (lf 8657969217))) (node (node (lf 1826971) (lf 1080977173353726030) (lf 1826971) (lf 1826971)) (node (lf 12027736550504854511682) (lf 8855401025763917086774) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 136904835915977) (lf 6789203536828359393292) (lf 136904835915977) (lf 136904835915977)) (node (lf 3277117) (lf 972885277557784644) (lf 3277117) (lf 3277117)))) (node (node (node (lf 11476770955) (lf 3408255) (lf 11476770955) (lf 11476770955)) (node (lf 16174669969) (lf 963856087935975452) (lf 16174669969) (lf 16174669969)) (node (lf 62127843434573) (lf 1004406080392364044) (lf 62127843434573) (lf 62127843434573)) (node (lf 13724904574675183108148) (lf 8560172037099036901396) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 5570453523) (lf 112161125400620) (lf 5570453523) (lf 5570453523)) (node (lf 9076653869361651925158) (lf 1080962874132037676) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 5973401685) (lf 1004418177033715754) (lf 5973401685) (lf 5973401685)) (node (lf 16846315707) (lf 9002812842170206535722) (lf 16846315707) (lf 16846315707))) (node (node (lf 12550627475) (lf 918841538850160698) (lf 12550627475) (lf 12550627475)) (node (lf 12953559221) (lf 7896026217641687826484) (lf 12953559221) (lf 12953559221)) (node (lf 1892581) (lf 1004423676739420234) (lf 1892581) (lf 1892581)) (node (lf 3178765) (lf 8560181064089500958776) (lf 3178765) (lf 3178765))) (node (node (lf 1319057) (lf 702640709660016656) (lf 1319057) (lf 1319057)) (node (lf 13490512069) (lf 1080973874617516096) (lf 13490512069) (lf 13490512069)) (node (lf 1958123) (lf 7453367388276404027404) (lf 1958123) (lf 1958123)) (node (lf 3211591) (lf 945866977925791818) (lf 3211591) (lf 3211591))))) (node (node (node (node (lf 1335431) (lf 3424599) (lf 9002984000946279481426) (lf 1335431)) (node (lf 1035923583015338118) (lf 900818891184701456) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 8634058124478226456770) (lf 136352864600148) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 7449731119) (lf 9002983962463372509196) (lf 7449731119) (lf 7449731119))) (node (node (lf 112710479093899) (lf 918841536031588368) (lf 112710479093899) (lf 112710479093899)) (node (lf 8929061901273685835922) (lf 9150422815860589019164) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 1089990970954113218) (lf 1004411578487455764) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 9150697582724241866934) (lf 9003056024455457079316) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 10537312403) (lf 109964250431534) (lf 10537312403) (lf 10537312403)) (node (lf 16711622839) (lf 113263120072748) (lf 16711622839) (lf 16711622839)) (node (lf 138003542139091) (lf 1004410481391730744) (lf 138003542139091) (lf 138003542139091)) (node (lf 1056891) (lf 6936804531906789441586) (lf 1056891) (lf 1056891))) (node (node (lf 88521223348365) (lf 963877535526600768) (lf 88521223348365) (lf 88521223348365)) (node (lf 12953559201) (lf 918833285667848244) (lf 12953559201) (lf 12953559201)) (node (lf 958565) (lf 1098997069152944216) (lf 958565) (lf 958565)) (node (lf 3522847) (lf 7453367414664683094076) (lf 3522847) (lf 3522847)))) (node (node (node (lf 1613957) (lf 3539297) (lf 1613957) (lf 1613957)) (node (lf 837765199679471754) (lf 1080973871396290576) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 100344237589254090412032012) (lf 9150566957436944203852) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 13577380161132323209296) (lf 6936777493816350752788) (lf 13577380161132323209296) (lf 13577380161132323209296))) (node (node (lf 9731956875) (lf 878301993364799516) (lf 9731956875) (lf 9731956875)) (node (lf 103916265447603) (lf 8043699236229295472668) (lf 103916265447603) (lf 103916265447603)) (node (lf 64327672078421) (lf 860290894061338662) (lf 64327672078421) (lf 64327672078421)) (node (lf 136905775554745) (lf 8117396146029278461990) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 12282159239) (lf 918841538447507508) (lf 12282159239) (lf 12282159239)) (node (lf 102816351084699) (lf 117653516222508) (lf 102816351084699) (lf 102816351084699)) (node (lf 51133398294557) (lf 972882535489667132) (lf 51133398294557) (lf 51133398294557)) (node (lf 2023663) (lf 7969903264829696196658) (lf 2023663) (lf 2023663))) (node (node (lf 221207) (lf 927853684363739212) (lf 221207) (lf 221207)) (node (lf 11953868503918561476612) (lf 9150566944242804670516) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 16040911047) (lf 6936723446222775697420) (lf 16040911047) (lf 16040911047)) (node (lf 3162419) (lf 9002956967253887303740) (lf 3162419) (lf 3162419)))) (node (node (node (lf 1187975) (lf 3252619) (lf 1187975) (lf 1187975)) (node (lf 11142328850567594819598) (lf 8855401004873196158992) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 61028331806791) (lf 9150666042126304673878) (lf 61028331806791) (lf 61028331806791)) (node (lf 16443662515) (lf 7231970434992514236436) (lf 16443662515) (lf 16443662515))) (node (node (lf 1225023081257508878) (lf 1080971123422527516) (lf 1225023081257508878) (lf 1225023081257508878)) (node (lf 30239992635415) (lf 95663149137964) (lf 30239992635415) (lf 30239992635415)) (node (lf 12618104419557713788950) (lf 1044940128051331110) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 9187586568371679461560) (lf 972868784883367974) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 1777825) (lf 927848737836482614) (lf 1777825) (lf 1777825)) (node (lf 35738221977629) (lf 864786791604420654) (lf 35738221977629) (lf 35738221977629)) (node (lf 1585337443753328720) (lf 122608834707526) (lf 1585337443753328720) (lf 1585337443753328720)) (node (lf 2105537) (lf 8560136028093227171896) (lf 2105537) (lf 2105537))) (node (node (lf 1564815) (lf 119857706909780) (lf 1564815) (lf 1564815)) (node (lf 127007486189767) (lf 8855301948771138011194) (lf 127007486189767) (lf 127007486189767)) (node (lf 9150666052579048063176) (lf 7231952416195958210572) (lf 9150666052579048063176) (lf 9150666052579048063176)) (node (lf 3440961) (lf 7969939303522319876164) (lf 3440961) (lf 3440961)))) (node (node (node (lf 11476885643) (lf 113260637044803) (lf 11476885643) (lf 11476885643)) (node (lf 16107552912) (lf 6641611578635998052380) (lf 16107552912) (lf 16107552912)) (node (lf 62127843434513) (lf 105012756348940) (lf 62127843434513) (lf 62127843434513)) (node (lf 16712114357) (lf 7969903248337021779988) (lf 16712114357) (lf 16712114357))) (node (node (lf 14161191059) (lf 113262784528428) (lf 14161191059) (lf 14161191059)) (node (lf 1515577) (lf 109963377033260) (lf 1515577) (lf 1515577)) (node (lf 1549304248486510676) (lf 860288695843356722) (lf 1549304248486510676) (lf 1549304248486510676)) (node (lf 2056437) (lf 8560118005998136262698) (lf 2056437) (lf 2056437))) (node (node (lf 14698373275) (lf 107214866645050) (lf 14698373275) (lf 14698373275)) (node (lf 1564735) (lf 837768492375031860) (lf 1564735) (lf 1564735)) (node (lf 1876131) (lf 118760074313808) (lf 1876131) (lf 1876131)) (node (lf 3375377) (lf 945857082321141816) (lf 3375377) (lf 3375377))) (node (node (lf 1400995) (lf 7600761199080276983824) (lf 1400995) (lf 1400995)) (node (lf 128107668906181) (lf 9150503900445091135552) (lf 128107668906181) (lf 128107668906181)) (node (lf 16040943819) (lf 8117450174931155845132) (lf 16040943819) (lf 16040943819)) (node (lf 3293515) (lf 1098989367538090058) (lf 3293515) (lf 3293515)))))) (node (node (node (node (node (lf 155653) (lf 3359055) (lf 972892974139195472) (lf 155653)) (node (lf 6778429485) (lf 810727101253910544) (lf 6778429485) (lf 6778429485)) (node (lf 1663051) (lf 981896882375311436) (lf 1663051) (lf 1663051)) (node (lf 1974507) (lf 8117477196528920117260) (lf 1974507) (lf 1974507))) (node (node (lf 15944059559947) (lf 783715955024183312) (lf 15944059559947) (lf 15944059559947)) (node (lf 32439284441139) (lf 900818891990007836) (lf 32439284441139) (lf 32439284441139)) (node (lf 12396716465226540220432) (lf 1004423672578670604) (lf 12396716465226540220432) (lf 12396716465226540220432)) (node (lf 8121147447) (lf 1044916484390387732) (lf 8121147447) (lf 8121147447))) (node (node (lf 14161436819) (lf 119857706909740) (lf 14161436819) (lf 14161436819)) (node (lf 66524816023607) (lf 109963645501484) (lf 66524816023607) (lf 66524816023607)) (node (lf 136354006221000) (lf 1004411580500721714) (lf 136354006221000) (lf 136354006221000)) (node (lf 16846135485) (lf 8117414162626811232298) (lf 16846135485) (lf 16846135485))) (node (node (lf 33537050976269) (lf 1080966176089964602) (lf 33537050976269) (lf 33537050976269)) (node (lf 1581247) (lf 7896071253637961613364) (lf 1581247) (lf 1581247)) (node (lf 1990891) (lf 134155384815696) (lf 1990891) (lf 1990891)) (node (lf 3178773) (lf 7969939296925250109496) (lf 3178773) (lf 3178773)))) (node (node (node (lf 1335443) (lf 3391835) (lf 9003002018643323879512) (lf 1335443)) (node (lf 860217) (lf 8043591143241168617488) (lf 860217) (lf 860217)) (node (lf 1679437) (lf 927853679062138956) (lf 1679437) (lf 1679437)) (node (lf 16040943823) (lf 6936723450620822208532) (lf 16040943823) (lf 16040943823))) (node (node (lf 7526974222789667537028) (lf 963877532305375248) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 3557187605) (lf 8855301932278463594524) (lf 3557187605) (lf 3557187605)) (node (lf 51133264076883) (lf 1004421474092253204) (lf 51133264076883) (lf 51133264076883)) (node (lf 66528306077785) (lf 7969759143044550311974) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 810733704834072708) (lf 95668451049518) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 1116998273120780468) (lf 927853678659469356) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 138003407790235) (lf 972882535221231672) (lf 138003407790235) (lf 138003407790235)) (node (lf 974959) (lf 9002839868166017318962) (lf 974959) (lf 974959))) (node (node (lf 121506572181645) (lf 1116999922857476160) (lf 121506572181645) (lf 121506572181645)) (node (lf 1597507) (lf 927840484922605620) (lf 1597507) (lf 1597507)) (node (lf 2007269) (lf 1099005867393450088) (lf 2007269) (lf 2007269)) (node (lf 3326245) (lf 9002893916859104002108) (lf 3326245) (lf 3326245)))) (node (node (node (lf 4764917767) (lf 3285391) (lf 4764917767) (lf 4764917767)) (node (lf 4094009387) (lf 8855355968876922372112) (lf 4094009387) (lf 4094009387)) (node (lf 112713566560397) (lf 1117005965339295822) (lf 112713566560397) (lf 112713566560397)) (node (lf 17248952553) (lf 9002812830075578630164) (lf 17248952553) (lf 17248952553))) (node (node (lf 13892706443) (lf 109964250284060) (lf 13892706443) (lf 13892706443)) (node (lf 134702322573461) (lf 8043708243428550230044) (lf 134702322573461) (lf 134702322573461)) (node (lf 64327672045637) (lf 1004411579695415334) (lf 64327672045637) (lf 64327672045637)) (node (lf 141303956283609) (lf 7748479278952925855782) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 14563860629) (lf 981891933230809140) (lf 14563860629) (lf 14563860629)) (node (lf 9224227824150620029082) (lf 1080981565829988396) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 51132995575837) (lf 1099000917242314812) (lf 51132995575837) (lf 51132995575837)) (node (lf 1827007) (lf 8117513246216660074546) (lf 1827007) (lf 1827007))) (node (node (lf 1319063) (lf 1080976073842098252) (lf 1319063) (lf 1319063)) (node (lf 1026932878649893058) (lf 918844287360794678) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 9076870068535266164902) (lf 8560036924712169029644) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3424567) (lf 9003002003250161090620) (lf 3424567) (lf 3424567)))) (node (node (node (lf 109960827551876) (lf 3506553) (lf 109960827551876) (lf 109960827551876)) (node (lf 16040452263) (lf 819740897712635932) (lf 16040452263) (lf 16040452263)) (node (lf 113813078204559) (lf 860278797688422412) (lf 113813078204559) (lf 113813078204559)) (node (lf 16309182643) (lf 7969840197942238478356) (lf 16309182643) (lf 16309182643))) (node (node (lf 1187981) (lf 100066497314860) (lf 1187981) (lf 1187981)) (node (lf 101717107957911) (lf 864790088797028396) (lf 101717107957911) (lf 101717107957911)) (node (lf 135804116164807) (lf 1004403883382341674) (lf 135804116164807) (lf 135804116164807)) (node (lf 8255266907) (lf 8560262118987189125158) (lf 8255266907) (lf 8255266907))) (node (node (lf 3959660571) (lf 1116992774085738550) (lf 3959660571) (lf 3959660571)) (node (lf 106115557187765) (lf 963865983540953134) (lf 106115557187765) (lf 106115557187765)) (node (lf 843877) (lf 1044957722384859206) (lf 843877) (lf 843877)) (node (lf 3187075) (lf 7969876246530466807864) (lf 3187075) (lf 3187075))) (node (node (lf 270365) (lf 981902379597906006) (lf 270365) (lf 270365)) (node (lf 127007486173319) (lf 1117002671233892410) (lf 127007486173319) (lf 127007486173319)) (node (lf 1117024664621449416) (lf 8117396131735627300876) (lf 1117024664621449416) (lf 1117024664621449416)) (node (lf 3178821) (lf 9002983993249698086980) (lf 3178821) (lf 3178821))))) (node (node (node (node (lf 1106053) (lf 3211601) (lf 990910671452045392) (lf 1106053)) (node (lf 3154436103) (lf 79170474704912) (lf 3154436103) (lf 3154436103)) (node (lf 58829979639883) (lf 963883583377424462) (lf 58829979639883) (lf 58829979639883)) (node (lf 16175112397) (lf 1044912086343876620) (lf 16175112397) (lf 16175112397))) (node (node (lf 42334217707533) (lf 878301992559493136) (lf 42334217707533) (lf 42334217707533)) (node (lf 11289920815357227327506) (lf 7527091322972686172188) (lf 11289920815357227327506) (lf 11289920815357227327506)) (node (lf 47834460741651) (lf 860278798225293332) (lf 47834460741651) (lf 47834460741651)) (node (lf 16712130775) (lf 8560235087493820203028) (lf 16712130775) (lf 16712130775))) (node (node (lf 46732801187861) (lf 136350381572140) (lf 46732801187861) (lf 46732801187861)) (node (lf 8120639541) (lf 1116994970222805036) (lf 8120639541) (lf 8120639541)) (node (lf 51133398212635) (lf 972882534818578482) (lf 51133398212635) (lf 51133398212635)) (node (lf 2105533) (lf 972870983906623530) (lf 2105533) (lf 2105533))) (node (node (lf 85837127537679366701088780) (lf 109964049014848) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 1581121) (lf 927851486481334324) (lf 1581121) (lf 1581121)) (node (lf 1990819) (lf 1044957723190165586) (lf 1990819) (lf 1990819)) (node (lf 3375389) (lf 8117540271112959230008) (lf 3375389) (lf 3375389)))) (node (node (node (lf 106501) (lf 3318163) (lf 106501) (lf 106501)) (node (lf 10994520702001000833034) (lf 900825488254566416) (lf 10994520702001000833034) (lf 10994520702001000833034)) (node (lf 51132458688581) (lf 9150512914241415659596) (lf 51132458688581) (lf 51132458688581)) (node (lf 16040714415) (lf 8560036929110215540756) (lf 16040714415) (lf 16040714415))) (node (node (lf 918820095555379332) (lf 89620667007004) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 33538930286613) (lf 109961632448540) (lf 33538930286613) (lf 33538930286613)) (node (lf 51132995625029) (lf 1099000914557960212) (lf 51132995625029) (lf 51132995625029)) (node (lf 66527500640313) (lf 6789203551122010554406) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 5838921751) (lf 1080971124630487086) (lf 5838921751) (lf 5838921751)) (node (lf 94905178124558541550665754) (lf 1080976068271767596) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 9224371956933029609626) (lf 1044957721445335096) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 2105583) (lf 8560136024794692288562) (lf 2105583) (lf 2105583))) (node (node (lf 8117288054694580748428) (lf 113263121031246) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 680003) (lf 9150512901047276126260) (lf 680003) (lf 680003)) (node (lf 7047274567) (lf 666609716033650700) (lf 7047274567) (lf 7047274567)) (node (lf 3244331) (lf 945859281344397372) (lf 3244331) (lf 3244331)))) (node (node (node (lf 1368199) (lf 3506545) (lf 1368199) (lf 1368199)) (node (lf 1351112876580225036) (lf 8043708236831480463376) (lf 1351112876580225036) (lf 1351112876580225036)) (node (lf 14832738501) (lf 8855419053356566134862) (lf 14832738501) (lf 14832738501)) (node (lf 7852679251) (lf 7453313349478921994260) (lf 7852679251) (lf 7852679251))) (node (node (lf 7600842263877932630150) (lf 927848736091652124) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 134702859460757) (lf 1080949679992766492) (lf 134702859460757) (lf 134702859460757)) (node (lf 102762974726248130400632900) (lf 122606687223846) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 136905641107641) (lf 882796791798988838) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 1319061) (lf 1116999922052169780) (lf 1319061) (lf 1319061)) (node (lf 35738222026805) (lf 6715425586424339398702) (lf 35738222026805) (lf 35738222026805)) (node (lf 14832738461) (lf 1004418178778546244) (lf 14832738461) (lf 14832738461)) (node (lf 1056889) (lf 9003056040948131495986) (lf 1056889) (lf 1056889))) (node (node (lf 1269911) (lf 963883583041880142) (lf 1269911) (lf 1269911)) (node (lf 1630279) (lf 918834385179476022) (lf 1630279) (lf 1630279)) (node (lf 8121098345) (lf 7969759128750899150860) (lf 8121098345) (lf 8121098345)) (node (lf 3391803) (lf 7969903274725300846660) (lf 3391803) (lf 3391803)))) (node (node (node (lf 5033517067) (lf 3416479) (lf 5033517067) (lf 5033517067)) (node (lf 8781505959233624260750) (lf 918820090991181852) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1071978770998018190) (lf 1004400582834143244) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 13724918087124272316500) (lf 7748515297854340235284) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 5570207763) (lf 107215269134380) (lf 5570207763) (lf 5570207763)) (node (lf 135801968418983) (lf 98961684070444) (lf 135801968418983) (lf 135801968418983)) (node (lf 9076798002144061472918) (lf 1004413778987139114) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 2056411) (lf 6789203553321033809962) (lf 2056411) (lf 2056411))) (node (node (lf 10537361547) (lf 109963646361658) (lf 10537361547) (lf 10537361547)) (node (lf 12685107381) (lf 7084369478396991160372) (lf 12685107381) (lf 12685107381)) (node (lf 942187) (lf 1004418179181199434) (lf 942187) (lf 942187)) (node (lf 3318163) (lf 891813886658396216) (lf 3318163) (lf 3318163))) (node (node (lf 1319069) (lf 1080983770423492698) (lf 1319069) (lf 1319069)) (node (lf 8486466154191170060422) (lf 927851487286640704) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 8255266891) (lf 7969840193544191967244) (lf 8255266891) (lf 8255266891)) (node (lf 3293509) (lf 1044943972181082182) (lf 3293509) (lf 3293509))))) (node (node (node (node (lf 1597573) (lf 3424597) (lf 1098999263142838352) (lf 1597573)) (node (lf 127005338427527) (lf 6715425569931664982032) (lf 127005338427527) (lf 127005338427527)) (node (lf 120410416455883) (lf 117661166649428) (lf 120410416455883) (lf 120410416455883)) (node (lf 1957999) (lf 9002956940865608237068) (lf 1957999) (lf 1957999))) (node (node (lf 81000834017446539126980612) (lf 878307490117713936) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 8929061901273753084066) (lf 837755298235498524) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 102158438002440724053245970) (lf 1004403881905946644) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 16577781975) (lf 9002983966861419020308) (lf 16577781975) (lf 16577781975))) (node (node (lf 10182981059645083369476) (lf 837765199141748782) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 136901614297269) (lf 1080969471201902636) (lf 136901614297269) (lf 136901614297269)) (node (lf 12765696388745191374874) (lf 1098983324385181746) (lf 12765696388745191374874) (lf 12765696388745191374874)) (node (lf 16443482301) (lf 8117540263416377835562) (lf 16443482301) (lf 16443482301))) (node (node (lf 103914386186389) (lf 927847087293972544) (lf 103914386186389) (lf 103914386186389)) (node (lf 11806492703664705601568) (lf 1080973873812209716) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 7047258181) (lf 1004423677678944344) (lf 7047258181) (lf 7047258181)) (node (lf 3522845) (lf 9003002001051137835064) (lf 3522845) (lf 3522845)))) (node (node (node (lf 565253) (lf 3473761) (lf 565253) (lf 565253)) (node (lf 129205167055019) (lf 927851484065415184) (lf 129205167055019) (lf 129205167055019)) (node (lf 44535388872717) (lf 1117004865827668044) (lf 44535388872717) (lf 44535388872717)) (node (lf 1657395039200723048) (lf 8560054943508725055508) (lf 1657395039200723048) (lf 1657395039200723048))) (node (node (lf 5301723147) (lf 810737553593761820) (lf 5301723147) (lf 5301723147)) (node (lf 7852236853) (lf 7600977378459460927516) (lf 7852236853) (lf 7852236853)) (node (lf 46734814781461) (lf 1004400584578973734) (lf 46734814781461) (lf 46734814781461)) (node (lf 113643749955258445145505848) (lf 7231952430489609371686) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 1761431) (lf 878304193998700596) (lf 1761431) (lf 1761431)) (node (lf 138001394393267) (lf 981897974504865836) (lf 138001394393267) (lf 138001394393267)) (node (lf 6241869901) (lf 1004411581171810364) (lf 6241869901) (lf 6241869901)) (node (lf 2056431) (lf 891810588123512882) (lf 2056431) (lf 2056431))) (node (node (lf 8117414157133615890572) (lf 119860190797914) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 1728707) (lf 1116991671688134708) (lf 1728707) (lf 1728707)) (node (lf 16577798375) (lf 6272640659568023879692) (lf 16577798375) (lf 16577798375)) (node (lf 3359023) (lf 1098981670956695612) (lf 3359023) (lf 3359023)))) (node (node (node (lf 11208417415) (lf 3277173) (lf 11208417415) (lf 11208417415)) (node (lf 11142112669538808283150) (lf 981863889644453904) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 990904631520952460) (lf 1080983764853276756) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 16577896691) (lf 8117396136133673811988) (lf 16577896691) (lf 16577896691))) (node (node (lf 1224996691971784716) (lf 981874339434151964) (lf 1224996691971784716) (lf 1224996691971784716)) (node (lf 1098981675319574676) (lf 810743593928343596) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 65426915254343) (lf 1004421475300212774) (lf 65426915254343) (lf 65426915254343)) (node (lf 9445854497302812360920) (lf 9002893904764476096550) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 1777813) (lf 109963377926198) (lf 1777813) (lf 1777813)) (node (lf 33539064504349) (lf 810743596075876398) (lf 33539064504349) (lf 33539064504349)) (node (lf 1827023) (lf 1044957722250641476) (lf 1827023) (lf 1827023)) (node (lf 1056833) (lf 7748479288848530505784) (lf 1056833) (lf 1056833))) (node (node (lf 1237135) (lf 1117005968225271886) (lf 1237135) (lf 1237135)) (node (lf 12027736546106338197510) (lf 9150666024534118629430) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 136905372803301) (lf 7969795157547918180364) (lf 136905372803301) (lf 136905372803301)) (node (lf 3350935) (lf 990899676335702084) (lf 3350935) (lf 3350935)))) (node (node (node (lf 13624254603) (lf 3506559) (lf 13624254603) (lf 13624254603)) (node (lf 16174817425) (lf 981870486713892892) (lf 16174817425) (lf 16174817425)) (node (lf 44535523155985) (lf 1004410478438940684) (lf 44535523155985) (lf 44535523155985)) (node (lf 13724918087123332661300) (lf 9002893894868871446548) (lf 13724918087123332661300) (lf 13724918087123332661300))) (node (node (lf 10134659219) (lf 112155286855724) (lf 10134659219) (lf 10134659219)) (node (lf 9076653869361651925142) (lf 1116991671687872556) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 66526426882133) (lf 972882534281707562) (lf 66526426882133) (lf 66526426882133)) (node (lf 16846250203) (lf 6936804527508742930474) (lf 16846250203) (lf 16846250203))) (node (node (lf 14698111123) (lf 927843788759089210) (lf 14698111123) (lf 14698111123)) (node (lf 12953559197) (lf 9150404814656219037748) (lf 12953559197) (lf 12953559197)) (node (lf 1925349) (lf 1044957722653294666) (lf 1925349) (lf 1925349)) (node (lf 3244301) (lf 909828285167910968) (lf 3244301) (lf 3244301))) (node (node (lf 1581217) (lf 6641530507245635469328) (lf 1581217) (lf 1581217)) (node (lf 128107668906183) (lf 1117002671636545600) (lf 128107668906183) (lf 128107668906183)) (node (lf 2056427) (lf 882782498147827724) (lf 2056427) (lf 2056427)) (node (lf 3227975) (lf 972888576092667978) (lf 3227975) (lf 3227975))))) (node (node (node (node (lf 1597575) (lf 3490135) (lf 8560280157574954451026) (lf 1597575)) (node (lf 1035927981061849222) (lf 7527082309176361648144) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 8043708269824413548682) (lf 981902379933450326) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 16175194347) (lf 8560280119092047478796) (lf 16175194347) (lf 16175194347))) (node (node (lf 86321394720901) (lf 927831143100301328) (lf 86321394720901) (lf 86321394720901)) (node (lf 1482805) (lf 900825489059872796) (lf 1482805) (lf 1482805)) (node (lf 981902380672499858) (lf 1004413777510744084) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 2039929) (lf 6567806593440074252326) (lf 2039929) (lf 2039929))) (node (node (lf 12147925139) (lf 918829992434565166) (lf 12147925139) (lf 12147925139)) (node (lf 12953526453) (lf 13422460972) (lf 12953526453) (lf 12953526453)) (node (lf 121510733439131) (lf 1004411580903374904) (lf 121510733439131) (lf 121510733439131)) (node (lf 1056887) (lf 828760193340211250) (lf 1056887) (lf 1056887))) (node (node (lf 121506840682645) (lf 981890282822516800) (lf 121506840682645) (lf 121506840682645)) (node (lf 17248559293) (lf 7896125296833490157620) (lf 17248559293) (lf 17248559293)) (node (lf 827461) (lf 1099000919121363032) (lf 827461) (lf 827461)) (node (lf 3178789) (lf 882808886426894396) (lf 3178789) (lf 3178789)))) (node (node (node (lf 10000375941) (lf 3162467) (lf 10000375941) (lf 10000375941)) (node (lf 1053944579064422562) (lf 1117002668415320080) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 12249052440094493458444) (lf 9150666036628746534988) (lf 12249052440094493458444) (lf 12249052440094493458444)) (node (lf 1657395039200673872) (lf 7231925398996240449556) (lf 1657395039200673872) (lf 1657395039200673872))) (node (node (lf 9731956871) (lf 837759151358033948) (lf 9731956871) (lf 9731956871)) (node (lf 101716973740181) (lf 8855355975473992138780) (lf 101716973740181) (lf 101716973740181)) (node (lf 51133264076821) (lf 1004406082137194534) (lf 51133264076821) (lf 51133264076821)) (node (lf 136905775456473) (lf 8560118003799113007142) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 14429642887) (lf 927840490224205876) (lf 14429642887) (lf 14429642887)) (node (lf 138001260109979) (lf 119852807913516) (lf 138001260109979) (lf 138001260109979)) (node (lf 51133398229021) (lf 1004421476776607804) (lf 51133398229021) (lf 51133398229021)) (node (lf 2023647) (lf 972875381953134642) (lf 2023647) (lf 2023647))) (node (node (lf 221199) (lf 927853686511222860) (lf 221199) (lf 221199)) (node (lf 11953940561512599404548) (lf 9150666023434607001652) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 16040911015) (lf 7231871351402665394188) (lf 16040911015) (lf 16040911015)) (node (lf 3227955) (lf 8117540273311982485564) (lf 3227955) (lf 3227955)))) (node (node (node (lf 1646727) (lf 3375481) (lf 1646727) (lf 1646727)) (node (lf 11745452199) (lf 9150548910053085855760) (lf 11745452199) (lf 11745452199)) (node (lf 43435743043599) (lf 122605479125012) (lf 43435743043599) (lf 43435743043599)) (node (lf 16577880275) (lf 7305757411287486660628) (lf 16577880275) (lf 16577880275))) (node (node (lf 1225023081257508876) (lf 1116999920441557020) (lf 1225023081257508876) (lf 1225023081257508876)) (node (lf 65424633258023) (lf 1080959575597105196) (lf 65424633258023) (lf 65424633258023)) (node (lf 12618104419557713690646) (lf 1044957720237375526) (lf 12618104419557713690646) (lf 12618104419557713690646)) (node (lf 9445854497302006923448) (lf 990883183661285414) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 14564139169) (lf 107214598209590) (lf 14564139169) (lf 14564139169)) (node (lf 35738221912093) (lf 918844286823923758) (lf 35738221912093) (lf 35738221912093)) (node (lf 1585317652275527712) (lf 1004418178912763974) (lf 1585317652275527712) (lf 1585317652275527712)) (node (lf 17249018097) (lf 9002857885863061717048) (lf 17249018097) (lf 17249018097))) (node (node (lf 1826959) (lf 119859854393428) (lf 1826959) (lf 1826959)) (node (lf 113812943986823) (lf 9150449853951027707962) (lf 113812943986823) (lf 113812943986823)) (node (lf 1117024664621465828) (lf 7453313345080875483148) (lf 1117024664621465828) (lf 1117024664621465828)) (node (lf 3473729) (lf 8117513256112264724548) (lf 3473729) (lf 3473729)))) (node (node (node (lf 13624369291) (lf 734172510832263184) (lf 13624369291) (lf 13624369291)) (node (lf 131954281660560) (lf 7527055294175667142684) (lf 131954281660560) (lf 131954281660560)) (node (lf 7583965261) (lf 122604942393356) (lf 7583965261) (lf 7583965261)) (node (lf 16443547829) (lf 9002920916466635718676) (lf 16443547829) (lf 16443547829))) (node (node (lf 12013723795) (lf 10939433004) (lf 12013723795) (lf 12013723795)) (node (lf 35737953558581) (lf 100061195714604) (lf 35737953558581) (lf 35737953558581)) (node (lf 136903762043081) (lf 1004403883919212594) (lf 136903762043081) (lf 136903762043081)) (node (lf 16846332125) (lf 9002839863767970807850) (lf 16846332125) (lf 16846332125))) (node (node (lf 8043618171440365453450) (lf 963872585778118714) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 532543) (lf 9150422829054728552500) (lf 532543) (lf 532543)) (node (lf 1925351) (lf 122610042732624) (lf 1925351) (lf 1925351)) (node (lf 3408145) (lf 972878680488017976) (lf 3408145) (lf 3408145))) (node (node (lf 1466531) (lf 702640712344371216) (lf 1466531) (lf 1466531)) (node (lf 14564270277) (lf 981890277923520576) (lf 14564270277) (lf 14564270277)) (node (lf 16040943787) (lf 8560172032700990390284) (lf 16040943787) (lf 16040943787)) (node (lf 3342667) (lf 7969939306820854759498) (lf 3342667) (lf 3342667)))))) (node (node (node (node (node (lf 90119) (lf 3408207) (lf 990907372917112912) (lf 90119)) (node (lf 1315106070263595012) (lf 109960826814480) (lf 1315106070263595012) (lf 1315106070263595012)) (node (lf 50033081294923) (lf 1080976074177642572) (lf 50033081294923) (lf 50033081294923)) (node (lf 16175161549) (lf 8560199054298754662412) (lf 16175161549) (lf 16175161549))) (node (node (lf 15944059559941) (lf 878297594512916496) (lf 15944059559941) (lf 15944059559941)) (node (lf 11289920815357227335731) (lf 7527082315773431414812) (lf 11289920815357227335731) (lf 11289920815357227335731)) (node (lf 1728595) (lf 1044940126306500620) (lf 1728595) (lf 1728595)) (node (lf 7986667575) (lf 1098959680724140052) (lf 7986667575) (lf 7986667575))) (node (node (lf 7748434236364146507923) (lf 119859854393388) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 8120639543) (lf 918836583665713196) (lf 8120639543) (lf 8120639543)) (node (lf 1794139) (lf 1004413779524010034) (lf 1794139) (lf 1794139)) (node (lf 2105589) (lf 8560136020396645777450) (lf 2105589) (lf 2105589))) (node (node (lf 51129237020685) (lf 1080971125435793466) (lf 51129237020685) (lf 51129237020685)) (node (lf 1564859) (lf 8043645206227906461748) (lf 1564859) (lf 1564859)) (node (lf 1925315) (lf 972892981051457618) (lf 1925315) (lf 1925315)) (node (lf 3277077) (lf 8117513249515194957880) (lf 3277077) (lf 3277077)))) (node (node (node (lf 1597587) (lf 3473755) (lf 9003056064037875679324) (lf 1597587)) (node (lf 162734700691494) (lf 8855247882485865283600) (lf 162734700691494) (lf 162734700691494)) (node (lf 44535388921925) (lf 7896134317226884448332) (lf 44535388921925) (lf 44535388921925)) (node (lf 16040943791) (lf 7231871355800711905300) (lf 16040943791) (lf 16040943791))) (node (node (lf 918813498284261508) (lf 981891930814890000) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 7852171315) (lf 9150449837458353291292) (lf 7852171315) (lf 7852171315)) (node (lf 48933972369477) (lf 1004423673115541524) (lf 48933972369477) (lf 48933972369477)) (node (lf 66528306077753) (lf 8117333095634495160358) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 1237015) (lf 107214061338670) (lf 1237015) (lf 1237015)) (node (lf 1531963) (lf 112155823800364) (lf 1531963) (lf 1531963)) (node (lf 9224371956933029675210) (lf 1004421476508172344) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 14093889000144529899582) (lf 846774591849726002) (lf 14093889000144529899582) (lf 14093889000144529899582))) (node (node (lf 121508719730837) (lf 112163609141324) (lf 121508719730837) (lf 121508719730837)) (node (lf 565315) (lf 7896134304032744914996) (lf 565315) (lf 565315)) (node (lf 1876165) (lf 6124985642184786214924) (lf 1876165) (lf 1876165)) (node (lf 3375401) (lf 7748542341442337062972) (lf 3375401) (lf 3375401)))) (node (node (node (lf 4765048839) (lf 3375473) (lf 4765048839) (lf 4765048839)) (node (lf 3020251149) (lf 9150503874056812068880) (lf 3020251149) (lf 3020251149)) (node (lf 14832738507) (lf 8043744299713359953998) (lf 14832738507) (lf 14832738507)) (node (lf 1974505) (lf 6936804515414115024916) (lf 1974505) (lf 1974505))) (node (node (lf 11745222791) (lf 918823944650850332) (lf 11745222791) (lf 11745222791)) (node (lf 103916265447573) (lf 8855364982673246896156) (lf 103916265447573) (lf 103916265447573)) (node (lf 51132995510293) (lf 909832139229970470) (lf 51132995510293) (lf 51132995510293)) (node (lf 141303956283577) (lf 7969840207837843128358) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 1515671) (lf 1080962877555081268) (lf 1515671) (lf 1515671)) (node (lf 9224227824150619963546) (lf 1117010363385823276) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 12839352759550854397980) (lf 1004411581708681284) (lf 12839352759550854397980) (lf 12839352759550854397980)) (node (lf 9445859000902036996286) (lf 8117540267814424346674) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 1319055) (lf 1117004870861127756) (lf 1319055) (lf 1319055)) (node (lf 8412634141899923931268) (lf 927851486615552054) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1908841) (lf 9002758782482003574796) (lf 1908841) (lf 1908841)) (node (lf 3473719) (lf 9003056046445689634876) (lf 3473719) (lf 3473719)))) (node (node (node (lf 1138699) (lf 3539321) (lf 1138699) (lf 1138699)) (node (lf 16040452239) (lf 837755296490553372) (lf 16040452239) (lf 16040452239)) (node (lf 1071978770998051014) (lf 1004393985764278284) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 9224480056519836713138) (lf 8117414150532183326740) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 1319057) (lf 102265520603180) (lf 1319057) (lf 1319057)) (node (lf 135802102669491) (lf 109963242799148) (lf 135802102669491) (lf 135802102669491)) (node (lf 9076798002144061571270) (lf 860290894329774122) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 8255135803) (lf 9002983976757023670310) (lf 8255135803) (lf 8255135803))) (node (node (lf 6107144219) (lf 1116999922186387510) (lf 6107144219) (lf 6107144219)) (node (lf 106115557187741) (lf 981880382318870574) (lf 106115557187741) (lf 106115557187741)) (node (lf 942181) (lf 1099000917913403462) (lf 942181) (lf 942181)) (node (lf 3219847) (lf 8117450199120411656248) (lf 3219847) (lf 3219847))) (node (node (lf 4362346513) (lf 1080981571400237142) (lf 4362346513) (lf 4362346513)) (node (lf 8486466157489772093634) (lf 927843783457488954) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 1925227) (lf 8560117989505461846028) (lf 1925227) (lf 1925227)) (node (lf 3195205) (lf 8560280149878373056580) (lf 3195205) (lf 3195205))))) (node (node (node (node (lf 1138821) (lf 3244369) (lf 1044953867785797712) (lf 1138821)) (node (lf 56628540137479) (lf 1080943082922672144) (lf 56628540137479) (lf 56628540137479)) (node (lf 99739700883462732043010058) (lf 981897981886939214) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 1974477) (lf 1098955282677628940) (lf 1974477) (lf 1974477))) (node (node (lf 42334217805837) (lf 837759150552727568) (lf 42334217805837) (lf 42334217805837)) (node (lf 102816619602099) (lf 819740899725983772) (lf 102816619602099) (lf 102816619602099)) (node (lf 63228026200147) (lf 1004393986301149204) (lf 63228026200147) (lf 63228026200147)) (node (lf 16712130743) (lf 9002956945263654748180) (lf 16712130743) (lf 16712130743))) (node (node (lf 10182836931262867980292) (lf 136352529055788) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 8120705081) (lf 109964048203820) (lf 8120705081) (lf 8120705081)) (node (lf 67626206978075) (lf 1004421476105519154) (lf 67626206978075) (lf 67626206978075)) (node (lf 17248788669) (lf 990885382684540970) (lf 17248788669) (lf 17248788669))) (node (node (lf 85837127663781805736280084) (lf 109964250579008) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 11806208975238779568160) (lf 109963243061300) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 8929278100447367282850) (lf 1098993770618060882) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3391773) (lf 8560262128882793775160) (lf 3391773) (lf 3391773)))) (node (node (node (lf 4630618117) (lf 3375457) (lf 4630618117) (lf 4630618117)) (node (lf 10994736874783114616842) (lf 7527136352371890192400) (lf 10994736874783114616842) (lf 10994736874783114616842)) (node (lf 42336231399437) (lf 963882476215369804) (lf 42336231399437) (lf 42336231399437)) (node (lf 8855513644349823500462) (lf 9002758786880050085908) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 1171471) (lf 107212853051420) (lf 1171471) (lf 1171471)) (node (lf 3825639445) (lf 981894680399265820) (lf 3825639445) (lf 3825639445)) (node (lf 64327672045651) (lf 860280998456541222) (lf 64327672045651) (lf 64327672045651)) (node (lf 113643749955258445950943320) (lf 6936777503711955402790) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 1237139) (lf 1116999921649516590) (lf 1237139) (lf 1237139)) (node (lf 94905178124558541550600218) (lf 1117004865827602476) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 9224371956382669815962) (lf 1098983324787834936) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 2105567) (lf 9002857882564526833714) (lf 2105567) (lf 2105567))) (node (node (lf 8117414157133615939732) (lf 13423108180) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 1614019) (lf 963869282075836468) (lf 1614019) (lf 1614019)) (node (lf 7047274535) (lf 7969660049559096819724) (lf 7047274535) (lf 7047274535)) (node (lf 3260715) (lf 972880879511273532) (lf 3260715) (lf 3260715)))) (node (node (node (lf 1630343) (lf 3539313) (lf 1630343) (lf 1630343)) (node (lf 1433647) (lf 8855364976076177129488) (lf 1433647) (lf 1433647)) (node (lf 121509793800333) (lf 9150666037728258162766) (lf 121509793800333) (lf 121509793800333)) (node (lf 7852679219) (lf 828743700665794580) (lf 7852679219) (lf 7852679219))) (node (node (lf 1187857) (lf 89620667334684) (lf 1187857) (lf 1187857)) (node (lf 846777897163571348) (lf 1116978477548601372) (lf 846777897163571348) (lf 846777897163571348)) (node (lf 102762089264516544363790356) (lf 945860936248999974) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 141303956185305) (lf 7748515307749944885286) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 12416458901) (lf 837769597188259894) (lf 12416458901) (lf 12416458901)) (node (lf 35738222026797) (lf 900818893197967406) (lf 35738222026797) (lf 35738222026797)) (node (lf 121510666272924) (lf 1004421477313478724) (lf 121510666272924) (lf 121510666272924)) (node (lf 8658034753) (lf 7231970454783723536440) (lf 8658034753) (lf 8658034753))) (node (node (lf 1269903) (lf 981897979403911246) (lf 1269903) (lf 1269903)) (node (lf 56630687948871) (lf 9150503894947532996662) (lf 56630687948871) (lf 56630687948871)) (node (lf 13282196226605860044900) (lf 8117333081340843999244) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3440955) (lf 8117477227315245695044) (lf 3440955) (lf 3440955)))) (node (node (node (lf 9597722763) (lf 3359103) (lf 9597722763) (lf 9597722763)) (node (lf 12953444497) (lf 927827290380140572) (lf 12953444497) (lf 12953444497)) (node (lf 8781650092016033906830) (lf 1004403881369075724) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 13724918087124272316468) (lf 7969876226739257507860) (lf 13724918087124272316468) (lf 13724918087124272316468))) (node (node (lf 3422740499) (lf 13423108140) (lf 3422740499) (lf 3422740499)) (node (lf 135801968320663) (lf 963869282075574316) (lf 135801968320663) (lf 135801968320663)) (node (lf 9076798001593970114710) (lf 105014769614890) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2056379) (lf 6936777505910978658346) (lf 2056379) (lf 2056379))) (node (node (lf 12550643867) (lf 109964250529850) (lf 12550643867) (lf 12550643867)) (node (lf 12685107357) (lf 900819993112264756) (lf 12685107357) (lf 12685107357)) (node (lf 942147) (lf 972888583004946506) (lf 942147) (lf 942147)) (node (lf 3326211) (lf 7969885253729721565240) (lf 3326211) (lf 3326211))) (node (node (lf 10805813393) (lf 1117012567442522202) (lf 10805813393) (lf 10805813393)) (node (lf 8486466157489704943750) (lf 109964048367680) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 8255266859) (lf 8117414146134136815628) (lf 8255266859) (lf 8255266859)) (node (lf 3342661) (lf 8117513257211776352326) (lf 3342661) (lf 3342661))))) (node (node (node (node (lf 1138823) (lf 3359063) (lf 1099005860212703312) (lf 1138823)) (node (lf 819750800901554310) (lf 6862999522521609830416) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 129206509478091) (lf 119860189937748) (lf 129206509478091) (lf 129206509478091)) (node (lf 7584211023) (lf 8117540246923703418892) (lf 7584211023) (lf 7584211023))) (node (node (lf 81000834017453136196747268) (lf 109964250185744) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 8929043885775664726162) (lf 8043618171436002656284) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 102158438020455122562727954) (lf 1004406080929234964) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 16577781943) (lf 8560280123490093989908) (lf 16577781943) (lf 16577781943))) (node (node (lf 83418980840616371454885892) (lf 864786796906020910) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 12953526455) (lf 1116998268757737516) (lf 12953526455) (lf 12953526455)) (node (lf 12765696388745191309338) (lf 1099000916571226162) (lf 12765696388745191309338) (lf 12765696388745191309338)) (node (lf 1810621) (lf 9002983978956046925866) (lf 1810621) (lf 1810621))) (node (node (lf 121506572230805) (lf 927848738507571264) (lf 121506572230805) (lf 121506572230805)) (node (lf 11806492703664705568800) (lf 1117002670831239220) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 860261) (lf 1044953873624399960) (lf 860261) (lf 860261)) (node (lf 3359007) (lf 9003056044246666379320) (lf 3359007) (lf 3359007)))) (node (node (node (lf 1155205) (lf 3490145) (lf 1155205) (lf 1155205)) (node (lf 129204361715851) (lf 109960827142160) (lf 129204361715851) (lf 129204361715851)) (node (lf 51132727140365) (lf 8855401037858544992332) (lf 51132727140365) (lf 51132727140365)) (node (lf 1657386792662138960) (lf 9002776801278559600660) (lf 1657386792662138960) (lf 1657386792662138960))) (node (node (lf 5301723143) (lf 878300893853155356) (lf 5301723143) (lf 5301723143)) (node (lf 64325524299797) (lf 918820091528314908) (lf 64325524299797) (lf 64325524299797)) (node (lf 64327135158293) (lf 860288695038050342) (lf 64327135158293) (lf 64327135158293)) (node (lf 136905775554793) (lf 828753596270444582) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 12282159251) (lf 864790095440904244) (lf 12282159251) (lf 12282159251)) (node (lf 103916399583387) (lf 1080977167783411756) (lf 103916399583387) (lf 103916399583387)) (node (lf 6241869853) (lf 1004413780195098684) (lf 6241869853) (lf 6241869853)) (node (lf 2056415) (lf 7748524321546269409330) (lf 2056415) (lf 2056415))) (node (node (lf 270359) (lf 131954818441328) (lf 270359) (lf 270359)) (node (lf 1613893) (lf 8855401024664405458996) (lf 1613893) (lf 1613893)) (node (lf 15638257863) (lf 6567788564747913576460) (lf 15638257863) (lf 15638257863)) (node (lf 3457327) (lf 7969939299124273365052) (lf 3457327) (lf 3457327)))) (node (node (node (lf 13355901063) (lf 3309941) (lf 13355901063) (lf 13355901063)) (node (lf 11142328850567594852390) (lf 1080943082922999824) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 1695823) (lf 1117012562409111636) (lf 1695823) (lf 1695823)) (node (lf 16846332147) (lf 8560117993903508357140) (lf 16846332147) (lf 16846332147))) (node (node (lf 10035389081661512728588) (lf 981891931620196380) (lf 10035389081661512728588) (lf 10035389081661512728588)) (node (lf 1098981675520925844) (lf 837765192095219756) (lf 1098981675520925844) (lf 1098981675520925844)) (node (lf 48934106488855) (lf 990896932522786854) (lf 48934106488855) (lf 48934106488855)) (node (lf 9445854497302812360888) (lf 7969885243834116915238) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 14564139157) (lf 109964250497078) (lf 14564139157) (lf 14564139157)) (node (lf 33539064438813) (lf 8043591159733843034158) (lf 33539064438813) (lf 33539064438813)) (node (lf 6241853521) (lf 1099000917779185732) (lf 6241853521) (lf 6241853521)) (node (lf 2105593) (lf 7969840217733447778360) (lf 2105593) (lf 2105593))) (node (node (lf 1564823) (lf 1117005970372755534) (lf 1564823) (lf 1564823)) (node (lf 12027736550504384708614) (lf 900825491073138746) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 136904835899593) (lf 9002812825677532119052) (lf 136904835899593) (lf 136904835899593)) (node (lf 3375425) (lf 1044942872669454404) (lf 3375425) (lf 3375425)))) (node (node (node (lf 11476787339) (lf 3539327) (lf 11476787339) (lf 11476787339)) (node (lf 12886327440) (lf 1080949679992438812) (lf 12886327440) (lf 12886327440)) (node (lf 7583965263) (lf 1004411577950584844) (lf 7583965263) (lf 7583965263)) (node (lf 16712114419) (lf 8117459186528457113620) (lf 16712114419) (lf 16712114419))) (node (node (lf 10403094675) (lf 112163272884268) (lf 10403094675) (lf 10403094675)) (node (lf 9076653869361651826838) (lf 837769590141796396) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 8120901719) (lf 1004421475568648234) (lf 8120901719) (lf 8120901719)) (node (lf 16846250171) (lf 7231952432688632627242) (lf 16846250171) (lf 16846250171))) (node (node (lf 12550627467) (lf 927848738104918074) (lf 12550627467) (lf 12550627467)) (node (lf 12685058205) (lf 7084387492795500675124) (lf 12685058205) (lf 12685058205)) (node (lf 1990885) (lf 1099000918181838922) (lf 1990885) (lf 1990885)) (node (lf 3293453) (lf 7969903268128231079992) (lf 3293453) (lf 3293453))) (node (node (lf 12953329809) (lf 900805697044971536) (lf 12953329809) (lf 12953329809)) (node (lf 14564270279) (lf 7600977398250670227520) (lf 14564270279) (lf 14564270279)) (node (lf 1925323) (lf 7748515293456293724172) (lf 1925323) (lf 1925323)) (node (lf 3162443) (lf 990902974870585418) (lf 3162443) (lf 3162443))))) (node (node (node (node (lf 1204363) (lf 3178841) (lf 9003002015344788996178) (lf 1204363)) (node (lf 8486322024707295297670) (lf 7600869285471334072336) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 8634004080183119200394) (lf 1080981571735781462) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 16175194343) (lf 9003056020057410568204) (lf 16175194343) (lf 16175194343))) (node (node (lf 112710479126669) (lf 927848735286345744) (lf 112710479126669) (lf 112710479126669)) (node (lf 3825639475) (lf 7527136358968959959068) (lf 3825639475) (lf 3825639475)) (node (lf 1089988771729391762) (lf 122605479264276) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 66528440393833) (lf 6789167522324991524902) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 10537312389) (lf 918841538044854318) (lf 10537312389) (lf 10537312389)) (node (lf 136902151184565) (lf 117661166649388) (lf 136902151184565) (lf 136902151184565)) (node (lf 121510733373595) (lf 1004413779926663224) (lf 121510733373595) (lf 121510733373595)) (node (lf 1056879) (lf 7969822200036403380274) (lf 1056879) (lf 1056879))) (node (node (lf 103914654638221) (lf 981891934036115520) (lf 103914654638221) (lf 103914654638221)) (node (lf 12953526433) (lf 8043699249423435006004) (lf 12953526433) (lf 12953526433)) (node (lf 1908965) (lf 1044957723861254236) (lf 1908965) (lf 1908965)) (node (lf 3227941) (lf 7748515319844572790844) (lf 3227941) (lf 3227941)))) (node (node (node (lf 13221601413) (lf 3260771) (lf 13221601413) (lf 13221601413)) (node (lf 1053937981793255562) (lf 7600977371862391160848) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 12249052440094493409292) (lf 963883575726997582) (lf 12249052440094493409292) (lf 12249052440094493409292)) (node (lf 16175194345) (lf 801722102901522452) (lf 16175194345) (lf 16175194345))) (node (node (lf 11745239183) (lf 878304192388087836) (lf 11745239183) (lf 11745239183)) (node (lf 134702591025331) (lf 9150503880653881835548) (lf 134702591025331) (lf 134702591025331)) (node (lf 64327403610181) (lf 882810541465698342) (lf 64327403610181) (lf 64327403610181)) (node (lf 136905775456441) (lf 9002839861568947552294) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 14429905047) (lf 927848737702264884) (lf 14429905047) (lf 14429905047)) (node (lf 138001260044443) (lf 131948912214060) (lf 138001260044443) (lf 138001260044443)) (node (lf 6241820749) (lf 1004423675799896124) (lf 6241820749) (lf 6241820749)) (node (lf 2023615) (lf 1044932977064804402) (lf 2023615) (lf 2023615))) (node (node (lf 188431) (lf 112163272949836) (lf 188431) (lf 188431)) (node (lf 11953940565910645915652) (lf 900825490804703286) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 16577781959) (lf 7453232280287582666764) (lf 16577781959) (lf 16577781959)) (node (lf 3277107) (lf 8560262131081817030716) (lf 3277107) (lf 3277107)))) (node (node (node (lf 1187973) (lf 3424633) (lf 1187973) (lf 1187973)) (node (lf 11745452175) (lf 9150666003643397701648) (lf 11745452175) (lf 11745452175)) (node (lf 12322920481182758551622) (lf 122607492390962) (lf 12322920481182758551622) (lf 12322920481182758551622)) (node (lf 16577880243) (lf 7453331363877431509012) (lf 16577880243) (lf 16577880243))) (node (node (lf 9731956877) (lf 95668450738220) (lf 9731956877) (lf 9731956877)) (node (lf 93696104730989123407855638) (lf 1116988373152940076) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 119311441748167) (lf 1098983323579875366) (lf 119311441748167) (lf 119311441748167)) (node (lf 9445854496202495295672) (lf 1044926379995037734) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 1777849) (lf 963877534855512118) (lf 1777849) (lf 1777849)) (node (lf 33538661785629) (lf 109962840408110) (lf 33538661785629) (lf 33538661785629)) (node (lf 1585337443753328672) (lf 972886383981690950) (lf 1585337443753328672) (lf 1585337443753328672)) (node (lf 17249018049) (lf 7453367412465659838520) (lf 17249018049) (lf 17249018049))) (node (node (lf 8191210140627507527822) (lf 131952334995540) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 127008023060679) (lf 918844287629230138) (lf 127008023060679) (lf 127008023060679)) (node (lf 1080992019110461640) (lf 828739302619283468) (lf 1080992019110461640) (lf 1080992019110461640)) (node (lf 3506497) (lf 8560235113882099269700) (lf 3506497) (lf 3506497)))) (node (node (node (lf 13624500363) (lf 878287698908119056) (lf 13624500363) (lf 13624500363)) (node (lf 131954281660560) (lf 6715425576528734748700) (lf 131954281660560) (lf 131954281660560)) (node (lf 5436448785) (lf 1004418175020449804) (lf 5436448785) (lf 5436448785)) (node (lf 1117027414004498612) (lf 945837291111841812) (lf 1117027414004498612) (lf 1117027414004498612))) (node (node (lf 14161207443) (lf 13086916652) (lf 14161207443) (lf 14161207443)) (node (lf 3825655861) (lf 1080963973643681836) (lf 3825655861) (lf 3825655861)) (node (lf 14564384969) (lf 860290894866645042) (lf 14564384969) (lf 14564384969)) (node (lf 16846332093) (lf 7231970447087142141994) (lf 16846332093) (lf 16846332093))) (node (node (lf 1286173) (lf 963877535123947578) (lf 1286173) (lf 1286173)) (node (lf 516155) (lf 900825490670485556) (lf 516155) (lf 516155)) (node (lf 1990887) (lf 120959097602128) (lf 1990887) (lf 1990887)) (node (lf 3457297) (lf 990893079265935416) (lf 3457297) (lf 3457297))) (node (node (lf 434221) (lf 8043483056850111528976) (lf 434221) (lf 434221)) (node (lf 15638012101) (lf 927853686846767180) (lf 15638012101) (lf 15638012101)) (node (lf 16846250187) (lf 9002893890470824935436) (lf 16846250187) (lf 16846250187)) (node (lf 3375437) (lf 8117513259410799607882) (lf 3375437) (lf 3375437)))))) (node (node (node (node (node (lf 155655) (lf 3457359) (lf 1044950569250865232) (lf 155655)) (node (lf 1368103) (lf 918813493921415184) (lf 1368103) (lf 1368103)) (node (lf 58829174317131) (lf 1117004871196672076) (lf 58829174317131) (lf 58829174317131)) (node (lf 1925325) (lf 972854491232206860) (lf 1925325) (lf 1925325))) (node (node (lf 24740957921293) (lf 810737552788455440) (lf 24740957921293) (lf 24740957921293)) (node (lf 11289920813158069854226) (lf 810733700471226396) (lf 11289920813158069854226) (lf 11289920813158069854226)) (node (lf 50033618231379) (lf 1044957718492545036) (lf 50033618231379) (lf 50033618231379)) (node (lf 16712130803) (lf 7969939277134040809492) (lf 16712130803) (lf 16712130803))) (node (node (lf 1220629) (lf 131952334995500) (lf 1220629) (lf 1220629)) (node (lf 4362543157) (lf 102260219002924) (lf 4362543157) (lf 4362543157)) (node (lf 51133398278219) (lf 122607492530226) (lf 51133398278219) (lf 51133398278219)) (node (lf 17248985309) (lf 882798990822244394) (lf 17248985309) (lf 17248985309))) (node (node (lf 51131384569877) (lf 1116994973108994106) (lf 51131384569877) (lf 51131384569877)) (node (lf 1564855) (lf 9150449850652492824628) (lf 1564855) (lf 1564855)) (node (lf 1925283) (lf 1004421478253002834) (lf 1925283) (lf 1925283)) (node (lf 3293461) (lf 8560235107285029503032) (lf 3293461) (lf 3293461)))) (node (node (node (lf 7158066364012550996100) (lf 3490139) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1400875) (lf 9150395787665754980368) (lf 1400875) (lf 1400875)) (node (lf 51132727140427) (lf 8043708269816829296716) (lf 51132727140427) (lf 51132727140427)) (node (lf 16040911055) (lf 747678907372978196) (lf 16040911055) (lf 16040911055))) (node (node (lf 918820095555379338) (lf 1080971122617221136) (lf 918820095555379338) (lf 918820095555379338)) (node (lf 64324987412501) (lf 918844285615964188) (lf 64324987412501) (lf 64324987412501)) (node (lf 64327403610195) (lf 1044957719029415956) (lf 64327403610195) (lf 64327403610195)) (node (lf 66528305946681) (lf 8560054953404329705510) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 5838659603) (lf 963877534318641198) (lf 5838659603) (lf 5838659603)) (node (lf 33539064487979) (lf 963882476215304236) (lf 33539064487979) (lf 33539064487979)) (node (lf 8191345281055680184474) (lf 1004423675531460664) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 2105595) (lf 7748479285549995622450) (lf 2105595) (lf 2105595))) (node (node (lf 121508719730829) (lf 112163609403468) (lf 121508719730829) (lf 121508719730829)) (node (lf 581699) (lf 8043708256622689763380) (lf 581699) (lf 581699)) (node (lf 16443547845) (lf 6789068428839538032652) (lf 16443547845) (lf 16443547845)) (node (lf 3457321) (lf 7969903270327254335548) (lf 3457321) (lf 3457321)))) (node (node (node (lf 1171591) (lf 3457393) (lf 1171591) (lf 1171591)) (node (lf 33538124898317) (lf 927820693713305616) (lf 33538124898317) (lf 33538124898317)) (node (lf 121509793849485) (lf 8855401038958056620110) (lf 121509793849485) (lf 121509793849485)) (node (lf 2105585) (lf 7231952420594004721684) (lf 2105585) (lf 2105585))) (node (node (lf 13892706439) (lf 918841536836894748) (lf 13892706439) (lf 13892706439)) (node (lf 134702859493557) (lf 963856087936303132) (lf 134702859493557) (lf 134702859493557)) (node (lf 64327672045589) (lf 1004413778718703654) (lf 64327672045589) (lf 64327672045589)) (node (lf 136905641238745) (lf 8117414160427787976742) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 1777815) (lf 1080971125033140276) (lf 1777815) (lf 1777815)) (node (lf 9224227823600260169882) (lf 1080983764853276716) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 14832853197) (lf 1004413780731969604) (lf 14832853197) (lf 14832853197)) (node (lf 2105473) (lf 8560262125584258891826) (lf 2105473) (lf 2105473))) (node (node (lf 1564833) (lf 113260637093966) (lf 1564833) (lf 1564833)) (node (lf 1026930679425286276) (lf 109963377279030) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 7584161895) (lf 6936741460621285212172) (lf 7584161895) (lf 7584161895)) (node (lf 3506487) (lf 7969885260326791331908) (lf 3506487) (lf 3506487)))) (node (node (node (lf 2885787659) (lf 3187075) (lf 2885787659) (lf 2885787659)) (node (lf 96218744414351) (lf 864776894657429532) (lf 96218744414351) (lf 96218744414351)) (node (lf 999912930287337614) (lf 860280996711710732) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 2007157) (lf 8560136008302017871892) (lf 2007157) (lf 2007157))) (node (node (lf 1204243) (lf 107214866432044) (lf 1204243) (lf 1204243)) (node (lf 101717107859607) (lf 918833285130780716) (lf 101717107859607) (lf 101717107859607)) (node (lf 8191327264458147414166) (lf 1004410480452206634) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 2056435) (lf 8560280133385698639910) (lf 2056435) (lf 2056435))) (node (node (lf 6107389979) (lf 864793393975787578) (lf 6107389979) (lf 6107389979)) (node (lf 12953559227) (lf 1116988373153251374) (lf 12953559227) (lf 12953559227)) (node (lf 876647) (lf 111063492853834) (lf 876647) (lf 876647)) (node (lf 3227907) (lf 8560172056890246201400) (lf 3227907) (lf 3227907))) (node (node (lf 270353) (lf 1117010368419266646) (lf 270353) (lf 270353)) (node (lf 7896134315035445444742) (lf 981886979388637242) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 7449960523) (lf 9002839847275296391180) (lf 7449960523) (lf 7449960523)) (node (lf 3227973) (lf 9003002007648207601732) (lf 3227973) (lf 3227973))))) (node (node (node (node (lf 1204357) (lf 3162451) (lf 1098997064119550032) (lf 1204357)) (node (lf 100617059360903) (lf 1116971880478507024) (lf 100617059360903) (lf 100617059360903)) (node (lf 99740291179273090748661770) (lf 1080977173689270350) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 1876173) (lf 7969939272735994298380) (lf 1876173) (lf 1876173))) (node (node (lf 80999653353768227677749252) (lf 878304191582781456) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 133602945179827) (lf 7084387479601361141788) (lf 133602945179827) (lf 133602945179827)) (node (lf 63228026216531) (lf 1004396185324437524) (lf 63228026216531) (lf 63228026216531)) (node (lf 16577880279) (lf 8117540251321749930004) (lf 16577880279) (lf 16577880279))) (node (node (lf 10182981046450943836164) (lf 810743601377476654) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 106115288719541) (lf 105558753935404) (lf 106115288719541) (lf 106115288719541)) (node (lf 12765696388745191374922) (lf 1004423675128807474) (lf 12765696388745191374922) (lf 12765696388745191374922)) (node (lf 2007261) (lf 1044928579018293290) (lf 2007261) (lf 2007261))) (node (node (lf 85837127663781805736280076) (lf 918839888039215168) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 11806492703664705601592) (lf 963880283500363828) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 1876069) (lf 1099000918718709842) (lf 1876069) (lf 1876069)) (node (lf 3473693) (lf 9002983986652628320312) (lf 3473693) (lf 3473693)))) (node (node (node (lf 172037) (lf 3408225) (lf 172037) (lf 172037)) (node (lf 10994736881380184383498) (lf 7600923328666862616592) (lf 10994736881380184383498) (lf 10994736881380184383498)) (node (lf 51132458688525) (lf 981896874993287244) (lf 51132458688525) (lf 51132458688525)) (node (lf 1974385) (lf 6789167512429386874900) (lf 1974385) (lf 1974385))) (node (node (lf 3154255887) (lf 783715955829489692) (lf 3154255887) (lf 3154255887)) (node (lf 7852204085) (lf 1080973872201596956) (lf 7852204085) (lf 7852204085)) (node (lf 51132995624981) (lf 1004396186532397094) (lf 51132995624981) (lf 51132995624981)) (node (lf 113643749955258445950943288) (lf 9002812839971183280166) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 1237127) (lf 819754099167117364) (lf 1237127) (lf 1237127)) (node (lf 103916399648939) (lf 113255335444524) (lf 103916399648939) (lf 103916399648939)) (node (lf 1810525) (lf 1099000916973879352) (lf 1810525) (lf 1810525)) (node (lf 2105535) (lf 7969876243231931924530) (lf 2105535) (lf 2105535))) (node (node (lf 8117414157133615939724) (lf 13423370324) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 1630403) (lf 981883680853753908) (lf 1630403) (lf 1630403)) (node (lf 6912794663) (lf 8559955859918876213260) (lf 6912794663) (lf 6912794663)) (node (lf 3309867) (lf 990895278289190972) (lf 3309867) (lf 3309867)))) (node (node (node (lf 11208351879) (lf 3178869) (lf 11208351879) (lf 11208351879)) (node (lf 25841409253391) (lf 9150512881256066826256) (lf 25841409253391) (lf 25841409253391)) (node (lf 13758931085) (lf 981902372551442516) (lf 13758931085) (lf 13758931085)) (node (lf 7986896947) (lf 7748461254658811691028) (lf 7986896947) (lf 7986896947))) (node (node (lf 44531361898509) (lf 107212853379100) (lf 44531361898509) (lf 44531361898509)) (node (lf 1098981675520925874) (lf 8855419025868775440412) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 102762974726248130400632852) (lf 1004418176765280294) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 141303956185273) (lf 7969876236634862157862) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 14563942549) (lf 864791194952532022) (lf 14563942549) (lf 14563942549)) (node (lf 35738222026781) (lf 7527082325669036064814) (lf 35738222026781) (lf 35738222026781)) (node (lf 1827035) (lf 1004423676336767044) (lf 1827035) (lf 1827035)) (node (lf 1056881) (lf 7453331383668640809016) (lf 1056881) (lf 1056881))) (node (node (lf 1564827) (lf 981897981551394894) (lf 1564827) (lf 1564827)) (node (lf 47834057990151) (lf 1116992771199762486) (lf 47834057990151) (lf 47834057990151)) (node (lf 136905372803303) (lf 8560054939110678544396) (lf 136905372803303) (lf 136905372803303)) (node (lf 3506491) (lf 945863679390908484) (lf 3506491) (lf 3506491)))) (node (node (node (lf 10403029131) (lf 3383707) (lf 10403029131) (lf 10403029131)) (node (lf 16174817455) (lf 85767544471580) (lf 16174817455) (lf 16174817455)) (node (lf 5436465229) (lf 860290892316508172) (lf 5436465229) (lf 5436465229)) (node (lf 112434528969722038816768052) (lf 8117450179329202356244) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 3422773267) (lf 13423370284) (lf 3422773267) (lf 3422773267)) (node (lf 7010591510958326464662) (lf 981883680853491756) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1777753) (lf 122606955659306) (lf 1777753) (lf 1777753)) (node (lf 16846315739) (lf 7969795174040592597034) (lf 16846315739) (lf 16846315739))) (node (node (lf 14698127515) (lf 918836589504331834) (lf 14698127515) (lf 14698127515)) (node (lf 106115557138589) (lf 819754093865517108) (lf 106115557138589) (lf 106115557138589)) (node (lf 13060808272824844976194) (lf 1004421477716131914) (lf 13060808272824844976194) (lf 13060808272824844976194)) (node (lf 3482023) (lf 8117459206319666413624) (lf 3482023) (lf 3482023))) (node (node (lf 12953329821) (lf 1117024662070427760) (lf 12953329821) (lf 12953329821)) (node (lf 119310502125765) (lf 963880284305670208) (lf 119310502125765) (lf 119310502125765)) (node (lf 7181262891) (lf 8560136003903971360780) (lf 7181262891) (lf 7181262891)) (node (lf 3162439) (lf 9002983994349209714758) (lf 3162439) (lf 3162439))))) (node (node (node (node (lf 1204359) (lf 3408215) (lf 8117540285406610391122) (lf 1204359)) (node (lf 1035927981531652258) (lf 7084360451406527102992) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 113813212455051) (lf 131954818023508) (lf 113813212455051) (lf 113813212455051)) (node (lf 7584210991) (lf 8560262104693537964044) (lf 7584210991) (lf 7584210991))) (node (node (lf 86321394720907) (lf 918823943845543952) (lf 86321394720907) (lf 86321394720907)) (node (lf 8929061900174174208146) (lf 8855274910680699322396) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 120410953375891) (lf 1004410478975811604) (lf 120410953375891) (lf 120410953375891)) (node (lf 16577650871) (lf 9003001981259928535060) (lf 16577650871) (lf 16577650871))) (node (node (lf 10182981059645553156100) (lf 878307492130979886) (lf 10182981059645553156100) (lf 10182981059645553156100)) (node (lf 136902151184567) (lf 112163608428588) (lf 136902151184567) (lf 136902151184567)) (node (lf 121510733439179) (lf 1004406083345154104) (lf 121510733439179) (lf 121510733439179)) (node (lf 1153058959936684220) (lf 8560280135584721895466) (lf 1153058959936684220) (lf 1153058959936684220))) (node (node (lf 103914386186381) (lf 107215269298240) (lf 103914386186381) (lf 103914386186381)) (node (lf 12953559225) (lf 7600977391653600460852) (lf 12953559225) (lf 12953559225)) (node (lf 7852564549) (lf 1044957723592818776) (lf 7852564549) (lf 7852564549)) (node (lf 3490079) (lf 7305793462074738245692) (lf 3490079) (lf 3490079)))) (node (node (node (lf 1220741) (lf 3514795) (lf 1220741) (lf 1220741)) (node (lf 129205167022219) (lf 963880281084444688) (lf 129205167022219) (lf 129205167022219)) (node (lf 51132458639373) (lf 9150548943038434689100) (lf 51132458639373) (lf 51132458639373)) (node (lf 1657395039200723024) (lf 6789203541226405904404) (lf 1657395039200723024) (lf 1657395039200723024))) (node (node (lf 5301985295) (lf 819744752848519196) (lf 5301985295) (lf 5301985295)) (node (lf 7852171285) (lf 7896125283639350624284) (lf 7852171285) (lf 7852171285)) (node (lf 51133264076869) (lf 1004403883113906214) (lf 51133264076869) (lf 51133264076869)) (node (lf 136905775554777) (lf 7969822193439333613606) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 14429642899) (lf 109964250480692) (lf 14429642899) (lf 14429642899)) (node (lf 138001394393259) (lf 1117005965339246636) (lf 138001394393259) (lf 138001394393259)) (node (lf 51133398294605) (lf 1004418178241675324) (lf 51133398294605) (lf 51133398294605)) (node (lf 2056383) (lf 8117459203021131530290) (lf 2056383) (lf 2056383))) (node (node (lf 270351) (lf 131954818703472) (lf 270351) (lf 270351)) (node (lf 11953940565911115702338) (lf 9150548929844295155764) (lf 11953940565911115702338) (lf 11953940565911115702338)) (node (lf 15638257831) (lf 6789149493632830849036) (lf 15638257831) (lf 15638257831)) (node (lf 3506479) (lf 8117513251714218213436) (lf 3506479) (lf 3506479)))) (node (node (node (lf 13356032135) (lf 3342709) (lf 13356032135) (lf 13356032135)) (node (lf 11142328850567594852366) (lf 1116971880478834704) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 44535523139655) (lf 1117024657037197396) (lf 44535523139655) (lf 44535523139655)) (node (lf 16443662547) (lf 9002839851673342902292) (lf 16443662547) (lf 16443662547))) (node (node (lf 10035389081661512728588) (lf 1080953531236483100) (lf 10035389081661512728588) (lf 10035389081661512728588)) (node (lf 1499191) (lf 109962840096812) (lf 1499191) (lf 1499191)) (node (lf 12618104419557713788998) (lf 1004423674323501094) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 9445854497302812229816) (lf 7969903258232626429990) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 1515681) (lf 918841538581725238) (lf 1515681) (lf 1515681)) (node (lf 35738221977645) (lf 9150395804158429397038) (lf 35738221977645) (lf 35738221977645)) (node (lf 8657772625) (lf 1004413780866187334) (lf 8657772625) (lf 8657772625)) (node (lf 2105585) (lf 8117414170323392626744) (lf 2105585) (lf 2105585))) (node (node (lf 1826967) (lf 117660831105108) (lf 1826967) (lf 1826967)) (node (lf 118211393167559) (lf 864793388674187322) (lf 118211393167559) (lf 118211393167559)) (node (lf 136905372803273) (lf 6936804511016068513804) (lf 136905372803273) (lf 136905372803273)) (node (lf 3408193) (lf 1098986069003206724) (lf 3408193) (lf 3408193)))) (node (node (node (lf 13624270987) (lf 10939293740) (lf 13624270987) (lf 13624270987)) (node (lf 16107700398) (lf 1116978477548273692) (lf 16107700398) (lf 16107700398)) (node (lf 5436465169) (lf 1004413776973873164) (lf 5436465169) (lf 5436465169)) (node (lf 16712114405) (lf 9002902902068126203924) (lf 16712114405) (lf 16712114405))) (node (node (lf 12013707411) (lf 113260637044780) (lf 12013707411) (lf 12013707411)) (node (lf 9076653868811560468630) (lf 864791188308672556) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 8120901717) (lf 1004423674591936554) (lf 8120901717) (lf 8120901717)) (node (lf 16846119099) (lf 7969822195638356869162) (lf 16846119099) (lf 16846119099))) (node (node (lf 14698111115) (lf 102265520816186) (lf 14698111115) (lf 14698111115)) (node (lf 864795044787683484) (lf 900822192135553076) (lf 864795044787683484) (lf 864795044787683484)) (node (lf 1876163) (lf 122609640030288) (lf 1876163) (lf 1876163)) (node (lf 3326221) (lf 8560199078488010473528) (lf 3326221) (lf 3326221))) (node (node (lf 1368227) (lf 7526974222785304559632) (lf 1368227) (lf 1368227)) (node (lf 15638012103) (lf 918839882737614912) (lf 15638012103) (lf 15638012103)) (node (lf 1925291) (lf 7969876222341210996748) (lf 1925291) (lf 1925291)) (node (lf 3195211) (lf 1044946171204337738) (lf 3195211) (lf 3195211))))) (node (node (node (node (lf 1335435) (lf 3277145) (lf 9003056058540317540434) (lf 1335435)) (node (lf 466983) (lf 810727103401459728) (lf 466983) (lf 466983)) (node (lf 8634058123378647646346) (lf 1117010368754810966) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 16175194319) (lf 6272640663966070390804) (lf 16175194319) (lf 16175194319))) (node (node (lf 112710479093893) (lf 89619862028304) (lf 112710479093893) (lf 112710479093893)) (node (lf 31339638579221) (lf 864776895999770652) (lf 31339638579221) (lf 31339638579221)) (node (lf 1089990970752647314) (lf 1004418175557320724) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 66528440295513) (lf 6936741474914936373286) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 12147990677) (lf 927837191689322542) (lf 12147990677) (lf 12147990677)) (node (lf 16711622837) (lf 131954818023468) (lf 16711622837) (lf 16711622837)) (node (lf 120410684874907) (lf 122607895183416) (lf 120410684874907) (lf 120410684874907)) (node (lf 1007735) (lf 8117396152626348228658) (lf 1007735) (lf 1007735))) (node (node (lf 121506840682637) (lf 1080969474624847936) (lf 121506840682637) (lf 121506840682637)) (node (lf 17248559289) (lf 8855355988668131672116) (lf 17248559289) (lf 17248559289)) (node (lf 16443580645) (lf 1099000919389798492) (lf 16443580645) (lf 16443580645)) (node (lf 3260709) (lf 7969876248729490063420) (lf 3260709) (lf 3260709)))) (node (node (node (lf 13221666949) (lf 3309923) (lf 13221666949) (lf 13221666949)) (node (lf 1053944578863022218) (lf 918813494458548240) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 121509793849541) (lf 981897974504915022) (lf 121509793849541) (lf 121509793849541)) (node (lf 1974511) (lf 7969795161945964691476) (lf 1974511) (lf 1974511))) (node (node (lf 13892722831) (lf 864780749122306076) (lf 13892722831) (lf 13892722831)) (node (lf 103915996995733) (lf 927827290783072284) (lf 103915996995733) (lf 103915996995733)) (node (lf 48933972254741) (lf 1004410480183771174) (lf 48933972254741) (lf 48933972254741)) (node (lf 136905775325369) (lf 7231970444888118886438) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 1237141) (lf 107214463991860) (lf 1237141) (lf 1237141)) (node (lf 7010609527555859234970) (lf 136347495596076) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 6241820701) (lf 1044940129527726140) (lf 6241820701) (lf 6241820701)) (node (lf 1958111) (lf 1098976173398556722) (lf 1958111) (lf 1958111))) (node (node (lf 10551816850932691550222) (lf 963882483530252364) (lf 10551816850932691550222) (lf 10551816850932691550222)) (node (lf 97926681115943859833552900) (lf 7527136373262611120182) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 16577781927) (lf 747674509326467084) (lf 16577781927) (lf 16577781927)) (node (lf 3309875) (lf 9002983988851651575868) (lf 3309875) (lf 3309875)))) (node (node (node (lf 1646725) (lf 3449251) (lf 1646725) (lf 1646725)) (node (lf 16040452267) (lf 783712100156801052) (lf 16040452267) (lf 16040452267)) (node (lf 12322920481182758551566) (lf 122610311200831) (lf 12322920481182758551566) (lf 12322920481182758551566)) (node (lf 16846315731) (lf 846758099175309332) (lf 16846315731) (lf 16846315731))) (node (node (lf 1187983) (lf 98966985670700) (lf 1187983) (lf 1187983)) (node (lf 93696104730989123407757334) (lf 819754091852234796) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 135804250415315) (lf 1099000915765919782) (lf 135804250415315) (lf 135804250415315)) (node (lf 2056315) (lf 9002956955159259398182) (lf 2056315) (lf 2056315))) (node (node (lf 972878685320429716) (lf 981891933365026870) (lf 972878685320429716) (lf 972878685320429716)) (node (lf 11658630518499585720364) (lf 918829987132964910) (lf 11658630518499585720364) (lf 11658630518499585720364)) (node (lf 1585337443753263136) (lf 1004421477447696454) (lf 1585337443753263136) (lf 1585337443753263136)) (node (lf 17248952513) (lf 882806687403638840) (lf 17248952513) (lf 17248952513))) (node (node (lf 2214830097) (lf 131954482479188) (lf 2214830097) (lf 2214830097)) (node (lf 127008023109831) (lf 927851486883987514) (lf 127008023109831) (lf 127008023109831)) (node (lf 1117020816129425608) (lf 7748461250260765179916) (lf 1117020816129425608) (lf 1117020816129425608)) (node (lf 3522881) (lf 9002956971651933814852) (lf 3522881) (lf 3522881)))) (node (node (node (lf 7453250302387237781643) (lf 89619861700624) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 16107700368) (lf 6862999529118679597084) (lf 16107700368) (lf 16107700368)) (node (lf 62127843418129) (lf 972882532268441612) (lf 62127843418129) (lf 62127843418129)) (node (lf 2023543) (lf 972858889278717972) (lf 2023543) (lf 2023543))) (node (node (lf 12013756563) (lf 117658683621420) (lf 12013756563) (lf 12013756563)) (node (lf 66524279136309) (lf 1116992771199516716) (lf 66524279136309) (lf 66524279136309)) (node (lf 16711885015) (lf 1004406082942500914) (lf 16711885015) (lf 16711885015)) (node (lf 2056413) (lf 846770193803214890) (lf 2056413) (lf 2056413))) (node (node (lf 18143888187405) (lf 981886984287633466) (lf 18143888187405) (lf 18143888187405)) (node (lf 516151) (lf 7527136372163099492404) (lf 516151) (lf 516151)) (node (lf 1892547) (lf 122610311200848) (lf 1892547) (lf 1892547)) (node (lf 3490065) (lf 1044936275599687736) (lf 3490065) (lf 3490065))) (node (node (lf 368645) (lf 8855139796094808195088) (lf 368645) (lf 368645)) (node (lf 15638143177) (lf 112163608494156) (lf 15638143177) (lf 15638143177)) (node (lf 16846250155) (lf 909804095912099852) (lf 16846250155) (lf 16846250155)) (node (lf 3391821) (lf 8117540281008563880010) (lf 3391821) (lf 3391821)))))))
set_option maxRecDepth 524288 in
private def p32653 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x21c58b5101886a10cc2148fcca1ff1cc439386daa1fb04cc27447af875217bc3d790fb80d608ba3f5c82b0fd543e6075802f056e12d484490f7a0fe044a3c3c82b0f0d04be0fd812f01f6086c2be8294a1eb0e9421b8185089a423c879c7ed0f131f4c3c4504f8b82413a878c10b031943be2ce85b7015543b639b8733042609aa875c4f70ab943a630b876ea1cf185c1c080af04ad439630b8636a1c71d3c240855ea1c3418c3cd50df8c9a13040748113050e43763dc8782a1b702ac3aa8744a1b30ebc2a9855107d9435e35e86cf0e894356035822c8f73219c3dc50d38206128216ec37f05b9429e1bd90a6a1a30ebc02880c907d908660fb805704c60862867c0730835433624084751479432e3ea90c990de1eca863c55f03164316417878d90d61e32852c6832149430e834880281571ba4373858c814f029c00680aaa18307dc10c50bf80e61072827c1f7209d42f62cf86c90bb542ee0b28514a173185c104825888d3154c0648468a16f01cc20f50b58b3a17d430850b383d2429c858c55f215b1f7441ac837106942ae1bf8301214f07a41ca50a586fe082430b8259037a0b7a850c6e502ce0caa84fc3850dea426630d8744a127198c08182948367194c2c686890cf906c60d881c10365423e15384c901d20452841c0790b0215fc2bd824102e2009a2b6c56d21311fd607b876b807606840914769819a09e236ec6ed0e891b6636e87290db115b684f87690ada3dd40398de11ef610cc3b547a98fde1f8a2b6c56d0ec710947bd456d8ed2168c7c787a90c963e0c2b6856b00ca00742c785770aea423c3f187630fea1044282849e8f531da42d28f6321061ea477b807100fa42aa3d4d083084616947b190a50ed2019400e800d0b463e3c2c785790aea42847aa8243215e1e6c3b187a9214e378403980e31eea02ac21585ef1f1608bc0d18325064e0b5484950a7a10616948538f62a14342846f090a788663dea850c423001a01cc0718f75015610ac0d38f8aa10716947b183a50ed2019400e80150b463e3c2c785770ae2349484787e30ec61fd441d876b1bc201cc0388f751dee17bc2b78411081e16b428284551d6e16ac7b683ed0af215dc2ba85710436127c843476b8b1e168c7c787690b4a3d8c84787eb0ed61e84852801521423dd485687e30ec61ea403280150af215c412285ef044208b48418eb6a143348c692807d00f601dc77b824521124234728508f874a0eec0168de100de423a841c24d04311da62d18f8f2142420c3b4909ea12b131c33850838af215dc15b82a51ca23c7401b80f7004d1da63b484230b463e3c2bb8573212a1e6c3b1880f214e00d401b8de11ca210b421b84c91eea3e2c841841ea14f42543d0876b0fd600cc1d290a10b463e3c2c785790aee009c8538e5109920ef2855cde1085a3dd2853c7a10ed61fac1d285a31f1e163c07c8f8309620ef284ac769084600cc850858f040a425477b82451bc21e1601a80e301491da601983a52142168c7c78769006a00dc6f08e51089a1fac3b587a1211209148564769806642842d18f8f0b1e15e42bb802721561fa43f587690ed61e143d090a7215b425477b50a7806642b40738d231a4a42bc7aa82451bc2429c0718e5101420adc264817d022942b61029089054a42b472850af8566090c10250ad81ee3c72855c3a5089a0efc72884b101f23e0a854c1eb02bd429e0ce81a101e6037405050a58066427a0ccc0a1032206640ee50a38c5e09e20cec19d01c20282850c04b04423ada84fc5a51ec542562bc85710442425284ec76910a619c284dc697027a0bca84cc59d1f19425e3fa88670fc5425675b825b0431424e14b8f1ca12300540068062a11f0e942268e511a4634941dd802d1bc201b4846c14b027e0772226c597006213241df43c9889a0f22321c6430c7a1d12845c4b501d60452844c599056e0812843c697027a13a2842c1e3037e15743ca886f1059420e28285171f060eac32580eb0929420608a907f8f3e41f64218784a0f71ad43608744a0f31acc42dc7c110de216a83bc6eb0a5105360a6814103b941d61d683f9078d41ce038825b047903ce07a80f303b911a63158468a0e3154c315846ca0df07ec1619040a0db1934143506b8aa611a2834c86f1089419e43387f4a0cb0eb41e447ef8ec61fba400c8491001416e1d6905aa0c7219c3d447f18fe21fda830c13303b920463b48810a0bf16ac1e9484188960f223b2c76510811ef63b487bc8fe31d943f8505d875a0f1a3d7c40f0f761eba82dc5a707911fe607b81228f771dac3fc47ab8f7621643d5505981f2048a06dc0db20af20cc3bec8490ef904d609c8135004d4156097812d004d414e375816f0a51414605780d8a09f015c10d504d8a9e104c234439386f60e4a825c61708f641263a781e7208f157c3b7c8330ede211c31b4bc1860e0c2c17e8bc0a08b0d445eb4a5194ae13d45285043a086128c25b8f60a0873d8c2558f82a08303dc32c8294a07f070c0e581aea07b05ac0b7841ea07706540cd81dca06b07140e681aea06740d481d9032a05b40b4154829d1e4940ee157829d1e5940d61549034a073121c4df50378a0e2702819d033206b0acc1508f22a0673c641528f5aa0631204518502f88fa28e2816cf1b05423d42815c04f00a60772814c03b0245409e25284b71d11) (ReplayFast.packedGroup 6 0x1240ee512d8b3a176a893c4f11765449624080db21c544560df883ca223035c31b87818f02213287ac61f08d543ce2cb9170a1df210c2b750eb8b3a44da86ac3d709d5431e05880d8a167040c3318296a15f07ec892419980760662855c3b322594296299904aa13307dc8b941b58d0206d2847c387222942260fb9126a0e7078c863505f860a429276fc1f71dbd21d676690f290e71d2c875487186f642ca437c54f229921b637490988f5f01ac3d7486b83ee44d2434c381222104be098812e90cf07dc877485f806243d242cc5ef21a9214e1d3905e909300bc84448378b3242ba415c7532155067601a819c904f00c484747e183f241ca1cac37b0729095e1c0825687a30e9c1e843d5874e0f5216fc37f05bd09661c0825884a70e04129440f8752103a12ac38104a90e461bd8390871f0dec1c7438d86f60e321ddc3a507750ede1d283b6877f0e941df44938756124a1e9c3a707a51e563f087948fbf1f843ef47818fc21e020dfc837037d1e4641b8790901320dc40447d3906e209a3bfc8370efd00263e980088f471f4c3d147778fa61dda3bac82b0ee9211e4248846900f212440347b590921ed23d3c8490f4d204e42f88129033217c40c482390d6208a3ffc86b0ffd1f2e43587ca8f6321ac3d8483b90de20ea3b6c86f0ed920864378820902b21bc40a480390de200a3e4c86f0f911f0643787c09087210c429481f9086207a3e8c8430fa120a642c8828901b2164406477390b21dca405c86910151e6643387988ec3219c3b0480f90ce203a392c8750e4920fe4388724907b21cc392483b90da1c922b7c83d0add1e6641d856e8f2f20fc2b741bf8f2e06fa3cac799037d1db63ca81be80131db400447678ece00223b0c761001145b601f906486570df4195432d86fa0cb2206c3a9081910461d48410892b0eac24a5027897e409a8b2c1f922d921061d68840a2b3153c8b2514383d24562894c38522850f1e1d683c6a0ef153c83b511987064462891c1f722450f261d683c8a1fb154487e511b870a446a887c09d221d444e1d99128a1f70c6c88950e383ce438a853c753214d43b62f790fa818b031487650cf8762433a869c66321a542de1d890b6889b0e9422650a186fa428285fc3b1217d45e62d09074a0a71524829426b871209aa236c55308d908e60fc8238847b07e411e423b83f208ea1e2c3ad078914962a7852487870eb41e144218762108220dc3b1083510661d88418a08307ec82044678aa6119a232c55308c911ae2a9846a85e30e1c17842f5870e0bd217bc38705ed12661d98498868f0e141a34341870a0d0219fc385067d086e0fb821a842f07dc10b421d83ee087211fc1f9047d0a460fd8290852b07ec14a44a18766128224dc3b3093508560fb821487d70ebc1f544ed8aa213b2275c55109d513a62a884e885df0e1c17742f3870e0bca14cc1fb05310a4e0fd8292852f07ec14b424183f209021f6c3af07d90fa61d783e887cb0ebc1f243e7875e0f9a20ec3b10839107e1d8841e893f0ecc24f44e58aa21392273c55109cd0e861c183a0a09b187c826452d8a9e14b2294c54f0a51149e2a785268a57153c295503d876240f28b1c3af22c5456e18c915aa26713f4899512187664482884c1f92211421e2a89086a12707ec849509b870e426a8bbc03f20b508662e08218a2eb03ac552517382663b7a40dc83710351f0e42f87c2a2e319bc8b7c3bd0fd62152769c0e9154938a67148ed2a2db097403a823ca2d71e1c42a51698b7e16dc36a48418b4a21028b3c6030c1216328b2c17720ed458e02b85c107d945860fd86ed0dce0a628afc0c50182009a1dec3a5077945762bf801b2181456e1c3868d02620bca8acc7530ab9433623d90cc9d9b3b3425384c1097a39aa8abc34f22a53b3676684b5096239b2766ce8709923f6224ec3b3093938a68ab8e2909923b328abc4b5096238928aac35b22a714fc8975133826644ca8a8c1e1069e058c0c6514f899212d47ee514d82ee02e40ee41b58e96451c2438821104621bc435882d102e43ac0da84d8a29716742ef51498e9613dc29f91390f27078c41c818d0fc21e4a897c1e9225d451e0b386e5228b121c28951438dda0d021e3c039078d45062a88502a27f187430d858ca27b0e1c09882eea27720c442ec85f10b944e60f1853f0ab944de2db85daa26b096c11d50f39ce63f8c2548fde96173a5c7f384b320392a961d28031022643cc1de449d8cc6127254ccb0b154a2a641a68a76a267154434983dd09d53b7e2a8904f22461a4c2754ed39c5a3b7c2598ed2a26332ac6c784b31aa91276081849ca25f1d4c2ae90ad07252f6e4d1834f13112c2e5ed8b15069e2c2a1e4c03d07910d0e1c28342a25b127c24c813709fa13aa895c1eb039606b2894c0f9093d449e88f9122a24b0a64013823102ea0d12891c04b043544862a785510931447e2df85bb0e892f6e1aa835b17b544761d980f90939446e3768342a1331d5c84c51198eb20e8288bc3b3093940ee39e873b2075445609882f4a2270e0c0f98371074141a6057837f0c2e1d3c24090b90c721ece83487b2a22302bc12c510f83da0db42a5910a868b0e141a2510d870a1bb41a2510b82da06ba884c60100fa08fa115c0670455441e31486250b1913e626884f887730e941dc510580ce08ba881ca31154e)) (q (ReplayFast.packedGroup 6 0x46a419687cb8f961f5a915c071245317dc11e5227a196095a8ffc36d23fd48960f491a8a3cf151c8f3521388de11f4519521182da446a900c6590cf947ce0b2853921e11f3e0b186e50a6a0cb43e7818e8bc720ec90145e18bc215c42f151ed83be120429f91eca3bf1d3c0f39210a39700d405051c3850642828d9c84b0c6d46b607b8290a35704f427551a5826613aa293c3b30762149a8d0c68505b946660ef8087222144960b981dc8f9f1e443e750a380760282820c13321a931e614082f2977705942894bb98776024c5d0c7770fd92e1e01e884096f700dc89a802695e73efc73184c91f3d289e37591a492970f6c23340d7a366035a4a4c35504523c0a06bc0d7144d21a622880a681af21a45dd80d708fa4662434c48101af46cc06b424b8262057a06bca2715e621a40f38949170e035c5d0824b02de05b45dc8b7b0a660d348d0424b81ae21a44a48b87208231e4579824b12960d345bd86ed068a01c4052803b176707ac0d64b57903220c24a5ca2703ce25245c380d7235a2e8206bc60d1776035c4a48b870ea631e40408a2703ce484a4a4cc790102289c06b826f17762a248d58a2710d231e404080d704de2eec5448bb31292252c43481ef01ae31e404f809920aa09bc5dd874f0706020451381e7239607742a991c281af21a463c808115e6289c5ab920123562d5c06b860d1775035e513886903ce31e404080af01ae1de48648af30496477c8738b7b044e47fa820cc790102289c43481e715e614bc8f9920121462e1a63cc24b10d22bcc8928b87244a37a41a68b7b02da1bb44a4894b23e606c463d8c79068609fc3ab87170cb2410431f91670d2a1d12912d125144e2bcc0458ba123fb183413f51f390d21d4c51381e715e6092c297854b0a9246842af8ba1069a20cc0458b7b0efa48040b686ed068a035c5ab8233046202c420f8469175544961258af3224a21a40f791fd1c1209247d75125944e21a40f38af30a5e152c5d0808b2402428e5ab826f224a2eea544c1e7224921a65798a2704962a2404390a3177621a45c3835b23e637a2911c59f0cf947ce30680a690d3428c5dd863f21462eec3ab8af3144e2a2404388690a8246663068ba0a147466485180a7144e1d3c2248469238546665798a89144e021c8f991991c1147ce5138a8923e62e848518af3010e077c29790e310661df406b80b1175648862228468a43f415c8f8521d904620ba90dc393031e48663c887dca42f02c406b5215a3c60ef2909c44908d22eac908c61501624442907c815105a1582906c13309d9482e32e8698a173185c85c87b30c6d48260b4816b004d481e32b911ca40b208c4025203908a18da900c1e7049602bc06b87790efa4324419855f0e3a095c113822916f647fe0b6910ca3fb14bc12581af176705bc5d951fb879611828f6d1ed21c5472e05680c9239644428fcc68f0e8947de202861908bd47d632e874496e7186412b47bb8fba20d42b047978f761e5a434c1df04960e0c1378b5715e602bc06b87790efa4324419855f0e3a095c4348227045208245bd8b730dda44341a081c103a244641728744a3e7077c0448541224947c605780d6a3df1ce413551ed90661df482851eb8bee08ea8f4c5a720b941862a89060a3ab04748ea51aba3562e825d9cbb90a622eca8f3c6eb02de46928f2c1e9234146468c886368f1f1d443c751e38f461fb28f0d0570ac1477e057822901ae439c8eed0c90ef1476e37284050a29476609a82f4a33f02dc230517d8dee14b2893c48123412ede09882f2972b18548cf47b1872646bc06b478fa3721e2e426863684ab20843c5424b84aa183412a834917421e3c1b9836d170e07a48d681e923521f5c3d88b9515e62dec23e846f144e2eac138861f017e11ac5ab83d704522edc89384350495449e893912e8f1f2e8412a83491512078c2a0917d23422e1c1b3827304de2bcc5bd8a2716ae02340b180af031e1e3c06b517d97422a242a08255069211f42378b95144e2eac139861f017e11ac5c383d722fa44ba8ebc1670a29475608c8026a3a716dc8e8c04b2181473e0e9815ea39b16941e151c982de14aa0ddc1bb0c2a117a8e3c5c107d5095612a8373236609fa12acbbb06922a2412a8b8703c2471c8cc91a0a34b104c295425595122eec1a4836715e62dec0b191c904aa289c043919903c6469212ac34917762bcc1b38b7b233209528e5c615175509560f1874f02c6157c41788350f1a063c1228254a3932eec8e3c4812366289a12ac7b70f9e212c196872104da18cc5ab822104a9470e8e18baaa38b104c23451c383ce02c48e0c6150c6e212c3bf80d8a37f05e437b852aa37b0f5c23591bb8e7213aa31dc8470c6b18ec38e8634a37307848dbc751072546d6329867ca36701845ca51b18452095a8d7c77f0fb946b68d091ab8a7a2eca8d4c7530725469e2348278a34b438c8d1d0c5031d46863a990b10725467e058845ea33b211c31c519b82c6063a8ccc53f1765465e03980a8a32b1bac295484d8fbe21328c9c7610fc546468c68560a31f44d4031518d906a212a8c5c61904b146262db9122a30f03643c086388f1f1df43c7481190221fa28c2d0e32307415c06c5181877645fe3f58796a2fb449c5db517b907620b28b9c76d1059453603a807d20d5036e0f3847d0116036c2af5135808e) (ReplayFast.packedGroup 6 0x195c88b50758b3e41d26c6c0eb070a0e1c93e82990cb2363285bc6790da92d2e9278b4aa12b15c42bd86109da719343384da18bea42fa6cac4c91da5337635280d699b3019c0494cd1870a0e24300807d048133262f7840e998316441538cc0998b1d4c2998870998319349464cbd8b82015c10e4cb9997232f46cc86a51b2932f635586a71b4132e66918d290d4634b2658c5d70da532b60d08716991717d485b4c638b4a41925a5ccd1191632c465e8b4b007e419465885a519792d2e6588cbd169600ac9434b4b884632c465e838507121694227844118c633145a58cc10bca17bc11d8cac9697318c65c8cb1197a16945a5829b040a165487b8cd8998301a46648cb1197a1e6c833840f08ae330466ac3f1078d32e69358245195932d61c4838304e932c692a8cd5196210c46644cb18066166c92a8cd519a2322c5a5829b1962130c66e82cb1972498c84a4cb18066166c6688c8b19622d2c14d83bf0fda1fa43d18843040a498c65c82c5059632d466e830d24ee19ba92acb4b053649549488cbd0b3600cc10287a10fd60eec9488cbd24e233246688c8b086610946318cc50076068c8cb527199a2322c9388cbd250300fc4205271884649545a5829b24af166c0199095840a1e843f583ba99a3425492b8cdd099232f42d28cd0a4cf145c85b4cd1a12a495c66e84c9197a13045c18cd0a4af425492b9281005e2d2c14d92670f421e1c942810ca4db01341f550f787fa0f1a84ad281005e2d2c14d909519aa43dc933d255005e2d2c14d82050b1e166c2ca8cbd19b2112c93c5255a4c61c5465c509587120e0c84a8cdd24aa499c4245255a12a337493b859916960a6c84e879ea12b00bc5a5829b07120e0c84a8cbd0b3649543d0820524cf49ac656824504ea038c6315255a50200bc5a5829b0f0e04540c39266a12b169c5c1925519a132c65a5829b24ea33642ca927124da00bc94082050f421e1c089926d212a3374658925799aa131425d8cbd24a2334284accb119aa49d466c859516960a6c938926d005e08143cf884324ee4252658d25719622e1c65e4cb199623374938926d09924a0a658ccb10e2632e292bd257197a4a3c948c03910814a3e631927124da041c0e381cf070633540d5818514cd4a3635184c10cdd495e6318cb11972495c21b871519a9495e93a8cd90b2a49c4936802f16960a6c10287a1196232e43f5844d0e223372658d27124da041c0e381cf07060d246588c630352060c5334ccd870a0e242fb8841001a0902658cccd24ae32c2666d27519b2333466e8b4b057a088c65a528b8b4e0f22666c34924ea33642ca8b4b053649c4936802f040a1e7c42181070cce49dc169927d199a12d4338526d99162d2c94582bb19620b149368cb8a51732d493a822319b149c69358cad048a318c1c4838324e14a262279064a50f113c63152858e2232e40c3870f19a94a0e1c18b0ea4ef193493b8cb0a50303ac0748ccd24fa32c293fc02f022549f61c2838724f7040c3318298a4f30ff41e15277870a0e1c324864b0532040c666527587120e0c939c64504ed45e601f9178a4af498c92b526f8f3a024a936d263070a0e0c9378b00a4c7090c9365257870a0e0c580926324ad49c60718274a4c70e141c49262a4df0c9c936ccad24d70e141c491eaa4d3019c04a479d8ee61e72932c6a301ad498e0388238a4c3169422583c2a4b7169c1e352518b4e2e0e1fd83c696972e0c658925116954966102866f10861e7a5c1cb4b05460a74645815119692d2e1c3838917062d2c1c28b6915be08a48f58caca4af0c9c656525387fa496a5c1d2591706498466881511916498c92b85950b32494a931c7430e7a12fc25d84a9098232f466a8ccd19ba169c01c8657078e41941f885472155495e5c181511916498c01792590d36495c089907d0f0e1e7c42a820524ca32c49348cdd0c9a19ba934c389070609d40718c630492499e3888cb8a4cb0e141c382930c9219643378cdca4c70e141c380e701d20a44658526182ba2e0e92c872f0e7a2e0c36b86d50a02498492d8cbca4c30e0c92b8cb524b21cbc39e8b830dae497c66e84c902a6322a92fc3011701496e2d083c6970732d492c925703aa1cf41c18301044633643638cd1170213c45be925b1705497632b9112a4b70fdc2755259a4ae0e1c1c180d706460c1465a5257a4a232c41c38383053a0a941508cb519ba32e419186cb19a21c4c66a92558aaa3322928c385070e4942929ccd90d923372928c293235a196464582b719b9493e1c38389249b012c10a4a3983ca1ec2392c7df0e4928ce51c848108ea28ca51cca3908ee303a8fac66123e9492e72682b71f01492604e81ed035d491e0bc86f70a5102ee05c80bb004d49160b581692487017402c8026a35f46bc1ca52178a6610142378ff48e47079c23b921685bf1a1409582de8c631c8c3185241984211d4608523f88ea2aba91ec1e302ca14d48d1d1a30ab91f3e0f187ce9b5b061c0c48daca47704f427652398d021ac291bc169035103f608080fd03b942be07f90aea46b2edc09882bf02bd48ce0b683690351293e23e846f149d48c61c2816d03b948be0b68344989b310c23b8a5694bb48bc52e8477189948be2408475149d48b631580c908d5468609591a0a3530a6c8d690328f971f2c1c947d783d208a41a686e502ce))) (q (q (ReplayFast.packedGroup 6 0x35826a9c65901ee0b0c14b45658b3615926a0d28b039207442a7917725c5344626884571879329e02285af07a5321e32592b0970f00f42d29288949315442a7849b2242005c2be90d890bf013486c48278aa2154c524448b8916321c2a8854f10be362c1d990d325c2126c89092e51a22329c00780e70c9215d46d182a7104e36742638d41089e2e1a6a0c4c720ca2e1e6a985971549209e153854f08a22e1c97a854d1aa605f42cb867122d6209a42fc48b190e153c6b18da30c96217c6ce8451170e153438a8d5302fa068c6a085970962329c15a8031255e045a42fcd631b464bdc6b98507095a217a6c0c47518a5358e3878d9d0916321c97b8d730a0e217c25784ab194e354c695c44f22ed217e2458c870a9e154c61f8d8108ee038c529448ba5ee35cc2a7808109161c3c6ce842f10be354c9728d8b0a0e12ac2298c2e949301341f883e690bf1c3c6ce85a325ee35cc9728d8b092a329c01f905d1da6128c0a98d96892b02040e481d10a9e041c0c281ab0a0e12bc564448ba5ee35cc034872d0e76368c42f8d9d25864b846c5848b2502354c2588a49005a165c5d5829b055e1f8c69581551b2e1b4c24a4a49a5c2362c9408d5309624bdc6b98599005629245d5c42d077d29262cc92e11b16192c84e448ba5c2362c524848b0922054c2a7872d0e76365c36984f518a912562a98a4909a2358c407864b25ee35cc1d484950ec2010486c85a902a21e64695840b0d4e0abc5d552c39b464b0c6538029010207240e8854f2602362c981907d0fd211346a9844b260b153438a81a8a60700a484587151a814c0697a85510a9e0ecc869849b1a22003c07382a71082044c6a9907d0fd2113297ac5510a9e132425a8d531b162104007849aa5874bdc6b984291b01217e42f8029005a329c9618d5290bf368c42f92c325ea4bdc6b98da31aa6130c29780810e6a114c95b52c3a5ee368c2d2803f25c2362c82e84ad1da735cc283854f0aa630fc6c0855508ae365c1f78d6290bf4bdc6b985510a9e329c0c284c710be354c1d68599056e4b0c08b8d8b0f0e434c42a8ed31a21217e263818525ee35cc217885f089a34443f692f30f12362c075810ea5f30efc8f18564a5ef15442a792f71b16154c97c8421003a126a97cd2f71b16160c89052f78a9e4bdc6458c86a5ef4bdc97c8ca6a5ff153c2a992fd80fa180421052fb8cb20a5a97cd2d7088a36046ce81530aaa365a97bc0eb00524b5c2208423088a354c6ce84b3030a043c83e87e907714bd69708d8a8837153c2a9841b083200342b99064816b1c742af40b3816602d43b052f38aa2153c96e52f1886e0efa3d8c47703ce02c43d84b73816e2dca977c3f525a529662a8855314b14bb62d2916c988f111496b4c4583c64ba42af4a49949218346234a49949231149765227816e186491352ed8aa201846004c458aa2153c2a992d71ae64bb462285331b3a4bbc6a98d81085216941e48c86a5df10946c04a499b0229062a8855325de29042378a48a5df15442a9847708fa3092976c46f1b0132266448394a5d71d3c24090e325d3463431c4c478aa2154c6c08a59a5d2311c23b8c1d00c22962974c5510aa611d42408c0b00c229228cec751071d32268ce87da98d7322463552e7894a4b8463e4c899912321a96dc0f9094132261118c7182a231b2635d2db1902321c2c9872d0e76318401884bf077a1fa44218c6b19121b4c3518c71056e035a638c6a3053619ca635cc61190e4b6c64084bf0062164c1de87ed0f1231ac3888c71056204540c392e6a5b74b6c6434c6b8aa2153c07380eb01d231f4635866309414b9e3878c82a5c315442a792e0a5cb195c89052e383521532970c0f909354b7e84e83bca5bb0ecc86952db8446057463652d998ea458c63252d78a9e154c96ac5f508314b4e02683e6a5a3018413f52cf8dee05e41a251c780ae471a966d13b0d614b2e1b5911aa47f48fc55452c98eb61b6a36ec7570db94376074864d054e044c86e8288a58f03f488b52c58b224a322efc5dd0bbe187c86b526380d210bc93152c380d203ac0c2842f0a0e04543c19067101e10442b58494a57717dc95d52c18b6a0fa2840c24921014afe249800707a94ade242852f256d4af6159824904094aee197823ea1170ad40c1908aa5731bac29252b78a4a141c2178c2ea56b141c61750f9848a43e2959c5f70c214ac684592af8f0e215433852ad84b648a2955c62f0c214206158818321020812954c5f508394a9e35185cca54b15ec86052a38c02107a950c25b2181056e0ad814903b94a7e0b7852ca53b1d3488a529b854a38f294cc2e104354a5e09984e6a4771a5c91d47ad809a0fb22b2c033040908be017832701d208bc3d690630f7a1e6c1448565040948061619200902320441df521b83c2486a94ac0f10ca21252947c38507062b84571834f14c121963ef8864a4cf4a3c1444447888e499a949c8650fbe0e5257ac74d07292b5657a820915a92da60be837694fb0e141c3838316d22dac1a78a7ca51f1ee44278670a50f1fb43c48112a13b42743f44c85990a32d293bc00f003a029293ac015014936360738d8c990b49dc071927519094a161c283870cb20af4149528389621a94337527784422d2a645c449191549c61c4838304f9498e2838410a4ab01ac2f78457081d1fc63f8840ea1ef) (ReplayFast.packedGroup 6 0x8846498c8d22c6012c01a80e300c6433e0ae84008813169486744078a9e154c2048407174d43662a7855300e61082867c03d20b9368e2a785530886433a6cbc54f034611442a64d6398d64a046394ce3848e062404a4c5b82a232da020c48b00824bfc62d8245191e05441118ce298b7010496b84230056122c2ca8d630fda0eec62d4d638a9e01042a985f508420074032800d25ae108c623802b09161ddc3d180950126362c0be80cd04460a6c6b18d9702a232940c48c949b2f0e5c8fe4d638246324a62dc04125ae11042458ba1992e088c0a88d189037115c653440d877e2e8404a43cf8b260eea048c683107501060208091079e00ac387824918b6122c2ca92e1081a206c6a0c7151a85206e3f4884302a2122c2ca92e10e2a34dc40d8d1698b74a0412487151a610f3e04883cf008131562fb823e879f4b84387848b079e088c97143cf8056122c2ca83cf18aa10343f687a31b160acc152871519fd31562458595079e4a046a38d4b260234041d480f10ca20a946c5879b0f721e6414485e50bde0c94673886b181b088465f4bb98bde1e62206cbb9081a35ac2588d7497732eac1df84331ad1206e32582af2505103621683ba879f122c1e781510819159e0f48753072a42b48a1440d8916088c1108cb6879f00ac2ca80f725e607ec940808103b615440e8854f0aa6458c206807f0446159c68c8d211a3a346c1d2842d00d200dc02583bb004e1f8c48288f9079e24022b3c2bb0e6a074417091ad0e2a0d12206c72d039217dc12d886b24520cbc0328015042a0b841d08275019a088c01585951a3234742168bb8808302442458c9b1ac601a42068567192e164c016842d07761f8c3f787b920ce327422b83d3194e103c0038041191a15ac2f285ef191e096c4358215064a0b5c1458c9105c2088c64946a1872e09fa34ec1c903a2153c982466b8e2635022b3cc9d0852115c22585510aa630945fe83fb194613c4611440d9932122c2a9855122c6088464640918102122c0e481d10122159c6528c9b0356303462a840d25de3262206ccab194a325c2618591005a4bc43f19067085e01a404081c903a206ac277866b081a115c64e466b9ac6130c2c8802d25e21fa442187e30fde0ea462d85510a9e141c2848c9f0766434c648864d0cd61a7435087990bce102c41e881b1b2e135c26c804307a5365e2a885530a6a2b026b1c5510aa616b42d58c8d22c63262335c64d0cd531566558ca5192e130c245872d0e76153c65186d30d46358c62a4c0d9956122c396873b181a328c36986a309724bd46b1c5351599312e29a8abc981b312c64f8507193a0fec6068827193130362a7855308ae3032625d1210aea2e0a2b3c0911896358c2b38da321b20fec6cb4a4b8a62292a6cbc72d0e76365c8a050d9a5c21cb439d854f0da643643fd85070946315286cc54f1b36361c25692b69b47312c0488d630ace4b840a985510a9e368c6cd8d8f09464b6a6d1c48b0d46361c25690d88acf368c0a98d6e892315ac2b392be879f12441e78760a5df15442a992ee9ac7054c6b151e188ee02c40f391e101b14c062a885530b5a16ac65f91631a89358e625809109161cb439d86d31ac6351c6aa8d4d0d4612e497a850725ef4b846a552f58a9e31526b1c73b01221cb43698c4b09164bd46b186a50d4605446924d5f8aa2154c66991631abd4bd62458d9b0e761cb43698d630d564b8e0a88d2ea5b7141c27a8c4ea58715442a98cdf22c635926b1cd631aea366c25b92e10a9e363c95bc50718a94abe2a8854f25b5358e01685930e6a1cb42a784c325e21fa44218d6318aa14d43358673159a1924326864b05361c5c1b68d091da703dc14b4d638986164c2a8854f01f21284324866a989702440158d9f25c23624325848b0b2235c40348c4b25da353c258842d0aa2153c2a98c2d185e308c1df84910816358c3f14c4b9896367a6cbc1550da9312e9708d891ae2365c6a785a518962e0c6c94c4b894e312a6cbc081076a114a688c5510aa616b42d58cd722c63582048c0810916365c0488ed31a22353c22992ae9ac7419c1d48d63081d4abe216802d0916164c9728d8900d20ea42a8854f0aa64abc6168c2f18460efc247849108161f8c6b1c7610f3201041e78d62a55f10b49728d89252a15442a78b29090e2c9a94ac2491b3b1c4469e4d119da601a49728735085e4a546ce8593005a4abc68883bb0fda1ddc29f809504924ac63888d369a2310bc0408d10a55f12ac95b4d9d885e4b940408735039207442a78d4b0a0e4adc29f8d9d15714a5604084529da74b940408d6b1ae2351c21b84ab08a634460e481d10a9e30bc29a8d9d1569024697292511da602446c98d89189635fc6c984f109ee34448b5c8271ac1344639685510e76154c22b8c4902a21b6a625cd7f0aa2154c4138d111ac1024697280911b0e1fee2aa8d76812345dc2a785530a0e43642518d7b0122209c6af84570902183462540919af601a48bb8423104e357c22b802b081a14fc3fd877701214366283854f0aa630fc86c855508ae209c6af50d98a9e15446278d7b09a2209c6ac4ed39ade368e6b885551ad1367638881ae9b2f4b9404081c903a2153c6528c9b0356327c2838d97159212ac2518c9724a2328a6cbcca503121c4464a4d8b8b2a00ac1024d738a0e4a526b1c5a921b2)) (q (ReplayFast.packedGroup 6 0x16b611185ad25ca057469045ad8b8a316c2c983a501d62a94158822302ba1c4468b45a98e9648f2248cc4108ee295222cc45919a61714248928302aa088c65b449188b2334c1d287bd092232fc2c98aa5055a057465b456fa4be2dba248c3a508b2334c086855319960eac663845707f63022246c5510a9e448424d8575001e417222cc10d0b8a15bc22c8cbf091a15442a98041250631949708da3199e331c26885a91815116608685630b8a164c019845925064bd41d384d1094a0ef43f187ef101e12443cc864b0ca2337c95f8cb288b300cc2c9856f021a15441d283bd0fd2210c2d68ccf09a2304a087c10f09f21aa40b281e3037e1db441e882d08b2157a2d6c5510a9e16b23dec5510a9e03ac0748ccf25ba32ca2d6c3b321a64b946598cc119bd15be2b7810d0796171427784008adf15bc5c38c648adf15bc2e28041020e0204225869c8b53115c665456f8ade335a246c039074a13bc396873b0b8a47a4369848d183115be2aa8cca891f21248708858891b337c3518cd288371cd40e8804b05c24a6419182150afa0a4c1cb841a880f1cb439d85c505360adc15882ad0546101c66f8d431a5e3454170815d0da60e5c1914407855a101c244d25102ba3462203c40725ca043415883a50912134495844898aa207f459c441b84b60d12203c2b10e2234ea1d2c40725ca0e9425f84b31b0e05741118d20874b101c97283a51a9612bc3878d4e880f16541d2810d074e158c2a8854f0aa6101c65f8d55056e12d46a583b321a6126c8908d0101ce007400b857d0c92160c2108d4722460b5c86082870f7a15bc12d85ef19cd101e0178595074a041c08683a70ac615442a78553099213148988d9f19be0ecc869849b22423454073801d002e15f43248583054610846ba8407050e0b5c10d44078f7e1ef43f5856f0776101c38a82d2874b16945c1803910820e92208c00f10810eae220841a874b0e9497283ab1b3e13046c943ab898e12ec6cd43a5874a12ec2578d86874b36242548d92845f112c335410d874a0eac08687111a65043611792d90b5215f42e28595021908be1d283ab0b5215f42bd85630b8a165486c8d570752330c2a8854f18b61f840178411056233a412185ef00d60814117879b0f4249fc3cc878725e6044c9868489091a2d02086c04108220ac40178249030608143d08787021910462a8854f01ce03ac250930c874b0eac97292db00c217142d69283261a03ac2a9855122c6209c65f92ef1abe12fc2c98031077a332c3f687890fc601341d585a90b0215fc2bd83a525b242043888cba874b171494180eb20ce00c42c983a50ac6436466384251a2232bc2f7806b0f32104424785071482114466b4d11806a075c0e88071004e08fc8e5810502fa0cbc08a82b11975217e0838c5a8feb068485143ab8b5215fc39685510e76154c2e292c30fea0eac8b192ef104e4b6c6af86d3197e1a8c25e8ccb106f154c0308c4c8feb15442a7864b0c9a4c34869927e8757330c96185910b5215f42bd85630b8a1fd441b804125064b6495790d9261a355c1d587990bde1f846744837a60e330c02592c30fea1ee415b8d11042a00bc2c885a90af6158c396873b0b8a096c67491711a8a05746af86d30d464a3406b88570f46217c41b82451a664b64071844f06ea029a8b8c02f0a9e154c1d284c90f3217bc6ab90d908324b642118245077e478c42447f58b22213c3fa82b7251a357c111815d2605217e42487f58b8a4a0c2d6c223260916a62d4927f22e24c1a2d4c85f1986012c0eb873b050216a4179821a8b53217c661912323a216a42ca82a30b5a0934661804b04b633a43fa92d921bf00d407180628feb00bc3fa45ad8b5200bc1518595049a330c2d692d904b633a43fac24500ce08143cd90630f7208b42b58d108b5b00bc15182d70b8a35640ae8d5f0802437c961928b0aaa35822d4c5c52621158e2e285a90b5a16ac42f856325061fd493f9301260b054498147f58b5216b42d5885f0ac645c43fa9302a2e3217c98a45638b5a16ac2b185a919860a8c156927f22e24c0a980c29d0ac549fe2a88553261d1fd62b1829b0b5616b42e2804125064b6414e82a91a061fd469945638b5616b4984856302ba357a688c2d705c2340c07482868ac716ac2d68d1124fe4b0c982856326014c162d585ad24fe4b0c2779305261216a4188882726154c56661917180964a622b1c6a30ac615a48b8527f8b5616b493f92e5261949fe98a8d11261216ac2d685690b5217144138cc32246012c94c82d71a0603c414387bf0f0e49fc9885315a602344498485630b8a45d4988c151250534462d585ad26224b0c9728d11261a129498053118b5616b42e284a709824c449864d118b5616b42e292e5261a12a425180411a224a2c96c531383461532988d2e1250545c60199170a61f340c8b18cb2a61b15442a98ccf22c6356a985d12319854c262d685ab260f088c98153058cce16ac2d6872d0e76171436992651abd4c0e2a885531a36458c65b52f5a5c2333a96cc5510aa64b62971c0710479358e94180411ac6320a96dc5510aa64b4a95fc1d70e7641bc0a882f4a56b15546694c71895610ac95a4c6b98d631ca62dd2830082122c111822118e2316c695803b0aa2154c8b180e30096018c95bc15308014a0e020848b0aa2154c6308b870446) (q (ReplayFast.packedGroup 6 0x4abe8f192aea6c301e40ee535f89fa469260ec4ef234a308427a8c1ca59b13dc966508589ea04ac842535d851a4b2c9adc1cb05e545ee8bd886ea10b14d40b29084a6b31ccc39584510e2d4d5e1ac91f28f5b1eb4200535591de23b42c6535384120b7a9a8c5b10bb94d3e00c83e8851f0c44147534d83ce11dc2b0530386124c0a9a5c57d0b0618b241fd1270dca20fa570d34b14c20d3c570534b86b20d2c532534982ea08f2878c16306a643c29a3c16d06d20a341a1534583ee07ec178483f904620fa9a1c5b10bb54d062f886108c47189c311533f80260084054533d8cd2042c0448db0a67707ec1d986630b194ce6485890d0b190a3e1478bb6a66f032c0ee52cd8e9619a429e92cca66b151c2955333841238a2998c1e32661063e0c7855aa663156c417808d0f1a106a98ac4eb262a1392997c07504794816893920522614cb63e182dca6572c642378b16a59b4b342ac5329890e40228e4c54923914c9e3a58560a64b02245345323851a426a990c13d05ed4c7e2a080891c114c7609584d88f271e4c2af50c58902431298dc3170da9431623a8a08831f43140c7531986c60a641684e0d9c161a94706531786ce0dc414b5315826e127a988c28d2595466e0f1835523354c3e295852502e6445a986c3570f7542c63a990b121a54c2e3a78560a6131d3c2ac50efa1de19c2983c74f25d21582982c0ff03b94c0e1ac927ea0af04f417a40d5a0ae035283cd07905bd4c061418f249e8f3a441518f46a57f03fc95f51498216452297cc2b709921fea5d4cba908ee289297ac05304354bc619085e0a56301bc95852dba1660bda96cc179068d4b0e02b90c0949b29342378a42a5830e4443286b2a57f0cc414b4cbb9ce232ec74c529ba5362bfc17d8b14a563065c05052af82ba051427547bb83d21eea950c335047d4a6e17f830915ed4a6607b8294a51b069c053527fa28642b486947bb8ea61eec869517b8dca45ea250c0fd094149e615d81a8a4bf0fdc02692c0a47b11dc59a513ba2761582032c065012548d603880a4a3ef00d405251e983da06a28f1c04d07d1477e32680e90511476e00a823ca24305a408250aba24242aa203c531080d338e0338ce2a10300ac84051ab88f2477a8cbc311246906d627a81b4a113493c8444cd38b62334a60dc0ff183521be0f1886e8ff7166c3fd441b8a6a106a8bbc0e323952eae0168baa8dbb0e1436e508b8052422a8b8c02d25e144c605b91f6a24f059c8ed512583ce449a87dc59b016543861ad91b8944f151c51350d38ea60e3a851c0bf21e9414e3ac90fa99b7153c829445988b2336a815c16d068d3a5601e8443232d368e2cd84c50ff508be25a822e9abf165c1de4d5781e6048a699c4170186119a694c697235534862d885b30e89344632c82bd0cf934362db92a08b43168493c4d0980aa0f9a67ac1cb038606aa674c5f90841334e2f8859d0b19331e2dc83e8998701440ee4cc185620a8471f4cbb8986132474a4caf995e0a8c15b8f3e995f4a6c7424c87990e3d2c15b8e40990f0a941518e9898bb2d2c110821f1a51310688f902b0435306e0e881cf166347d414b4ac18aa602fc0ee487183ee0ebc2e080aa90df14d42ae43d589ea0f52311c6230b19217e3a98870903f02c423c861508c1147603d851d083d1fee01992f88f7f01c411f47838eaa1b4a335c1f110de490c2a791248b5b07bc1d044958c2a4baa244c4a9098212fc3df8d54883705940c7440789e2451c90e855a831f078c0c743d58e9648e21e8c8390fbe429a117c02f056e321a021c1c903a2153c2e2848900864b941ea83d11902361c0208107045e06ac6c98185080e106c96b8d6e8837141c2178ab8880f17140208d93092a11046b743d180864b9420d83d1045e36221e8c5c510be1714086804307aa106c26885ad250603ac22585c525060e942b1810d00860f5420d85ad076a320c203802902261e0c22087ef1ae235fc22b83d08b5b15440e481d10aa619ac8bb81ab0b5a1fec560846f1afd16b62a88553184a35fc22b85ac8ff7320c2a88553011a35fc2378b308b5b4b5c6b8441b821a0f542e285ad0946134429785510392074420d8ac70356041c020869f8aaa31ea20dc535083516b697287fa883715442a784d10946313a1eacb87008717140218c5a816700cc1dd40438b5a1224086845907961714620840100864bcc32c80b301ce03ac1118d2105c20af414a40b3a5e60e942c98031077a1f943b287e9103e041c22c810d0ac62a9414d80b309f217340fe8d770aa6043e23a8b188167075c0e4841a808704341e585c50912310420085ad074a164c01883bd0fd2207c3f687890fc602cc55280b3074a043415180431a0d02ce07388271815010e62e880f0fde0e9c2b185510a9e4b9468484d109f20f441ea8c1b09261a7c05980430aaa1b840874c41874a16b42c9848918822e846864c4188b2012c2d683a50912164c01883bd0fc6418c2a7855325e619646c380eb154a0a6c15682b11a4a34ec1709299042a0a54149857b049a0074197842103fa33d442c8d6e88371a6c20d815e981703ac0748d08974303a41518aa494ab0c540af48278aa2153c32b84a08b5b16b43dfd2e51a9516b65d0810d0912353426883a50aa2304c08683cb0b8a1002244c2230b5a12223dec25b065e1aa68e8857b0475) (ReplayFast.packedGroup 6 0x1e40d752118b6a0fdc2ee51c98b3a15ec2f990d70bb531163a78c44a33f0ebc9ca4aa18a7e14c45504acf8a7e14c456750b9a0aa19aa82bc1f1023e49140d4422f8b3208ba0dac5310369307e30c919e851f1a441474bf98dd647225f7c69720ad2f7e2e092c2979b0db490845df8aa6177a5e4c38121712efe5ef8bef09e2307a5decbbf177a2fe25dfc301061a2f325dec305177d147e5e48305061a2ef215ec51f057a018433d939327a61ce431f8277276218a431591e3211e46949da8ee317de2f229dacf91258e2fbc9204bc997920c045f9451f80c219ec28f5305a4820c349cf4ce9859a1c44168467b8c7a4eea28fc5f100c20af49e987410e7e1ce49c980e303e2051c0a980592736037c31f8277278a0774314862b211e478c33d851f0c220f1c229451f8e7201ec674851f241919ee2ba867b05aa0b441b59304a7371c5438782d49dc7088c10f8ee2a72b16e42c652c79efe088475a50af9fc238542168ffe9f233adc1108f8c9d7b087c76e4eb984423af2625c4370862377261ccc4b1871307675c82211f210af631f82bc97df13dc5efcc1909ea304a5e2c37104ed2aa65918475165521361108e0a857b414c15e463384424fba15ed3c70e72057403093bb276a0be46639053234a18cc5548061178a1ccc395873f062242240ae9053109a4eec17c87330e56184c7628b03057a1c5c2978bdf0ace4e7a15ec733057a4e6c1a04bc58e720184663815d234a414c9dd93b505f22f14319c6130e7230745f781e90c664f7a5e2c36b06920c4439c806102ba414c554884d27764ed49ca93bd08ea2f12426c54b013a2132663c04d198d18ce92085cb0c652aa68298aa89dc33b64110900c95534d0455493c703da15e42bb87410e7e4da405e9245197705140ee4aa9a78e4d0433d85770aea1d04399873f26d202f455481f100ba05440a2831100b242bc0ee4aa9a6824da405e80610ae2169433d85790aee15d439c815d277617c43a087330e7e1cac38a82c503e24abc0a2866b06224b1c20c908915523a3460a8bff242e3022554cc7115523b8465d854117fd50167038ff3085a3f42a01c3d71a513a3643a8ecd097e129474650219bde09147824ec59f7a08847624ee19dc24082a00ca9f0a6a2fea9ffc4b9096e3f5a9fed10908a53b861108ee0a7f73b041108fb0a7f316941e3482980964f223f3c8290fcd4fde2158dfea7eb01ec28f817aa7e7091477f53f18492090c6d982211b9d4fbe80f84b31d314fb647e835b132d4fae25884c904423a2a712ce250442453c7f44cbb9c52088465d914f098a3fa2712ce25044239c28b7cecb04423f526ddcdbb044237ea339c597006213248b78672891f091424753e980e611240544aa995522abc2388aa697bf2f7c9f3c74f27cb1dbc98446338c664e9a9f1c74f208d4f7e9ef93a6821f043c58f539b84be09da426c3750e661cac9cd4633909a18ca8dbd3df236d4f8626183bea77b0be49de93e10f76078c54d53a5a74a30129f0c61327394f7e42693a0999301ac66453dd895212ec80e53db898212e42538e88a7b32a5c58953d7961e29bc1a78b069b6709241218db29e0337ac1228f00a7ab456495450afa15e0b4a963c7410e7e4b1a9e9c1f506e244629e8c5a52681271e4ee8475138d4ec62dd93b104c607d413b52158aca166c0199214a2eb165c8ba53cf9c8e395c2588e4ea79b0c341828af6954b03ac2598aa4a79712c487953c98b7643029e3c62b04ed4f162dd826321814f0e9e184c909663e229e1cf69096a3d829e0c64b0ce1425e84b840ea77f305c23a8c08a77b1eec5f84bef97de2fca9ddc5b1277316742ee5395a72a2fc2906d20d0a054eae603830d17d130461a793aa97d70c7c36b4bdf90be2fc25e2cbeb155230445e28bdf03c2172c1a7937aa76f008c0fd912902f5303e2378c0ea76b19e43c153b397fe13dc60353b184c609dc10b8371061e4462999cbc317fe4ccc5ad53af80621324879537f8cc64dfa5eac30310bd2c0e5818a9b161a0d545ea4c2f8a6a30ba581d3af06b60d3c58153af94d20d3454853ad89ee2ad29d5c163243546463a79190a71b03f424d52c18d024b0254bd38d14ea0d3454b53a98022007c054519188f646429cfd39f17e14e9e3a88394a74b11d45fe53a38cf20b529d0c7510c6d46368c68634a73f11d45f5539d8e9e46429cdc717059206c29ccc1e9272f1d4c2b090ad24494e5658f8aaf22aa305a319c7510c654e4e3958739216d4e4633c86d6a71f1d44319884d236d4e361ad834f16114d26894934922354e2e34084d69f533ea421884271f313ea67d484251f414c1698282989ee710b47b9513b8e9613d489d83d4a713072c0e9807f20a948e60dc832a90cb219491c538785623a129c2cf7f0d463e029c1cf7b201e1a948064f199c8a0a8c78c538183d2158206ac0d50abd410627e9040a6ff040c24f537da42628c29adc28d26b60d0a9bdc68306064b029b3d3671355063e0b1818ea6f30d4c5ea527982da49e41a153058e821cfc07d9304a6ef0a8479f53759e4a0a947d9537386fa45ea9b8c5b907d94dbe32c8294a6db02fc23352c18e9a4b025e8c6810d062f429b5c5b907c94da62b8936898e33fcc7e8900318e2402a5f7c4f517dd4da62b9862ca6cf11bc4d34b718d022dc29b2c06f00da07729b1c2832341))))) (q (q (q (ReplayFast.packedGroup 6 0x2962413c82725e6367c1528d0e8f53024c66c806919ee4bfc6b84065990600ac0599259194a353c197855324be35842cd8d4f1906153c2a98d7f0866214c1de87ed28221ea43bb8064994b154c641802b0166496492f8d6107fa0eac6bf88539ae2154c22b8b188f53154c066864514650cbe39d8553065e367c9728d89096612940208d9324be0ffc363920c865f132425893c1194902ce0598553065e358492f86a180860884245432f81660cbc6ce8cf6865f02cc3508043008a122c1978d4f00664bfc6b88d7f084a115c1e787a910a51a861978d4f0a9e1a846418d7f191635c466bc42508ae43ec3f187ef20ce329c66b85b700964304664825b19ed1a8694a80b2865f02cc5c39295190502ce1978cf70486091469e8c8319ee153c6458d710bde01ac6cf85510aa61a8466b9163016635825d5c425212e43ea059cd7f0a9e322c6b884570b322e1c6a78425212e02ca350c221043e122c693864501c61a82197cd9f274e166497f8d71292a45dc15b9267190601a41978d4f099242745d5432f8bee0adc017937d274e075c39d916b109e4aec66b886b04b64ab419780151a1a085424582f3258a525a95dc221043e122c693864507fa0e5c9c98276a2d74bfc6b883a90f721d8495d886b19ae01148b552bb864a0cbc1448d0ea4cf499ca4c92bb0fc2335aa4cc57b2576335c12d91d0a5770884929848aa4cf01c4a4a8d4f24ce4aec6875267a2ee367c9be93a709920adc2cc8c55064a499a9e0d2e11b1145de6cf8599292a32942fb949909161674322861122ee4bfc0fc93a70e6a1cec22983ad25c245e46c48d93094e07f49e0884f101e526c687866501e2163424985b509a23582a4dc32f057e3b4c2be83fd0bb9526665285c50082320c8bbc1a100e245daa4ac7350e5a1c5a6cec2431b394df607580e926f9496624582230442349c0218d9f274e52541d282b724b21a8ca4bc15d1b2552560a88ca4a74f1934325937d9a1e4bcc6c450ad88f64df25ddccf9215a4e9a40bc5391775095629c91f304aa451a38dc71b0e32121c26c85131046205a379c31d0de518a61c486290e89468e0f191a282ef13f487e417382ee05caa49c60d1465524618b85aca91f05e437b8342a91b0c84a45c1f3074152262da926ca1ab1a2c27d90d4a7d34fa420054878c4e0f7c23554858cae43f2406c3b10b4620320b9c173004d520e3aa8bea8a5b0734231852ca43348641c8541da83a1632a40c61f21ea119403b947f8bea107aa3ec46508ce1ce40e984eca8f71bac296517d82f245f2379c37107411bbe37786f30b1951e630f906aa8ef166425682b3278151d605f846aa8e700fc82e547186e209d2a37c5b30d1e1632a36c25b17bd4fa601c9064901b17d42c647f3901a1fca85fc63f0e89202e9f48073217e32e405247f790161fdaa35c75b0d161b4aa34c03907e24b6aa33c07300760292a32c44928c701cc0525461849a09e2a2fc04b1a195176037908c903b203c40e545b8072318aa2cc06d00e641aaa2bc3f12819515601c83fd00c5514e3f190faa8a3113c053544f81f2009aa26c03f0b4a512e2209064a8931944143451b8a36127c24d868f2349511e25587faa88b185429f84751889510e27f87e6a6fb1d3c2af514d8c3e453491450b183d242c2909d37d242611dc5fe5441870e1a343a252a380fa4a8a1f4c05707d1173e2e985cf0b1950fe008801f014938ee15b82a51c7550f6044808b14c14c96045932487d317041f4543b8d2613aaa1cd1f5052549662cc9258a86f197c32d874490cb1a3c3a2865f09d9195632a86530e890e560f2874d10ca0e52a1ac6ed068d0e4e0f2834d072550ce1a181050dee1bc424c518b816e462a692c5510a9e154c5d28ba7090e2e8a691cd251a460772a18c6890d0e16323dfc5f70f7d508e3ae831d284550be3ad91670d0e19d436a44db8796136aa16c61508f218da8d7c1e5235d50ae7c18f8f09623d8aa14c31f0bc1509e18c908ea84b175c96451afa35e0362a11c36f0b59507e2e8941ea8431bac373873109f61e0c33b931507ba02aa67cc74f19f14a4e3a5830925260f52a0fc5d50155506e1eb922c99f3079c2408560997318340f680bf01c609cc85183af0c3e41ac2a986450c0640f48f4815328361cf41c3838502a2046408f92c90522507c0d78711197233e406b541f834a1c3c8198cb901ad47a60f691e90e2a06aaa0ec01f083d506e84692450b0e40f2a0cc6750f05505e78e82a51f1d1f9e34584ea8a8b1f9c2a2541586d248baa09cb0d061a2c82a08c5f5084134b62de87448bb334842ec4cf9978234b41528cf8a81f114ca06c5a520b9502e25584c3203d502608e81190712457c0ee816b23a9501e2bd821aa7df07dc13551efa3de0bda028c05107cd4f1e32b8498a08b41149e38aeb06962c1a9e3c357069a2de2822cb0f208a2e029ded3ef1fd14d3e2c0934ea777185408853b591da23bc01353b180c6011c026846aa5b7013403152c38f7e4b0c11f523986de0c6c2d642dd8fb21f543e187c924720b72913c13d1a52421c5ef92da8f17174c2e780aa822f489c91240438086122a088c7510f160e3a001c117000604429c9c59d0c8a17742db857b0cf618449c99395a5e209fa9c9c5e10712038c06f80e504d64e4c86b92ff24a6114a9c9c7350dda08fc03c8cbaa587) (ReplayFast.packedGroup 6 0x4cda5b4ce93054a38fa4fec48113f92d563aa86da96a348f45064af385b62b56081908695a742cc0ba908c94fb1ce439586da94f319d433b858c91e711f4512485583d650240af484995e6212472c84bd1cd1212625f84c11f45209e1c480c100f60772405cf61094e3da23e8ce73097239ba3cfc79d1c1e12c470c47878b7a1a2c1f64775886600b41dd466d8d1613a2300c4491b4117b67d684251f4d17a62f48425085a381a2f4cff3086638022abc61f26e1104605f9478879304cc34584ff09d10f16111900c87530c145b5437983ce4c9a1b0c47f21c90d7e09892f485b71a5c99042d987ae51d215dc82722c50ae69928a04856b01f4300823c850b50dc24f424f854a0acc15b8e38845f08bc15182b11e5908be73482a11c8508363469426838f13cc35941818a7e217a08ac75d291903be0c08d390e2249ac679820d022a03bc269874103b20e246cc8599038e08bc1278b4f089e110463f906b1af20914033808f08ee2d42127cd99038e04545a58387049d08be0c08d39210236640e3811516960e1c117824f8aae49ac67980ef09a609145c38c7e845f0454297842324d633cc07784d30b4a1cdc0e7838915a609142998c7f16aa00f429585f510161842106c1811a7204541c2838316d1071e08a8385070e476a0c0c0ef09a6071c0e7834903023284106824f045e060c0c38c7f25163642127c1ad251606a2117c115045e29f45a58389041229e2117c18105623282106c34901de134c39b872f0e2e16941e4873706921cbc38b81811942366415a811501de134c1c281c7039e31fc0d4818314fe08bc6c2927d1a1633341938cf2830303bc26981810a5e03bc269820d070a04541c391ad1a160a841a481c7039e34ac14281af251d08361a487370e5e1c5c077928109a506069408d90822b2d2c0ea81d9038e073c1068d0b022a328415d824e822b0834685927d1b0a06046c884af057234e40c380eb05362d2c0ea81d9038e073c01781150f0e2154a3b8d99250a093a15cc1cf041a342c0e38b4b03aa076415c824e8303083468581d5038e060469c82bf1b1906060c082d91b320834685927d1b0a03bc2698c7f25023284014908b20fa1e7c84b42d9841a342c07784d3070a0e1c32c841105310b060348189085e0252106d171041a34e41428b4b070a0e1c1c4832715a90a161219170841b2d2c0e381cf03aa076410682c5049d083607784d3030231fc9358cf3048a08341d48d6d088223cc38a8d79086a3642106c18118fe49ac679824500ce03bc26985a5194203a4017829b169600e414282c71b3221242cc879b0ec2083402285ef1aba35b41f8844107890a165a581d503b2071c0e7824f843e348a0c0c0ef170e134a077c1810e2203ba0c0cd3901de1c3c6428d910582342c15080ef0066166c39b81cf049210dc10294471b461e846c28ca10eea4974671852b19a233ca077c2c11a1600cc2cd8b4b06f23664152864d190a43e469c8249212e1e6c3cf90630f72210c3e8866d22e219341938285220a08ac144836106be0b6416d85e90bda093c0778181253945c69358cf2a1f30b046858d99054a00cc2cd926b19e6091410287a10fd641b4840c7151b2141b6261917085830e141c382c11b3241b414d82b7235a3282836d27d1b0a0b046cc8c85070a0e1c1c4906d235a0a4c1488ca10b06007412090f919e541b693e8d85058236642588c8520da0afc69c82490ff610cc6bc506da4fa36141608d99096232142cd81d5038e328407590811a72363615c815e858349f46c28c850b360e141c386671aa6196465082931b1a12cc16090811a7108363dc864d01d21e643b0820d20d947e60189286a3b70adc1528ca1235a342a8c6c7db108e50b28bbc0430ca945ae2a891f89c7747d414c4825a066035a403c08d243506de20286e502ce449c71d8825036e201c22f511584c24302874c3310531425e2cc92bca10b40fc81a81eb24624b0a7b9c037289d1f8612d92a50fc13d7629984051c77157c90e85149c271d2c8424ddb842e08542bd91da979302dc5e44dbd890246348714d9f8eba52426cec16f17f215240d681af0892519a11cc23900ea4d826c9c30d214d0a163268327050936263a78cf9090243a26bfc519093135c69e193ce9acf4dfc91d4d6187f647326a8c991131e009a6a7c5cb044934f607894489a4f36fc2128dbc9a1f10cc2168d6699ef33dc6ec8ddd084a376a67bccf71ebe10a47ae4cf788663dca66bd41108a5329671d8f31054639ca3cec4a5097a384a047c02b040a1e740474c839ec63e0c2598e5098bf15ec2b985da984f115c5d54a598afe15dc2ed4a418b0215e42ed485383f24fba413d087209d1ea66948bdf17dd179e90481a88aaf082456f44d396960e241c1822104ee19146a8432f8052060c04a40d1806e355c0ca908c819f04c41c38745211e0bdc188833b183502ce33c948280cb02cc6a78b8700c902ce01980b324b201942a780cf191635c2067cd7f0aa6497c66b8d6080cb02cc62f854f0aa6320c015925924be35846528d4f0b360cbc03283ff077a35fc6c987ed08661ddc3d480cd01a2033c4138d7108a601a422b8a41012a2eac61384d309aa179c2f581650aae4452413cc83005602cc92c80651afe32946a7832f07fe364c90a855324be35842a79411003a209c6c484d10c8a)) (q (ReplayFast.packedGroup 6 0x3ffa4d0ce010536008400983b1076648542b287a10fd643ec21189a10bd2029499f880511f211bc8059003034612cc73f4e01875a0ec47e583af1f8e3f4422b88f92222201420d82789b3f175c2004d51885610dc70049a187620ecc21584ab1ff5267630b8615123a44444dd49958c2e18544ea91111259263639887270dad25a63aa939092a309fc13c838b049d251e1d683b31d9a3f8c48bce9309664062475c0210b0a08f48ff48c18a664812449c82300420eb42a5809d19ad117e22f898c9047151c4cb4805875e0ec49b6445f80c2093c13e802500360084009845f0c1a354222fc45f11811c661d883b328f5143e2778e8c88bf224c4a381e7049e245c1d883b311d6022c8f890b30ef208a44018969226245c221cc53722621014402880308be208c41684390abe156c25287190a1d251e24084771342230620d89948877079c24093e288370ebc1d890b8849f093c136824f12a2106c4ce89970a8e251a20dc41b118214d40f19111132a093c21d894712a309c44d049478aee1614955443b8c1a486c4d0441b849e09c42bb8585075a0ec4308809d0a96114a127c43b12a2106c13789471b3d08be127822e928f15dc2c289469b3f09bc6cf852f2222232c46c918788f2185482449858e9226124d9d1830abd261605884790c2a172c8c3496d85d2086a4b2c7152231251e2a58610917322e44b288db062a45ca45cc589004a243445c8115262e456a486c37302291dee1d883b312da45f44d9441b887625446cf852f04de4874888841b11f2242424a85cb0642243220dc1df22220ec41d98087247a274439189a30ef61df43c688332336157c4c2918d22fa0c744f5894706ba106a91ec087151148763ac87152915367e6cf826f114d367e6cf887d03c6444444e852f24371854823c74f08ea411a8eec3670229222e445923b114531162e58c44a3b707041d04d9fa22222742978589004a008400981ef1b3e222c1bf91db11521d2c341826f114e185423a920d105a20ec36f91dd111e0d940b68343052a152c8b980a524f148363a5855909ea22548d688a2a3bb0ec41d986df0dca4a7c45251db84de14bc6cf94230b12009414a9111113a0ec445386150e9e11d42a58bcd17f2226444781b71149367e2c4802523b622a4a1183170d1a367c1b28297176d476e1d783b32476228c888889d09ea09bc453861508ea4f9a872d2e90ab1254621d90e512a146363a5874f13dd4396872917383de0dcc88c50e5872e0e7c00d857f22e607bc0108585002605440d881ad014a07340b6823f04d643949ac5173862a086a4a8c43b0042004c0508950934711dc24089d0933322e491d88d092a30ec41d6845312a1265e1d883b32571264630a939c92a315dc2c2826f0c21200649c88b51286035ca1e85a8887710ec310918c8ffb008400980a488770ecc1d8843b133a45f44b4837d0a9e4774297889303ce44444ca91db132211cc8c680b107121d5c66d86eb11821d144cb81630ffa268c3a584f71a7223aa3fed4410d1625444cc84f1025645cc2ad443ba3ba14bc44981e7222226548ed899108e602c4202845f0876022c475445f8ffa20044018833016a117a8eed111132a476c449899108e6008400983b1242e267429388c101464c7a8edc60d231946b61d783b3234704cc27e84e6a31b26844499111132a11e4058918d133a079c06c877d1066438c2988996a31b0ec41d98bf90dd62304292852f0a8e26440448a88a22318ac8885171a2fa2672888c3af07620324236510f875a0ecc882d0171fc212c481150f9875a0ecc80b8fe109663a3a872c5890aee045491c867c8a4f05bc2935097919e3ea67d4874702de276c84b88a1075a0ec422988fd137a14cc045847d1c11425e47e8fa90e8e05bc4ed816d12f20eb41d890e5132e09cc84b50e5875a0ec43eb892504e2425e229908b8aee16143084fa98e8e05bc4ed816d12f207341d683b12116265c84b88a1013a26f447e8533069a3ea47d750978ea6020471f9097139211dc47e834d1471425e1d783b108da18ac49287d711f9422e040874702da25e41d783b12116228484b826f11fa249411490b3139242e630f8464a1671c8c8ee8b72a12f1d1c0e6908b114238fc0f38081075e0ec44ef874f0902119c4e486152221422e2bb858504e602743084e3f875e0ec405780b11c7d420696586ed05861c5a3a3c747201e24fa838c0c920e1403e0f5811f03593e8e4ad923b13ad38fe4e4907112491d1e14d85890aee16141d783b11c7e278433e8fa30dda1c5c3a3872b0eae1d6447e89df0c22265c1ab910f08ca0c2486988a1231a27227d1c29b0aee162471f867d004a0a5c0f581ad02a240ca71fc29b0a4e276c2c480251c7e256c14a8bcd12f21b9414183b3022a0f244cb89d705f60d2c34282dd21a538fe14d8589004a006c8ad82970dda48bc71f87e1041938fe0f5910a82730c5c346838705e60bc40eb8139278a1d1271cc65f0931368e2eb84fb28d5368618c824a9b33060c5304d9183d648c26c6c5a30c21361638486ff0e8935e62de869724d935b61048eba9abb0c5489e4d3982c615041aa808d234534ae84681aa9a170c545f74cf39fa2403c2648e7e99c7078c29a879299a314cc2a0853d1591333602e90b8998f16f4345926c9943187c6634c7f8be217cc3a24b6ba6ca) (ReplayFast.packedGroup 6 0x2d40d3851508be04541b0451586c2202c4a0852f0b1200943c9829512ba14541a5835912fa2f3446847938eaa1a6c05a84ef06321a344f386d711a21c4c3c949e78346067c6d045158a2a26c2405c4ef075a0ecc1b089d7063e25a433c868d0ca20c044ae4651901612f42528f88864f1944193481d83d606a427cc1cb02bd03c627c84d101e2194440e8492924b13c427a89e086c3275c27b89e68407184c23241bb875a0ebc0dd40b589de0eb41d7820303762ee405a4203924a0d841014d3d815a38fa5dcc4f1135d080e05a84f109de0eb41d78202924b02d427889de86c3171405a852f06c236f427888a086c302d42788061135d02d6277884f016906ee3228400816b275c0dd82810a5e13bc27b89e71362456c4ae836111a2078c22e8515049e0184493852f075a0ebc45180b5090235ca05ac0af01b21de43be8209219220cc05a82588a2b14544e58061114611dc18090b088bb0d2408a845f06b2250433c831f059d0d861b089d7075a0ecc0d287130a1d06ee38a8a59177206ec46883618a5e0eb41d883b30a962fe44eb89bf13c613dc4f3811508be0d8428a89cb080a3e942528f9886c313dc4f3811508be0d8408f894106ae24021b0c4f713ce045422f81eb075a0ecc28781a90cf205b44a0834b12f906ee5dc81bb09e23a3446741bb89ea0ec438a8bb91a7a2fe429784f109de0eb41d789e113b626bc08a8d9f08be1d4c0f489df215a11ec416883310062084423892506c227240dd845c86c3117c0f489df215a20cc423875306c1249620289c906c34444402892506c2228269ec4f1119d2ee65dc84f51772296427b89d699c744444924bb982fa296438a852f004a004c1d9879319c62ee46e58d3d094a12f47938e611f720b0c0914dcb89de0eb41d789e1135e045422f84010bae01844ef91251141338e27889e1022a4fb23c9c52f13ae279c4d8811508be1e4c1ad89008f27045422f875309de0eb41d78515139634f43c989e302ca338c23a8d738802175c4f2479383c60ec41d9917d12fa058c3c9846f104626fa69ec3ad076612a425f8f9c97730eb41d783b31f3a13447cb4515875e0ec428a936d11451456892841b13c9117628a85110e42134422e4a5989de213a4a3cefb048a379a42bc97d22fa278a427c3af07664a5a408c5ed0f5709241218dca8b5f09c4031428983a21d12100c0330b362042004c3ad14b2080400482890b5e3d8c2cd80331cf116be2d7893f0cf227822d7c151075a0ecc6b990f9095e13147ec428984023b5442b81510f560c7c49f400987661c3c76b8ed5040200842c283a3075a15fc1d783b110ae00247e38fcb1fb23f8c07885990cde213c3dc8d3d05120b5c1929123047e3b3c78485af177100262cd80330011215e0a88946808b1e7c6fb400987663b5c10080210b0a0e8c1d6857f075e0ec40228fc71f963f647f180f10cde213c42b87b91a7a0a2416b8325224608fc76780091e1101161d98ed7077a1f8c3f687b900893b5e328864d2031011610080210b0a0e8c2bf83af07620ecc879900120323fbc0788d3d05120b5c1929123047e3b9478a8009808a01ac0044ed5840229641d683b31ec63e0c7c780330ca24f2a101c401135d080652c828105420a8c1528f1304021c4ca0b81511d25080615185ed0406080452c8d7302a239e61d683b107663d8c7c18f751f16410c4084d73875a0ec41d98e6d1cf23a1c747850709562682408c42b102235ca52cc2f914b23b8c76a8ed708be15dc2c283ad0762191413c861101ca038c4b2c96508a53b5e771838b24e53b5652c82812222093c180903712b2087c1d783b11dae3b5422b8ed8a06f0be489e4a59803615fc10d828114b2456c8ae911100360eb400983af206e01841389241078940de200806294b3006c2bf821b0502456c3228a589fff093c49247ab928e2782193c0f1064e0a243d590ec9f4f0aa42b24e8d8a9626f2700c77120ce498a4d0c99713b522b6138915c8bdb0eb41d888ad1d1a17b44d08e011fc126862938533120917b64d088e11f4e3a340d185ed0e1e3fea2f6cfa71d1a069c2f688ac9f4f22b41d683b10bd317a4a028fcb085237da746ce8d13423e9a7fdc2b305623a4a746c8ad075a0ec4746870f1aa13a36211933e8bdb0eb41d885ed1f3d35468578d511f9610bc6fb48ad91ea22b41a489a10b1200941d88e8d06da0dcc5fc854b052e2384482845f1ff60a7493f853111f93e9e009802502463e9a746c9a1002600940918e8d1f4f251c47e4e8d8e2222b64d088ad1d1a3e9c1d98fb5075a3e7c01280130246398c25988fc9f4f0ecc7da83ad1f3e05f42a58fbb0956425a789cf5502a2398a746c3ad1f3e0ecc7da8e8d1f7e12c44de4e8d87663ed41d88fa70e1e3eec4cb9036915b268474688ad11c20acc15880250026048c3878e92915b26844708e8d004216141d882a9056223d485990fb0fc6418c456835306b2208c1278905047a14d47ff90ed1e2542ce1d68f6302a239b27fdc3b107663d147a085071e713a361d683b11ff63a347e590fb0fda1e8c2b282a905623dd40a88e789ff70eb41d98fd921f61fb43d1856505520ac47c181511d0d3a36746854b134e152c1d891ad137a26fc2438bf913813a362938e8d0a0e2412746c3ad1fc243ec3f687a30aca0aa41588f8b02a23a3a700d00b084a))) (q (q (ReplayFast.packedGroup 6 0x9cc06d88a08407117405a9143105a208420391270836080a203c45d031e02d41d783b3137a06d44df923b080e255a22ec5310a6626f2101c18f016a27240da845c824b1834048c18f075e0ec41d9918d012204944ef89eb036a14c44f2923b12c2080c3b7824f12561864a3e89d08edf02d4181927f069a2422101c3af076606d44f2923b12c21a0c372853106fa02d41d8917b10762364416887303ce51f444988a6824b02448c680b5024a080c4e79111100a24a46c488a48407080c86484750c2a1dbc05a81e927391dbe1278929016e46c4482420388ea185490141b7890e4c72092d18d031e02d409281b7100a080c30a8617139224840da8531049e11763c984078606159a101d18d024a06dc0c783af0766080c23a840708ba1a043418fa288bb1b941be80b5107645ec41688cf2702152c7d4837308bd101e8c68125036e080c23a818f0a62172c05a90e4840720141be818f016a27240da87930d0645ec44988ca836f1b941be818f075e0ec41d988a1036a14c445185270d0606dc41d882d241a11d4a3e889c836f185430b889d22222212092c1670dca0df40c780b503ce120467c882d024a1a0420381b6824b04940c741b79076185430b8ce31391049605a8cf9105a04940db86831076185430b89cb2222249a0dbc0b519f220cc423848108ba18da092c0b519f220e441681e7075e0ecc0db845d107619fc27681250f2a02bc058820288bb185430b82038f26444422e41b7816a33e441681e70d0620ec30a8617036e093c1818bba836f0ebc1d883b328fa2482048d18d06fa063c1d783b311b606dc4de89c3133a270444c81b50a621b948718091137d06de0c783af07620ecc0db876f0406277c4f581b528fa2792101c1b70ede444445486e5222246341be818f016a0ebc1d8853308f6156441a8989040620f24c4c6810d06117485285269153276c49488a50a7a412a0dbd18d1152093c4c4861508e206dc4ed88a50a7a41224cad15708bd26264f5892b125b11bc46048db900a1dbc49688db1312185430c892a9313463405a81b713b627ac29e846f27c924b68c6837d031e02d41d783b3137a270c4ce89c1036a14c423a86e5137e024498448dba31a0df40c783af0766093c46d89bd138626744e081b503d214c437289bf10e6024691d882d0122255a46dc24f100a1dbc454d18d016a22a40db89eb03d246420dbc53308de06da454c7210c2a27ac0f4846f02ce3d723b7d18d06fa063c05a89c913a2273c4dd81b508f614c437287930ab21a0c41a883d0c2e24845ea824e831f02d43b789c5031e27bc23d89e10a7a4c244198847132a279a0c7c18f076622a466d89ec91531dbc4e283af1152428c4ea846f13c214f405a827308be450c4168803226226820c7c8a90ede27141d783b1031e15344f688db2146485c4ea48db91b6063c4f6816514b2078c4f0876f138a14f42c485770b0a15fc4f7918d08f642b4839883902161f7c06b905308be438499c418f91b61dbc4e280b50b1215dc2c2857f07620ecc8be8989031e4634496418f9312296446d81e3115227843b789c50a7a02d41d790a313aa11bc0c7827317b5296646d876f138a16242bb85850afe023499c492d9a724ce2454c8a915121dbc4e2847d13c214f405a81e70ab620cc3be808b23e224b4888872313a9279e8c686368edf2964306918d13de26544f3876e951316242bb85850afe4ce24f3c60d13de12044f34a5993c2208c4f685310c1a46344f780b519f215644f3c8a908ea20144ea49e3890218da4d0c27112590f461e89380933318344db4969912a11dc24089ab083626da49fc35b266121be3a5886e8b531d2c437882f0f1a078c29a81650b520aac0c5492590223c02488c3971cd1222e394908e909f02d47c847cd9b26117a3c9c3af0766256491d89ca8a4f0ebc1d9888a88bb0ebc1d989112476249a1b0c3af07661a043418998816b13bc427836109e213d44f0836109e2149c467836109e202d422e8349022a117c1ac834f0eaa24fc4bc86790dda1c5a22ec7930a6a0d8427880b509de0ebc1d9845d063e25a4829868d08be256c1808f8509a23dba22ec36109e213bc4d78755016a01942938589004a004c091893f08ba1bb449287cd052a0c64346944100c2509436d86131142277c2e292ea924b02d41d783b3124a13441518e88924b0a8c73a47cd816a0ebc1d98f4309a23cda22ec93f0b12009414b897922b6256c095868523860a0c22e479386c213c405a89a088bb0bf499687cc86c3275c29388d1016a00941d6801307660d8429f8793024624947ed84bd203a0b2c161845d1f6d24960098527004a234429f879302460d8405a83ad094a129c7f382cb058611747d04793816a0eb41d989e68a4f02d41d683b30a4e24944f189d70a621e4c4f3d0271cde26c62548fda8f2713bc3c980b5124a26c429389e313ae14c44f3895d023e250417e8151016a0eb41d98f85094a3d924f3c1eb06321a341068da1284a4574030811f2222093c451894113460c1c42f492589e202d40be909706ea24fc405c1fd11f91e4e4928360834f128c73540b594b202d45dc81a68a2b0ebc1d8847526da26aa05ac51514b2069c27889df14b2069c27880b5010214bc0308a891141145627783ad075e367c52c8925034f069c05a80210026028407180b4834f) (ReplayFast.packedGroup 6 0x2d41d183af07661ab435884cf0996164c084810b006225041dd90530fc6117c3dc879906060a2c2d5895d051a3cd2094c6ad099e132c2d58128838f02d44188819031e1a0426c812b1066211c093882301220ebc1d881c713b6101446a895f065e19a44a190532622117c0e6820308ce27ac4d189cf0c2a4e82197c1271046276c0c788390fbe20c440980b5099e042c155c1611285071e155832f106202d440c818f0d0213640dc882d1042144428985eb080e13243a584d710ba117420d81c702a60d8220dc18f0d4a106a22ec0b50042004c1d9900308ae02845d580691c1d106e06a83b307fe054c7454407831e02d440980d5075a0ecc7ec84cd020e0d841ff8fdc86c3199c1d683b30d4a05746b8432f905a208405a88311032063c34084d90372144c37085110bd6135c42e83ad07662284467832f1f9e120423b89df08362722197c18f0e961a0409280b50746165c1db87e30fd2419c3cc88430b560f3433886b3081e01a42d442ab905a208405a88311032063c34084d90372144c37085110bd61d2c26b885d024a0e8c35685ab05560cbc2c9917f076d0cbe1d683b31fbe1c3c7ed42ab816a063c340883110ba1d2c40c84d70d5a16ac416882109b206e428986e10a2217ac40981250746133c26581298062164c8c0412781aa0494048818f016a00841d183ad00260ec41d98971137a0d848be845d235a26fc2038681087a22640f388731062206440982ab09b2231c2a680a30372049c0948fdb1c2200b404380830ece1d8423987730fc63edc1dd832f0b2e133a155c125012225c40b6836d031e1a041b0845d0e9626f405a85890aee0ecc40c881310ba06dc4ab93110cfa24e43348fb90d620aac267443d80c203560928091031e02d42bb8585075e0ec41d9843d0e8e1dbc4b88361118e45f422e886f0a9a20e428287df2476255c2ac861104e6117c1ad80d48edf1d1c21e88c3133220144d584750c2a063c048877b135e14e46224747887a1d1c40288928e8f04944d34559824a23d2282c0b50766140c2039016887b006c0098062880f04944de903906c110161d883b3114a45f4447439387620ecc42b4361824a02441d883b312e245f44e0424186f60e047ff4125880e0d8420d842301220ec41d98125072645f42a691ff048200842c2827104790e4e2378974824b265c1b08405080e106c1c9842326ce11bc4e7843d084a46b4092443d932e101c1b0841b08de273c2119367080a0e4c1d883b31ffa121c8d689ca880b14f41c9436186c20e4c1d683b107663f247f8840509563fe43878ff4880b0eb41d883b31f9212c47f84361872614f4048818f016a0ec41d983610a0a45f43a5855910661df42028975087a10b43bd80610e8d10f61d9809119b6063c3a580b50ab220bc3ff83b3076245f445e88e7011a10f23a3c723111d0d86203841b06c1101620d840686c30e4c2118091031e02d42c485770e961564418881910ba10144ba89cf0e8e15341b086ed0ede199c33e934712b21a0c18186b08edf1bb41b691ff03d605b41c28423016a00842c28013047a1dbc334893d023e4d1c0d48959014a1a0c0db80bd20c2272a3b7c3b3135646b499489ca8e8f02444ba84070726063c2c480250aee0eb400983b30dda1d5c3a3867d127a1c5c334836d02462c2a3a3c0b520a60dac22f88f9127e232c0b6900e8e3305b42c4802506da2f348078294880b1014048877b0e3201844524719816a10140c7874b0ab220cc3be890501161c8a239c091031e0d248a484728a4f1cc438b447391ce0dac47043938726101e211908a872723f40c783930e9a0ecc1d8809112f245f44ed80b5080e233c0b6836d0e8e14bc1868566880f059429d835b100d0e4e048897907660ec48be89db0846117c13988a10ffa0d8446780890836272420284731bfd0d8612788ea81b70df43a480da81ab0c0c86940918122208c4cb852f01aa0d8484580b504e6117c1a7912e86c3035404883b319b6018446140d58122265c29783b319b6208c0c780b501aa231c467887d0e96079c2ae88390fbe11f41b08161116a0c2c9664161a0a61f3206ac0911046265c297818f016a03540b0874b03c644e4417878d21e224e48298994848311f4237889c82c3063c3a5816108be0d3c04889970a5e063c05a830d24fd058606a80210122208c00983b319b6028c38c8161031e1624012857720a619f4091824111120d4c8a44241a0a602d499e8d3911c1035604889970a5e1c640e68823031e26f44508e3f0e96078c23e808901a904961d683b107663f347ed8405090e272a06dc615107d02460c7809101b6276c092890484071d2c05a88a50836273c9a688390fbe364a092c1250c1a2702092c74b016a14f409288a508fa079c2038561125220e412787df072504961d790a304e6273c22f846f069a479206dc091024a080c22f8273031e0244092874b08ba080c127845f01b606d401081670dca004c052876f0482149a3b7c18f016a16240128577075a004c1d9834906e60dc42a6867d02462c2c33488011111149e3a588f5110211f40f38f5d083623e2120d15d00420c942c28241075e0ecc293891d137e08a491d876f12ad149e8ae8021064a16141208527124e46b448c4527816a08a420385270edf08246d98e9e880f11f40f383790116487a06dc9bd11fa)) (q (ReplayFast.packedGroup 6 0xcfc1a0857f83d2411a2bbc3af04da4b444da4559875e02f442986130a26156428a857703c215fc4f492250fba1e4415e894523e627722bfc1e1075e02f44298613271e172c8dc87dd0f22184c0f0938f0b8a1e3c1d783b1225e11d427789cd13a60a2c33c89c726ae24ea2bbc3af0762232446b847523c915661d783b11326267c45f899b08ea14d40f193e28a2b145446985311199145629a853f13b1144e1a4833f0a0a23a445f835512cd141628288ab069e2392282c34d06b622ea26bc1fb03ee07e40e581cd23dd133631d8860868323dc1a68972867f07ec0fc833f068207343998852899715e4308445d8af2161c30843b38af2161c95543b1819218ac42943af876609dc22e891b07620ecc48a83af23ca14f449143af8012117448d88dd076624542c585790b0e16043a9847d08de220c48f8411197250744578091011a0eba22ec60d08b911ce30a84752741117e0fb845f1b7208846f7445f83ee07e41228e9f04423c1222ec3b304ed10f60f491b6883711f46f44407a7e637a21d8c8dd076624541a6835712260ec44874405848a38ba1e8c2451ba90dbe0fd811f06de0b321d9d053121e07f446e409182f202421d8c1fb03f20dac89443af923622bc489854118210eb6312826a87470eb41d184a50952391a1d6c56d20ca320a1d1cf831c9e12fc7b043938e9a46ba00dc5cb00350d86398872906c6476c1a1432f8012038c82b431d86860cfc2ff92e2803707a423a861500350aae2408a1e85171ce439586d284cf120423d8a06849f1a242e142259d9a21d42878916837700e403141b98ea646ba051c0350145063e00486f10dea173a0c5c4bd094e3f6a088c4b9096e128c7ef40b59bd23ebc0c28e5e812307ec0fc86f7068d00960648321017e09d2010c00903a6030c0638f7302bd006e3a88c8880270c749e94009802600244774013816a06e4004c01b00260244280818f001206ec133401b801218bc0108585003608fc4a88577001218bc2c28611016a0eb41d880e31022114c38a8f00803702d4004862f0042161400d823d04ee09e41b380e31249006e2bb80090c5e161430880b503160eb41d8824f071609fc07184530a5e159a009c22510721f7c009829b003600240c58091004a0eb41d9811102fa4384091845f022a0c8440587111ae108961128111001202d40f1930a8223089400d80090316044414588b12222093c465835727750a2e04882250036062c05a890d261a117a088c225003600240c586170516117c1ab81108517006c0108585049a08f40c580910d3616240128115064222e41b98367262e22f411482831dd50896004862f0516018423a8481044a2272145c1bb001108968888278837714544b441b98bda1404048401b816a17b404880250036008400985012769002611281b9044a00240dd828b075e255444a90a304e226ac48c80b70c32082412c90c90faa20aa145c45f04e62252112c9b700120184453400983760a2c0dc8961003606ec2bf821b019a0a2c05a80910a0206e415585c5235a279434d8009031646843e287c10f4e1f541128209125620ac12742ab83160244427832104fd0a2e009801b019a018a0dcc1b90121099e0c580b5040509063ad8cb084071d4c1e841bb81221a3400d80130632083410181bb04825094456806284830244280820d22ba006c00985ae8407093c8ae41bb87164b444db41b78d0a06da0ccc71508a5062e0c5801b0026018c0488199037314040dd419984f2093c1c592d0831701840c5895506020bf40c7c45f20a624da0c5c18b01221a3417c85770afe0184106830722ba24dc13885dd02c1062e048824f22ba08320b0c755216d04a63e590a0824f1ccc38b41258eba1d6c13d41098d1a0bd206ac3650b59024621e812710460354048818f016a00842c283ad075e0ec41d981090a9605840c58981111e04a411f874b0a62079c8d68ffd1fda3f6c788887312fa17bc418882d0d02206441084d90372144c37081250cd21324499811f1d11062e09381090a96062c03280210b0a47fc11e816d06da1bb41c28161016a16242bb81eb0e32403c84281ad026219f40cc910f0e2e099c0aa888a8317049c084854b004216148ff823d049e07a40b6836d02c2208c06a8091031e14c48d6900f0726250c334929282c305f4048897906da425a084c127104604240b089db0a6a233a0b0c5310a7e2352084c1271046063c0848161016a1d2c439913903ce21f20b0c18f016a276c43788ce8213049c411818f10721f7c08481290316058412089db1142233c69e8e1312b61f340e3c1f3062a071a0b0c18b021204a441c87df024e208c0c7848711aa058433482aa82c3063c09388231062217405a83d505f205844a1930308be07cc0e3c75906ce0e820b0c18f10721f7c0b0418b81aa02448d6839313ae063c06a88390fbe46b445188d102ca062c08582028317079c417878d0316021c4804129824e208c06a809112f2260424391ad12f9042641c87df105a20844188819024e208c06a8091031e02d40848979117a26043a58817235a1c7c37086e312fa135c092866902c224ca092c85d102604940c780b5074604a2084c18f01aa071c3a588390fbe20b44108831012246b44eb839311a2205c38f86e10dc60424334820382c22502084c9d710ba204c0928091031e) (q (ReplayFast.packedGroup 6 0x9241218dc888372304481432d865a07ec0fc9129083609440fb81f90e3d106e0b381f9120e260c11482491b910cb62bc85870846184400c84230106007c2c381f703f232e4139841d17f2191419693f105f223a46628902865302fc8354259930611ec4b741f5933e11ec4c7408382ce17b400c80ed0eae09640b381f703f20454041820903ea059c104858b03f615e40fb923911be0a0c159867d1d5d020e04183512472161449742598c7603b40fd81f92252059c0fb858511ca253410481f59b6606e6306943e831b15e42c382730c21021691290cb04b10066042801903f607e489484cb0a0a414c4744019810a22ac0f181fb03f244a4472801902ce007c0fb841b08be3ab4194855904e607d4483861703723b1c0c687b704b202b42a393b712062d2c2c5802303ee23ec24f8ec3090e418447f45478af2161c2a38610831b1f4c3c888350e9e078c0fd81f9225223940b181f7215a3b1c0c6855d11e2151c47d89030952205a2acc8ab02ce07dc00888e9244a1f743ea87d32192462c47b80bf0b5210442018ec10ab2240c82693a911e236e42a084331d8e210475f45598a6a42ea22fc1670bbe07ec0fb82db11fe117c2c285a888bf09cc474821f0442171c48584f52581106e04280ed0836059c2ef8167049a161413a441b8022007c050887f115607dc6dc808904a3183447840eda8c2059a042c01903f607e48948167003e07dc00882291176021412280ed014222346dc80af04a2106c4c1874f0902466220dc1fb03f244a4306841b12dd03b6076860d0c8a4ea422f40ed83f607e489485790b02038c076896704171ab422f40ed82ce09341c58276810b07ec0fc912902ce08a445d835b0996414c4b340198b9e15dc0b3855904e621fc05780190f6e094c10480838b0a238a00cc27310fe059c05788ab03c607ec0fc912911ca058c43b838103ee1dfc0df80d901a611f404280830ce23a7c7768019041603b48c9467183f607e489487188ab3173c2bb81fb03f244a40b381f720a6132c74f85590bbf0824471401983f207dc74f801904423c14a2a90fb1df9173e2bb81fb03f244a40b3824d03ee23a413a82770a0a3a7c91282090faa238c86482db16e6173c85188f68aef07ec0fc91290bbe15dc4b3850502ce09343b0457783f607e48948167003e07dc0088671014222342bb86e11b8e260c38fc64527e119c60fd81f9225209cc38c871e8bbf177c1aa8167049a19c43b0c2770e8f07e40fb8e9f0442191478246718bbe0d5433882730e3f07e40fb8e9f0af21604371c2211e0a1ab608a85da8bbf19c40fd81f92252177c1a684cb20a622fa2efc1670bbe09340fb81f91d3e09dc1048559116d177e0fd81f92252059c2bc81f70b0209cc45f8505244a1f5c6728e9f0faa234c86486eb16e6087c11088c91de63c1485183f70bbd19c60fd81f92252059c00f8011014219c435688bf10f61b8446b86e30e33414c26546e383f2371c306808b11891b8630b874f21ce1ecc4f146ad82ce09340fc83551b8e021c04688970c1a09e2338c011003e02840fd81f92252059c126838b0a0a371c13d860d1dfe19c4043808d112d19c6462847d10f5193e10693388c77059c2f6c24d04e917ae0fb8ec1044219147d845cf8032160403083ea8b9304c417b45c782ce07dc104820d11c516a60b3824d04ed15662bc81f70b0207e474f8221043e3c142ac8ef28b13070c1d0458583f607dc6ae457f83fa24c22bbc8bb010e22322acc3170bb5144e7718f908997132c28988e506ba22ea289c35106a622aa265c8df12620d5445943af862207ec0fb913c867f04cca2141b98a7e23ea0b3c3af02ce07dc13881f904de188413580ad067e132c322832d05f206e430688e903ee263ca1f84d7811621346df44cb867e07dc0fc83af02ce188413581cd04de09c40fd889110fe50d4446834d23ca183444b853d113d0cfe1d7816704e20ec419f889b08de183444b437b86ea403a1a0d43506ed0cfe1d783b102ce11f423b860d1371059e2c3816709950cb619681f7258e07dc75e432d83ee171411192c685e302c48d74167875e059c196834105e20dec19f847309ae045452044d783f607e40a8831b06420c5426b85cb1f623cf47878e830546090c46f44d78b1607ec2bc85870b02258c99c80d7130e0d44980447383e644621bdc16706820bc41bd832c85e30ebc1d8848105e10dee1d783b106f621fc47b80b10e9e079c8e0437b86e60dc40fe83af076222cc443893b010e46aa1a0c32d120e07f48298944865b059c13f42f188ea226a0b3c167075e02f4429826d057a0cb417888e903fa24d2178c3af017a214c39c81fb03ee0d041bd82f9060e0c04178892e86f70ebc1368513233a1f6c42383af04da0ec423992d113510d0648381fd12890cb62a383af017a214c39f8389013a07b40b78d2a82cf0ebc05e88530e661cfc309826d07620e242ac809d03da0cb40b389671326267c474899b0e9e11d431b88450f920af42a5893506a2470c69584d7129d059e1d780bd10a61ccc1368559065a027400f83b10af200440b3852f19ae4b4482e432d83f607e48154167875e02f442986130aee0d043a8837b08460ec40f4857f244a4e3c43c89cd12e61f743ea85c70b92059c37287d30f9220ec8eb90a1065a193c66485ef0f2d0d061d783b10692) (ReplayFast.packedGroup 6 0x4de2cd803309624b7a039c073026e139a3b9cde7054a37423b7c2b71c6d1d9e74790271cdd18e63a786388ec32e3c2788b8c80ab015466147478baa1744011471f82f21bdc923849d06851c662f681aa8de7081c88f85b700851bbe063802684970c4412546e3812e026c04146e197be11a41f444438902079c8c2407389ca34a43478294800f01cc01e8443014a3a542d285f519721842000c001000e044a356c7390e561b522dcc5b91a5900260048ccc8ce3002442a466b801229e232fc0091ee5193e004941c8c7700243774623801251ba0b9c00902e5179e00485e68bdb002490445eb8012507a2efc0092841173e004878a8b8f0024a1745a9801250c22c6c0092811161600491d88aff00249c445778012188a265c0090cd50ebe0048cd2871f0024921438d8012491205dc00901750dbe00491d485b3002488342c580122dea0dcc00922cd06ce004913e826b002443340ed8012436a055c009036502a600480aa8123002409a408380124152013c009004d008e004858c803f111496a40138026024400c8167049a51c2009c091003e004401183050602242c00988e88047008c8298090804700440118091003e00641a48167049a09dc474808311560af40f0838d0fb21f543e190c905be462c47f88f705b223b2048c01f002200641a48167049a237c17e80ed04ee23a40418377115602440f08903071a02a43ee40ed803e004446f82fd004600640fd81f7072e3aac141836711c9007e00881fb03ee238c00f80ec8047008c0dc401f8022007a0ffc2211ca906e60b38209002207ec0fb88e301db44f400888df00320d240b3824d05f20e5c18c827711d2242c041874d06ee22ac1c780910fba240c054c79101da23ea011c01102ce082400fc3af11c500460b3824d003206e41cb82770106007c00880230c1a02a2011c1670372008c188836f03fe0824030895283ff059c00c81b9004615fc1b782c7058a05740ff84cb04521c542bb44cb83f607dc0fc8585048a3a6c70f8ea909963a8a2c2c1fb03ee36946da8dc51b82132e26090dc86df007c008802302ce093413a836f014200641cb857f0995008e0b3824d0032162c011857903720e5c13b827501060ddc04887110c1a01840a8815d0786127c11289ac8373059c126858504f219140dc84ca8b0b15e42c080e300c216142ee84ca8b0b038c32284ca8aff059c12680190c8a2f122bbc0e302ce093400c81f703f215dc2658397058a09dc041857f1d461554750457f82ce07e410482211c66373c1d78185116d15de0fb81f91e2e0884752455d80c20f0a2acc5d70d1613ec96444cb83ee07e426582230a0b087c6e182451d4d132e0fb81f908ba091474e82211df111766db82211bc90a260e7828880370c3400d418b8972062a100c4ab040104e63ae813888732d2c8bb441b83d22eea1b7c31b06dd0ece3a993808703197c6bf432d81fe43a212cc6eb266909462cb906c84171d7437941f58d0e50620c6c009049a059c8af411789824f72076c1e126ad020e00c834902ce0dcc04180ed1972045c11488e911ee07a491287530c3202dc3ee8085106a0824471818d0ac211bc128418d83f607dc16d88ff0b1615e42c3858109ea193a08bc0ed197207ec5e6801906e60d240b381f712ce25cc0f48619016e0214104894d05b625ec08b939709ea08344c3411783f62f3465c860d083503b600c83730c75020e00c837302ce093413a801906e60d240b38cb9010623a408b88f6810700641b98cb906ea07f400c834902ce24d408b893a8033059c04180ed031a006411487468033063400c820b197221fc0fa88f108fa020c2f5420b8032161c0fa801f083a2fe4076816711e223dc496890283eb18340c6c5a901da020c0b381f703f206340fa822904123a7a0fac18d01da020c0b381fb03ee0824756828320a6237a0c6c58501da020c0b3857903ee16040fc88e304521b8c74f40ed83ea063407641f583f607e4894801903ea1d5c47292390afd07d631d818d83ea18340c641f58032063404e81fb03f244a404185790b0216a410588e4831b11740fd81f9225225bc0418019003e161c65c8273083a106c4b38bf912fe14cc8f24083803207ec0fc912901060cb41d98381013a06341a682591972106a0c6c18d010600641c0809d065a07d44c78cb908de264a0c6c08300320e0404e818c870300641c084390a9606c428284cb0a8f05448b9450583f607e4894896a89970e041d9834d131510e61c083b303f20064196808303f644a422e8cb904e6262c1a6841b92e611bc4b743b38702162c2bc85870b024d521c0c06101050cb600c80830766152c924809d03f607e4894841b11ca0cb40b789030dca1d3c81f81670c2e0e042c585790b0e07dc2c086370bc6212c33f87d305ee238c342868311fe4ce421c90d5179223da21cc1fb03f244a447286e50032152c008940f11f6100c29891d68837020c00c83b3013a132a1d9c3b3065b020c00c81fb03f244a400f8587065a027420d845d197209cc21c841d17f214140f489668873106c00c8083065a027404081fb03f244a40b3801f0b0e32e4139841d17f214144b9896f12fe02dc21c897688370064041832d013a07ec0fc912902ce007c2c388e5120e23c465c841d11ee2fe420d450582ce0d344c789931182266a265c1f908bf)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1cfc0ed8d191a3e346c2cd83b70fc61fbc13b881b04d64bfc68e40e782c601042a7809d0a2a0dec3a187350e5a072407381e90cf202dc3888607074219aca0086f3060e32da0f4c1630b3e0dec0f4837b0c1a0b7218bc42b02bd0b762f083ff256a332a073c1630b3e0dec36481130cfa0a6c164860d226e323401780e683d3183489b41e38c1a0dea089c16306f615f430690bc81cf058c2cf86c91a22039c0df804106f6108c089907d0fd218341dc9137197d06fe0b192530d4104a66828d0708ae340a020c09d05ba058c972837b0b4601040948d4b088235ac6bb845719aa356a094c1630e224b940208d370b46027429787350e5a07240e884c5096e327c6c38155074206fc0f19081068640a4900812918f9078e2a785310a7e2a84539834d152906fe0b1871125ca01042628c9f06f634dc303809d0e6a07442a7801d01ee0d0c11f8cf10a6214fc1218a72808312bc251837b02c606fc22781e324a601020f1cc8118c245e462d41bf89560dec306809d05ba153c6a48475159d058e2a8854f0aa6058ca0883ab003a126c0df81e31b1e12ac6aa41e3895a07a20dfc37b02c6154c30092ff0c1a153c0f18b3b0f9606fa0f1c09d06f618340b192ff0aa6180429a8553157e2b2c5378475037f33bc1228c7a82c702740b181bf03c60b7422b83170a6214fc2a78aac85bb0b7429c832a83c735d425681e28657153c2a9853f15850c5e18b84ad094612ac6b28d9b07de35520f1cd6b25c2078a18bc3170972130c0f192e11b0e356c1f78d4a862f363c5248d6485bb153c2a98531158506fe0df8d7725c2360c0f1c4c707e506fe2568d8282c702741bd852f0e6a1cb42a785530e2e18341a482dd02c62afc5648acb0a12142c23a8615087a50041b38a9306fa154c55f861508ea1d3c2a88ac703ae1cec31b85e3108a1a0434287c9159a2a34195831718f1058e39a872d0a5e027438b834906f618342a8854f0aa614d40f18c4f187e1f2c629874f0c2a46dca00836717ce0df40b1839108b646cc41a81bf09aa15821c8c54f0aa630fc1c8884b1012207c60f8a5304da2d921c8c54f0aa630fc30a874f0c6d0b761bd860d05ba14d43e58d6885bb0dec306809d0aa62b2c55f84751ad102de04e854f175e14d4543409d874e0f541bd852f03a2072416e81ab013a02dc2a78531072207f451143918a620f5405b854f0aa60e440fe8ba6872314bc0e881c905ba06ac0408391069202c423b83cd0a620f5405b83910a9e07f41b98b84874f0dec29781d103920b740d5809d01020e441fc83a707aa0dec29781d103920b740d5809d010202dc1c8855308160dcc0fe8b8088170d243a9840b17461ec450f440b86920ab415190d30fba1f543bf87c92142102c391836d1451102e1b68be487f30d242a78553187e294c058847706e62fec1e6c75314710e9e16e83a7193e0fe41bd852f03a207240d5809d0a9e154c1e68c9b0a0e30fc529847719390f3616e852f03a207241df81aa874f0fe41ea852f03a2072416e81ab0aa2153c2a992f3278e12645248cab0c92160c64c90d9074e326c3e68bad175e2e8c2cc83cd081643ba1fcc37b0a5e07440e482dd0356027c2a8854f091a327c9e38cab07e70fe41f9448da50612b425184ab1956328c83a8c9688571b1c1ff914087f34a0c65584ad0986327c64b83f909190fce25c8ca287ab0dd41c840e78aa2153c073849b18150b761c881a1020e0b7402083d50b4a2e0c34f8c8087ab14bc3fe42dd87220dcc388864505ba4b442f042dd8e5a1cec0a981510dad07a62618d4a82531b1c02040b7816e0e442a7853106ea2bbc0f4812906e62c420f4c5510a9e2d02094c0b709e214c41c8834906f6153c2a98b33060e1eec23a860d168d02de2a781291675021605b8619010904a61c8834906e62c3c2a88b3906ea2bac3a9836d160e1b940f482dd15f6075c39d83d505e60a0409443d58aa22ce457587530dca07a416e8afb05f2434c3ec87d510ba1f248508319167e0a941ea43bf8aa618021c8c52f039207440d692e106f606bc040924902fa154c224860d089e0e442a28a330fbe0efc2158d471a9a34c40aa83f31a3235141548457023e3492215c37b0a5e07240e881ad035e113c0be924925c2112430683910aa602042a28a330fbe0efc25587cb07fe10aa3e5c54f0aa6360461f45458a9e154c6b48d491aee141c2558c3f18a646ac52943bfa5c20ffc6c343918aaa0dec2118d691a9235dc2cd8033096e141c2a283be85bb1a1417d828305ba0e42215cd6f0a0e361a1bdc52f03a21f2c1bd854f08561f4c3ff853103fa2ca23ffc1fd16491ff60e481d1035631ac08380408fbf1cd439681070082316c6568c6a8fb7038c3ebc03524ea018a3e9cb9d0a622e623e6c7cd19560a9464847cd856e0a8c68a47cb8856153c3d9c7b30a7e30ba3d9cab90a622ad23ccc5830aea1842215d2d70f32109c2158d4925ae1e642178427170e31ea3ccc7991a8e10c46b447999ad210d45c38c768f2f002c93a464d8c9619346a592f31a011e5627b91388f270c64346820d23a61b6a3c8c49f0cae1b9c38b45899696088469f43619b663a7c1228db8861f0c3c1b0935b05e61c9c2c4447188e24eea3c7c647217d1816302860b00451e2e303860f0b511dee03c815719750b062f78e010581124e07584b30925) (ReplayFast.packedGroup 6 0xa41da83cd0e2a34ea002c001005200140188c6125ce007a018c00101ce00a42a983bf0062497c05b8c9b1932109422b90fb0fc61fbc833881b19923234647804b0fc100c6000928325c200a424583b503b6075c0e481d102a2054c1108223008619446914005800a0efc01880b78082365c03240318052166c00080e70aa64a0c64d925f084a32641db84570fc61fbc833881b19923234a2f8c8e803f054c64040058002039c014804100ca153c2a9859b003e358c63b925f084a31d41db84570fc61fbc833881b19923194a2f8c688003126c0748029096602dc2a9800124be039c1d38d751aca109422b80051b360ffc6044005805203a4259803107721f8c40790670fde039c2688457000a124a074c0b7008201940748c47021903a605b812900520e9c6c792f31a2a514c07480e7016e154c000925f1aca115c08987ef0f72419c40d800519be06fc14340058ad615a400241bf85ae4622094c0e70052109424d810d837e4b946b540b781ce00a40868129084a126c1c880b6825300a42cb803109920ef43f190670fde154c000925f01ce0104032854f05020e44681801f016e04a440d831728be32ca140d0670fde154c000925f01ce010403285510a9e0a0496e8d5b003e02dc094881b062e517c667412981ce15442a780b7199204a422b82dc800b103c00283d287230a9c014410d8052165c0864317862e33c2000c04100ca311c000410d82262a92000c3f901ce00a4018848b07220f3c3f687890fc61fbc2b18113044204341d2845700020f4a1fcc48b0442010c0df848b074a1164014803107220f3c3f187b9076a044c11187fb1a3a0fe46358249048a34d467585f70f7a21ac682832523bd0fe6245810d0796039c01483b5008201942a9845102ba038c2009212872300a424580e7076a154c2118433084a126c63b8221021a0f2c07192130802088c0ae842a837f0104032854f0aa6007c6ba40e7837e35ec01480e707fe122c2c981530815039e0df855101ce140c6bd40e7837e039c0ae8d7a81cf00a41da872d0e76039c36b815307f2121464e84b307210fe639d872d01ce1b5c0a9869b0aa2153c1fc84990c9232740148113275e360a1fcc0290226363c3398c9e81cf06fc014872d0e76039c24586db0b26054c1fc928281cf4b9408985510a9e1b1c6c380e7171e2e442438b8c837f10f40df84d11aee00a497292e125e6360c68382a7193910f621e848b0442043221ec55324be3562215cd1d077e31b20dfc42b037e01040328c471ad110ae27781130aa2154c5d280e70aa2154c62484f7187906fe22d81bf0aa22efc0308551087a10ac528443d80520ed41e684a525ca35da215c1e700821544628874b136506fe01483cb09de0ed4089855101ce2e3c0308a21087a367c5da40e78e7602ca014c04100ca4a44014408f949e30ac23b8a4480530104032842b08a231cc073842309aa11341d38d55022606fc2458d630b2200a428480cd011e34c4285824519ce17dc283823b06c609da285d26f1b15023e0c18249011d142602080650856114463981bf0916358c26a849b1a8e0e9c6aa8279049a123c673850784b630320dfc4d5037e35340ae83ff0b3a34642ee821f0b6e32fa215c1bf1a9a4bbc6a28d490936351c22b844d074e141c2158c728a0f154c0208065010210a45fe83ff1ac6041c34e44d58082019426a86451ac6041c306869c89ab11340df8d4d074e10ae020806508a210ac071928d0947057416a449b8082311c032444d837e35349778d4502260104032855309360ffc5c5844d1a91126e24d8d49037e35349778d4500821134032449b8226154c2458ba31a4a352c9708c9704420e92246c57d0aea1772244c4f5171d10f60209186837f0e9c1e684ef1aaa193408980410e5a154439d8553087a122c36985910d4619bc6218bbf10a201843b28a51230e06fa21ecd490aa6497c1d3804100ca35141e6843d089b115c6238d46887b13bc089872d0aa21cec2a98ba3187a302427a8beb106d039e034806701cd04de325813688570104032854f2625102e64e83f982262a946bb92e525e6360c1538d0687e7317c30843ef89ea2eb21eac5750bb50f3624483cd1aaa32ac25292e11b1d0f3624484bd094e4bdc64b43ab89ea035a153c597054d0e460898c9d1b0635dc8ba8d48865715f433e4317a5e63382089c37b074e044c18b8d4305620544655431785660adc64a815102270e440898d2f06f60acc68b41138722044c67d804100ca075c39d83170086081c17a906f06550c5e1d581d703920c5a1d5c59f0722044c67d865903f6010403287430e6a075c39681d10e761c4c8378d5307560bd2089c28106f60e9c08943aba4021bcc01183450d8e08cc3c94391874e0e42195c71306550e9e020870f00c90e460208065055e0aa46a0437d806e048a1bdc0410e2a0192153c2a71b290cae1958c9305523252195c2ad0562345a16ed2dd1ab5044e0898d43054234520f4c37304fd078e2db85dc837f158c95341638c8a44b2089c2a5056633fa073cd4725fe339a05bc5510a9e341496e8d6a813b47e4226404182c61a840f181630b3e010436481130bc219f482992d08083154c92f80e7040e1cec0eb82f5037e01040b1809d06f6108c39681c90a9e1c441d0940103d20c1c1868301016e19e45e741e9840e)) (q (ReplayFast.packedGroup 6 0x20c01380e702bd23965f48301041a2f0a471c56716fd22ce1c28339116514860e584ed0a42127a1d4c0d7061a0ea211dc23b0af617fc05b823b0472160c0998698867b0cf414448e1841e009a46fc39103ba0b4a46ec6030c1202a444c46bf8eb61c0430486bf1179236e15682af1d09236634882f291af1a445db48d583a607141ff815e91a700fca06474780f24a8204ec4c901391bd603c823e8de31bd4378874691a31674308478f8f1e44b2467c28121791ace3a486b2919b21b474b48cb8bee1c442d4870b0dad23262ce870b0e020ee2463c7390e561b5a461cc8501f9230656a909a91170e1405b80f31115219e39e81d509d5038606e80e1006a0e3404b8866909b213411c48bf9ebe1a947eb48bd8b521b4a45dc04d11731d5c45480b6916f109470148b5a2d21b54346821c866f17fc19b48b380ca22c607d87348def1bdc96c48afa45217dc99784a0827b1d7409e48ad8c1e181c34848a989660fac34781b8866f0cdc11d48a7874a445a452c41720d5228e70b86a51c3113563ae84d4800300041f548a1872219f42b886988e1b014c10a41ed83da06aa381c7030e19227e3ab889f0e02053244fc621049a059c1c4889d8c061d5c44dc6090e02226634880b6912f0af41bb43138d1a0c4c0b048958eaa0b72449c621049a059c1c4875b0b5202da448c1bf0435223e05b81bf0d22086a302c24d02ce08441478604911b0ba405b4073a12601ca445c6f1004522268b586930045221e1ee85c2910b11dc5fa48838c4209340b383890c122012440c3890966434242ac57b10a921fe23a8a4690fb37f43528dfa90f70e9443cc0fd222d1c3638680b690ef37843518de490eb21d426284c71ed121d67b284c91f2521ce2618e5290df13242638fe090db12fc26084bb1fcd1a4634a8691004521ae1268167071208c419a886781060192432c6fd016d216e0b9852a90af433442b45fd8bfa02da42bc47d149921562c1869890a71ae436280b6889b07ac226485189260412427c33500f23152426c33500c91b46380870b016d1afe35f86d1016d212e03a80ca908b2a8c1aa8bd8906f20dc4228fc50d4e3ef2422c6a50d563efa421c1eb035120fe2d486d4907b023404589f4829f050c0a78064907338346ee48379eb63d643518f5490571c5c39885c30151209e03d92a8904701bc05048178b7e25b2408c207169607741758601887a008a003c0070c01203e10d85ed01220192405c1cd038a06b2404c7310e4e1b52155c2ab17611fce3f98482900f3d6c15b8e448e7f1cfc7d948058b5203b2400c0352396020c21547fd8e0a0e4201ec03d089e02923fdc157028a0e9a3f4c157028a01923f0c14702b201923efc3a701491f560df821c821b1d6c37686090b5202dc086861d0b8d1f4e2d185a88f9b17b403247cb81ee009a3dec4f110e62d5c9c547b9839a074c08247b1810642a23c9d29b15be2b8c18180d68ef71dec502478f8e020a023c4c63b0a491dee23b8b188ea71cdc29547458e7a1cbc36b44898912035a3a1c07b00ee0b122dcc6830b711cfe15b8e5e8e770adc7df473583ba0a52396c64126a11c8e29082888de7400c79d8f0b1f5a0c9c7f9417b8dd605ea36ec385031e02da350c3210eba1b5a34fc175004d1a7606f80648ce7132c018467196d20adc1518f488cdf19bc156829d1c7919be72682a31e35195615182ad1e3919366df821f1bb9190e5c98475171518de59084f5163918a60ba861982e2009a2f1c6d70d0e0a522ecc07b083d16e6104830520f116461a693988b1b0e1c09880648ad70c6434685010eaa2d5436b85d10baa19ac07686250f2515a6967937e8ac707c405e80648aa751d49d8400981be01f400492fc861f0a341b1830e8aa305cc032454f831a09aa029c053009e01922a2c59b1741064616b819100c9145627587e72369142e3a483050b96468442d86ae8a131bb41b387168a0f032487a44fb80f2019226ac68d263504f634584fb0db5015634b813d244e2bcc01380bb02ea0192000c00100a912ce00085b8894300043bd449b80021e3a249c0012871122e000882688b70004569445980022daa226c0011a5510f60008c7e850b0004142442b80023642207c0011b09102e000867082b700040ad4239800208e21fcc0011c750f4e0008628819f000406743cf80025172068c00101a10f36000938c877f000443243bd80022cc21dcc0010bb10ede000858c874f00049b243a5800250da1c8c0010ca90dee000918e862f00048e442dd8002510216bc0011aad0b16000908c850f00046204281800234820f0c0010db9077600091f483b7000491840fd800203f20ebc0010589074600091348393000443641bf8002447a0a6c001211104a600090d681db00040764113800241ea086c0010c8503ce000909e81d300040a640e7800203ca05bc0010e89019600081dc808707841a7921922a101060f58cf502bd00c60009437094100a62d486d6803f00040fb86f90e0a181c88f8022800b17dc11d82b5237d000600080050052039c219802d02260104032859b003e0eec3f687a30aca092438a8c94803f0dec01480e7000a10cc089801f0ff609241d392e11a6e04dc6a1401f8082019497080290b36039c0028433005a044c0a983bb0fda1e8c2b28249003e1c4c69d84a51a6d007e0a9804100ca) (ReplayFast.packedGroup 6 0x235c34887a926ba4474161840f01be132c9eb869322090f8615e86090c1a0cbc030888b02c20154002801304e609c4475871f0126428c1f08905015222e2197c0550692004c197471f869223ac85385670fb214bc34987c30e3e01a429f93d69117058400280610eeb2c6c27b8b208aff0c1c18680d682c3191400280550afe004c0b0806115ca0d645344161863e05822bfc75b00aa0d240f880e301be241a2aec6eb016d03963ab8055002609cc30f890503721824347888b1605024e072820280d329c452f935314c5015632280610afe0014139941300c2038c02a855d000a09c40668f511bae3d640348f4d071e47442b883c680d310cc01685930eea1fb43bb809319b201a477982b51e9d15fe322857e8b131b1c16a457f80aa246a11dcc5d04750e3e4768223043e3b22090c121122a13c45a241218afe2cfa042c1210236009a02ac64502ba0154851889b0aba0014139827100c2021469486371f5a0396306932a80ab0574026827117be039444d855d000a004c139838f0646018402e83871d8a015431b438f80c209c45ef80df01ca226c2ae8005002616247628637028a054483084cb071e478c2be85bd21fa104607e849e871f10441ef807b071e03fc08082d321fa194c406489b82ba0c64322827100c2157400282730b12226c8518084913701843ad8ca1198e02dc37c86d28f2705c41c74085961a2b5c57c808516311576322855c8b8f163495f913c8abb226c30680610b8e038c48e855d04e609c40028793249a11749638913239a23fa48ec6450aba246e62e8013047524662c6807b071d23ae9e68b1506022bfa45dc38511d5171e322889b0c1a171c2ae82bd0e021d5c3048603000a004c62e849b1112018445d863704e60014851932b0a3e246a2e3c645002615740b0c5c70d12058244dc01311351bde923849d0ded1afe1038217037f2d2c0df455d9232004c13986bf0aba247a1d5c3ab15d9245627b857f89ea2ce22aec311057a09cc002801312321afc3ab82f904e2183430186090e2a1c04030855d016e245444490a30c6e24722aec55d0afd2456380801311751afe18f8377070a245431f86030e221afa48fc89b06452476995891b8f762c3248cc01301c60e340a891e881e715ec2c1869901e5245e2598000922b1d6c32086bd0db9244e2198b1692172f5c1aa8a9e92133f4c8808df8920320148a540058c1a0012476ceb104423d62475c6290fc1230e00c81af036200dc2f64753839e1d4a459c249048637323fbcf550492378230cc3551501134e16983a3893a089219cc34d06b629fa11dc6090c06191c32285a9107e1be424d40099e0609146f640058c8e18fc13880050032039407180df00b2017403089170c06182430c8009070e04c42c688dd0d22235c265857d2106078424d908f18361be45ef82d502a64c5448c400980c247340718271000a002493584d3118631bc1218c6680131864301891700c2473402e80df01c60394323863f04e2001413980191202453400487f7047623b49a4833911660b149cd88eb237e33dc01883a317fd2406138924d0c32245c0718645000a09cc47589008c331824301891700c2037c07180e50c7e09c4002801902ba18643d589090d220c440f09227177d186602e926b0c312426071800504e249341b080190c8a039406f805900ba01848e68603028a242c1f389091229242e15a89131216019248cc005177e1eaa48bc061239a191c31f864504e2001400c86030c1216a43d981e10df247ac16e80b71217134c4618c8481230e1c048802700ca03fc17b490186c2088448047ab8f563c02461c8c316952426484890a922b0884810491382e61762487c01d2551242e1248d271b75242611082491c1608841248dfb084a3812483c01900b201741c685e7035e05440a9813f20761b6a482c3df214523e621a8427086237c2474cdf3048a3c1a461c8c308660f9a461c24519d9001630486030e2200143ad86450f6600442d447b38daa1e0e0ae87828d2733443d94673848a3c32002c0050022226a002c60d002209c403091cd000a016406f80e50c8e18fc38a87010ce622e485192a925aa007403d915920c2229a339d1cd0aff134c5a583e7190a10dc2198d7c87cf23a45ad407f980213d4603400581c60174322827104e618fc32380e501be00142bf8059042a0184380807f02ba317428186090c0622e41df85c3004501fe38a87010e22038c02e827104e618fc32380e501be1044002857f00b20854030862f019a01fc1f3851f0d2619cc5df80ee8d272efc6a8869302a24cca03fc57f11f2418403f873d09a603bc01384e91186343c9d948f98c12180c323863f039e23e4481c3bf2876008a002c059042a018402e926b0bee1d1c30c88ed058a1c4438a80050062147c67b933292033be41228de48d273bdc7ba8f6d09063dea2e1c6930b85221e349888691ff3acc1108f6691fb087c77448fb98963df42198de291f3191c31f81cf051212cc0dc868f07d923de77a82451bb1226e1c386470c7e180c44d40858412021247ac621105123c62d486dc91df0e1403243a997820ea2476c23d00f2418230cc1f900b20514032823900f21862475c0610a3d1fde11e80790fc1120e22b84830fee33223f9c81b08ae1fca3f8c4250bde01ac22b87f1103523a61048bc291cf))) (q (q (ReplayFast.packedGroup 6 0x9565038b2714d62ca45928ae7160a077c12a49cd939a023404589fa939b2ad40438a3e80ab06fc02a49cb8346029a17ac3e905e927264448294938f04cc13889030e7252148cf499993323c6a4e2c90504fd228645080b6938707cc3af83a0938304cc694943b04351b8e0d080190dc523760fc80ec8e5f09dc0f9872e850f1d541434591977e2f8c2c88bf28aff191c46e40cf8afe033c57149bf8c8a09fa11ac23504d526f618582fd15fd0fbe1f780d68e5f1cbc88c49bb8eaa25144d54333866601921f2c28100450bd65f783e51a1216f417a49b9a4521eaa4dbd2b3268209aa4dac62b0d5126ce9098c708d530324135430f84b626c413a830f0d5126c612d8dda935f02dc2598698935b097403249ab84ea09fc05e826a935348b413c43ad838a0eb24d3c4bd097e395a153ce551ece3e541538f20919707e446549a391120a6240fd42d2186207a43bc8771bcd268613f9173014d070e0e1911904fd267e8b9827e933b317c4684233846609d24cdc29d055e3d224ccc2a51f01265e1218f54932b124c10482831d5503b635a80ec89cf421c82784e509ce16fc97a4277870609da072c59f0d821ad49a880e482771ea410a8bdf042e04eca1d49938eba1d6c13f498f8ebe16b247dc889052d1d9e3ae85ac8e3f1c7c47d8f5e8aef15dc2324389a4ae45ba13bc38904eb09dc13a464f8d1a193a0d3d0270ece12ec0d34767a04e26c43b344ab9cda3a1c2558e8e896f12dc3e8498ba21211a2327c2d90c9d26260b68c54930f2fcc2e58bf09303159c5f442f7a2c21c5a048c2f70121254679282a31cbd18ce714863313011e3e1599386885b11f42378a2e865f0cbc216878f12a1260e4c1901f09523a624c1c4a709823a2a4c0ce251c5125fe80882211db521861108dc48f4f353c2e587a710c21aca4bec57b22460eb2319d3eb0c6525ee2ce85d1100925e62d293e892ef04dc7d549759c4e0884741496184423f02327c96101d917e62fc864f07b2257a13bc00504ed0bde00e82f700c925ce2538df4864f3cbc7ec8fcb064e3c224b8c7050df222624b7c62b26e125b695184688f1f10dc9fb46dd83961b72397c70b0f1d159615885648da71cf439786d292d711bc59a488981f62222422ca97108a4f62443c887015125a639e872f0db5259e59085cb163d258e72a82a31e412586108824e85ef0bdc0ba92fa92bf17e420c472384062df2199c723066525769b7865911df03fc07d88ef0525256e06b85cb172525662fc841e92af1d5436a45fda42248b22aec7590ab917e62fc85fc92ab0e8c33849538ace2e021c0c381020925466f9842f1f91253e8668a4308ee30a24a6cba9090211d450e494585ba22424a1c0ed0da200622ffc5ff0bf6214a4a0cb9f0902286a481d1bb120524fe49888d0927b1d5438b4899870e226249dcfaf1c12060c74049399c2a060c74749378a9206c249ac31711a124ce34a91d0926315ec2b985dc8be3006403e85f122111c9e39887270da5099e1338b2a925f1ce439986650aed0f562be83d4925b12ac80c492ba4ae3e7a2f8c5f1004d03be3aa80ee9253091492b4927958a11dc4ff49258aee11aa491cc070b963012490cabb0b962af248fc5a30e0a10f4308491d9f7e398c2638fba92370af436849159656172c596491392260ac41508e4092273cac1518e669163282c23b8b2e8dbb070c0d4456b8eb61b72285c3870ad50b06342850a803f183c00f4247848e0b02010c1c500410f3e03683ce8bcf00642f343b783d60eda19cc33915c10586394816086730d5c19c486f898221ba441c603110517ae0ea88b08bbf17ac2ef40bf8cc202fa2b1c3890ac514263ac85088f2b1d2c3ca490988f22e52483c3f72911241630486030026008a0dfc207037d23e600282748be305c4a19425586a6095228dc1010a350c5e2f88316910b221451647639ec61d8c7ba44299ef637842148f74919b0ac41598e56896f12dc466486d984611dc51f47d191f221b43e848f99fc23f8c2638e6c91db23b472384a91ec1128603a84a0919b12f446648ed894a12fc72748db91b6492a46ccfb31f36132472f432d85a20cb416a48bd80320dbc42148b791b207dc177442d865e3fd4704842d1fa50cbe47c832e8b0b4d142c2471f91f61c7c21a8dd8913720143358744911719ac36b488981fe01923c4c01901751d363ad86d48e3f23ec7b240438e9a010a2c4ccc11cc60a8c79444dd97e613dc5f643e1874a1e22199c0fd05090cbe4849101116d09ce92f833e837318243ab81b9015245aa138c889016d05860fb87310d220532077c5a9117a039637c80b6819f0c2c2bf8b14817f0ccc14940938b12057a02ac05321810016139800500aa018458640558c8a0152034c391244501560b081f1000a004c138875711160184077857f065e024c8538567017e428c30f87d917be182430187c300aa163434880ce80ab09c48518bdf00aa09cc002832301ca038c034818908b90cbe0b080ef0afe018444580051972024a077c16100c203bc281832f057a222c3ab8055000a004c13983e1070e0c4446e9323120a2a64186809287c318340b0806101de140c197888b04e6001447583e10126159c0e790a30a5e1a4c26e907681df222c077832f057a01840f88055000a004c13982710c1a4734304860307c204c4188828f0496) (ReplayFast.packedGroup 6 0x252e03b892491e317b408245d38ba623c22bfc3870afd24668d48806896f13bc25b41a789de069a3e5c0050c2117ee063894a8b87189c2e1455d8706157211ac0c1046909a62fd826883f707ec3e549018cf62402454c7291151203e0fb880e81270c7c049480180262002478c75b11e114863988520915f07c448c48a5a4d622ba408c1fb1021064601d81908f671d543d9410d870a043243fc927092211d452e894d0cd20d740858e688f7711cc13f46ab950e2e041ad87ba89231244240887e87b718ac1ed88a48d4f1aac35382491c390c9e3d583269323201c94c903287b70f6c53f4927a18a2d421a6c34d152511d6493848108e925de4598189030e369a23ac475124d25b6567853f0a6227f249dc5690bee4cea49bc5ed035d0d461ae833906a22a3a474c3830c0e049c3ac8542816b02d449d48cd8c0e4d22459ce451eae06146eb474981ee4a64528829081b7036c36ed05304fd106e5338a75083627c2354d2a30d51127e0448a0a893317dc9a491ea88bf49dc05391ff05310b6e4b689b484cf099c23e847b14190976064827a81b7036c13f81c382a211ca06dc0db052609740e1827f062a09e416d85a500be419216dc78f01ae267484a91231dc245bc55f83ef097e506c5758a1f176227348d58ba284bb1e64117880704fe0e0c0f9831504f203fc12e89c8852709fc0ae84728387070c0af81f304fd03f69bf8499093e0b6c13080fc81ff0a5414980ff2219101e22f84068c330ce45ba861915c517660438ae68a8f022c4f9426984d24cba287c5d913b651fa06dc0db010207ac642827f22e60a5e0a2805f0fbd036e06d854704fd036e3a486dd0856210c0b58c5503d648dc3cc8297126e06c424f85d90a5e09fc13c822f22e6035c3c783151452036c28785a520ca18444db800b280d143e287845f11d225dc7d9450f95d62bc4574850f1321002645980088d534b54a3f862b0d52005410d4807958a23344034acb80be2b2602d8026945f1ca45174541a7064e1435386ab202914ce2a0853315a12b1e42b88da958b0ab415482af1cd122fe45f8fd495872224148473b9ff61cea55fce7f1d0a1a8c741474183b21d0483549ef838a27ba15bce65056e3f0a3a9c3d90c4e11921f0c57d0ea60f820eac54303aa49f4274473b8e76398a556c4f517352a8e83584670c4e0faa50cca1917252a7e54f84c7095a39f20ddc04b037525467d68fb10d463eca4a7c46917be253a254c4a909823ee2017c02f005636aa05ac95101692a8654f9005096a3a0254fce85201212bc8094a979d1e408c25a90168b93172419144e1969a08245b6433389c2137c19941018202009a54ac1ef118529fe377846a944b0e1414848a5804e1bbc4524a238b7a482a50ecc170b963062068c0d10351285637f870904e212cc3d64a138d062dc2311c623234925460c381891b55233e37c8705119d0a864a882b1054238f206dca13143a28545128a1b01b6288a399c1ef0bcd1ac653f847b205d150e39982708a771d2c35845378a6e2a9c5ff8539180514de29b8c150a762aaa29bc5370a862ab2107c20f06452a46424822f17192a3661984f518592a269d2847b181d0d3e5bb8b7d069e2a0a2e4c6910b91253e2338465018e4f223ddc7bb1701215e42b894e8e9307340e281a885cb01dc95442e385c60b9419d828900c913363a485cb099a1aba06dc68301b5078e2ce81e294b7296c05b46ef81861bba540c04f08d50d2e1a58a9094ff40c4602499183ce26420cdc73f1da6066a4fcc46b018651fa093c72b024d24ae44483f88a4f1ca429343279256495c193447588ea27e22e4c5c9064529e65e88bd30d0a3162520d3d525a9170e1ef85c2921f126488b890f261d13a651784e89433120450c419b94824dd20cac19b032a0192391c22f0c861c8a52dc1bf0c59137642f84dc94b3413c10c889894a70a048964a518cc248ba19dc065067623ea527c1831c35221e2cd85990b2a3fa2399c733110d25061d2911c8317502c4a041118222062a4a0cfdd095a3fa2496d0251fca12c480d4111822224b42618940925b04444968fe2949b04cc27484a58e5229320c5d10503163f9c252901c8c6b172c31a4a4d8e621ce41384a4982024fd2123c2a11ba63bbc79c8f451e8200ac1234a4185664dda51cca3905660a847a44a399f7e0a947944a2f8e621ce439e82708bb317d42ec48ef91de0a52516d22d209e26d2514c9b5209e41c24a0c4ad1fb115a62b4927a91e712cc011478f91e6250239fc78f0e7d23ce23d88f2842f4624827840082f7085c0df86ed02f527fe2b8857b0afa3b4c46b417b840e2d2c10b82150e1a06fc00a801702f527ee9de914f1d1612c4738410d8c0604324fac18d04e927be0e681d9122d27b635386ab1c390efe09983be93d701d40a74043954e010c5ee49e98a7e159a27dc07509f526f64de80d7060a2b7a4f3d32f1099279618582fd179d278e04f809901050ae615c9102907b003c45342b9907a0ae24f0d1171ae121d64f8847714d921ce43a8e4710e6395a4efc61f28b1277603b841e93b701dc03249d98ffa1be4259890493af1d2c8f049d5964611dc50346518ca250aa4e9c3a5093122164e98a50885b10b444249d188ee274427b84f11891274e27b84f114b52746626847709ea30f21f7c0d709ee0fba4e7c4a51ef1)) (q (ReplayFast.packedGroup 6 0x1b1c35d8907245a18cc2468093100e0d4447d864322b623642b74633912e1b42249c01100ba016445d849289db09dc0a384cb0c6613b2332c6ad12560b42319c15d02fe09b4361875d022a17140308059000a1ab43d988b5198e51d438a878b0d262a244bf44ed80ba016445d85c5092709dc3f0817f02a6057403083132746054c0ae84ef0d861b32189c75504ee07c43c388970cf20b44189892a82ff0014030815d028e140c276863312ce13bc0a988df01c6017402c801301be22ec0bf827703e217844a1868f20a626f456182a682ff259c2f0827511d621fc7bf8de51caa4e7c91f924102fe06140c1937b092513b606f924f03ee016426586650436413c2be85bf082213b2332d24f03ee01840f8909b10d6222445786e08c67004c07186ab01be09dc3f0815d00c2237c0a9814700ba01640f888bb0cca1a3c0f8800500c2178402e940d0c66104452489650f31250e030805d2819199613b81f101c6017402c806101be22ec3f0850302a60574a0686650d1f1c4488c4665800a17840f88a1d128615f42ba868f0f3202a49e991190e2a2b0c2298a490cc9250e19688ef190e2e32355c0df02ba018446f815300ba0164277800504ea09340b388bb0d5621fc00d8943273e455491f49438bc24b1c4ba916f075213149cd897e90ff262c51646ab80ba016403080df04ea09340b388bb04ee1f840a9815d03e20014928905d0aea0cb43c388ef10fd10460f884cb082115be196856f0d5521ae6b3909a88e3147c14d82d505a20d2424e8d7110d62fb460b8471181124ee98c82d48d9b201c366401b97da306460b801b1811243e2d394728d9b2a0c5728b7d22aa2e32316c59d0d761b3421e862d0b6209d436881148c5b18b44a1485590aa0a52479c61915d629848a98ae291e34da49a8469f828607e4073814f0d3e08e2474c07b08391b0e2d182770d861adc38886f9087a006408a89fd04e9148e291841e91c71c2c38086d104c6296a470c11512cd237e5f7820d0a050c1e18382fd15ed0af60029053057a26aa458c27720a626ea195c571065505c6126816702e1223620380b50e7e2982394c2631119197632c80fe8b8f0c5489e908f0e5219742e383a091034de454d45b981ae256c5b68b8f169a12243a585b890ff17841d4887f12c63c641a8896690ff17844ad86191eb121ae2f08923177a027242ad34b05151ee606f87e08f271c54197407d954601f4516409d9ece3e547c3809d1ca903ae10f8ed0813b03ac04e478786ee09d42fc824d02cd14963808524866b2c041a98a6682e305c41914331a38e09ac4da936a82eb165c84e417186ee0cd40b88175066223848f7435186a21862393c6d90e4e1cd631b81fd09111c9e36c86e712b6190c80646e79336505a300c60118391b4e83892a313691abe1cb82748c632aa423d896a8c03087c77345f982ea1e4a048c387012114ce2998c388be320c4419885d108e18c435745c982d640f442a8958820b074c08286ee8aaf14b44714551810e286a296caad01ad124e2b38af680e734a4039419f814e067c3ef445f921e2902050c013004e23c4050428b944a1cd2040c0810516175c13f832101010a2e04080130516168c36586c50d721be40fa840104ee10f4479428b81021404369828b0e4e0c64190831f02a2100410b8157028a016c02f827f04ea1d6c6d1824108be220413586870f0e2724835886b0be10e262b38ae286d7159c50b408186d6020438286f9071232d4529438986d6168c37c87050102004c13f827704f2016c0ae831b080219f42c18391138e25ba1b5c08106d6017c0a883890b3a44b487583d507ee4d0c2d9827704fe09e4207839f062a157428490ab09250e26040815d02a2017c02d836b0026100413b827f04f20e5c1cf831501b6413c21186070c1e14b489983d711d229342a1854b08a224ec12f887f080e08bc1c4452d8c1e1004009896f0a5a02a43d692210e2d14b682785bd096615743768e390927124c51087b886d702040eac31b04fd020631f86450c8e09dc04085a30c1a27640ae93e8810318fc0ea801304ee02041cb889d06450206322827703aa183430486030eae004c1b58543219e0fd4026815102ae017c04085e70a5a0c8c2e4869111320e8c0f0840f0dd6411434989608a5b183400987570c0618240ea864506d6433c1fa81510102055c026805f0bce051413b854304de0c54452852d0e2e149c28486e70dd6124c2fc89d3045e0cbc505452d8dfe103c50a854d135e196c296855086d7191413b86090096205c24d8871219d0756322815d0c12180c3ab801308020c4410b81d506d60dc4380845f0c7e134e13b827088bf01342ab827704ea2884440826a83ab0574188821702a21824301875700260b4c22f863f03a9117e0ae815105a60c4410b8401009a183430487570026155c2698a2303c209dc51088df0c02103c24d845f07b206c437588b10d260022458c8b102423b82510c4a118a9287e3198aea8c03237c34c8600852f0e944d7408182ae0204642829694170fbc19346958d2a0f4a4c8c99101ad27fe8e889ff249927f633585a907a5128e0a984a293e711bc23e8a46932313d4510474d8b521d32123c2471f5925864b08ec6925b3efc7da84b51cc5062e0c5892c8f7309ac3dc854e923324644c89033070a07724edc3d91249) (q (ReplayFast.packedGroup 6 0x2e402ec36f02bd0046000800500fa0184087838d00ba17840f88151028a50a418c884303da01942b18ac1017623c492f8129067e004205ec001000a01f4030810f071a1ee2048c3d5244501f6071805d00b200040f8807d027e046404888c30326037c162407d80ba016400081f10bce0dd402c81f10002017405f8061000a01f41e3925b239a15d42bc838d0e3210fc06f87e10b1a418455188ef0e4d01f602c81f1000201742f380bf00fa02f43898718817b059c126917304e901f606f805903e2000402e80bf00c2001405e917302be04c409986d904ea0ea4126816711ce01f409740bd800202f43f040bf83e200040a280df00ca02f6009838c80870464021409d841e09d2048c1a50f120652021c6e303221dac3c44011817e0e02000c27703e200140008043017a017403085e101220b5c33c8043017a07c402e8059002209340b3809102a2239c16282d700f2000400280610bc2231c4c688b08123010c0008011017a09340b3800500c217842468341120e07c443c925300ba01646d09189013a239c072801d1b4248b4463822504d608c414c82d1012102760008011000a01842f081f11b42462402180bd049a059c49881450ac617e437a867b04d5010e00081f1000a017403091d30bc2010c09f8275022a037c42682bd05ad010e0008043002207c40af8133000a018402e81d323a617841068275022a414c483848d10f2178492988ef08da231c112855301232e349df866e80870004002806125e209d200dc12103fa0fba000c05d00c25034008809102fe0b1c008809d027e000405e81f100b20174048824d02ce239c24584690ade01841e782c500f217e4265810702fe09b414d800500860a3c07e923b00360b2c1618bbf0bd20c9a00dc061002200145df801b0ca24c141e240438a46147c67b804308a6146c3878650813b00040bf826d03e2016405e805d00220244126816711ce0074030800502be092c099807d058e147c04e866721ee0bbc50e8c1718322f1c6098f671caa1514160409d8a3e0a6c16881a708e2127450e8423013905fe0f88059000202f402e8011012209340b388e700c20b5c0af81cb026604c403e826d02fe43fc36c895d046e0d2c143838e82ff00440f8815f026204cc00e8005075204bc19590f725ea0eba097c15f026605fc097849d075d0006000905304e90b1e33c86d8834f0e8c16840018122018402e8059002207c400282c702be069c0e581d3026604c48e683c724b615c42ba8579000223bc4738d330e4d0b1e02e81f101be0b5a0d3c00500c2024402e801103e2057c0e5812d026604c492682c714fa43fc36c90f704ea04543ae89170aa60ebc0d384ed1719069e00283af1dc61c4c0d343af85de4efc96342c7802207c40af8131249a04cc09681d3000a018413a85b9177e0b1c4aa90f712ba4464389865509550b1e4f282c685df23b464142c796ba28746b68bc6854f0bbc4998bb680872fa46038537008505fe153895b143a505c4d38ca4812300140308091063e0c4418d8145075e158c02e8059049a059c0b985f910fe148c00880bd0ade104494b8b0305f2128c1638bbf02fe3ef2291cb1b1556305c60c8bc717da30545f08c0921c21d441bf86830dca185439244a38022016402e806102a202440a283af0ac609340b383110bf221fc05e8173082250341124411828a01840f88411079a15f432d92ae875f02440b8c31b04e902461d78091002202f40a28563049a059c2fc831910fe148c19f832106ee07c4561815105f2018400281710d8a128c4be85a30df227f2251c0790bfe08fa0b8c22f0ec21c8a048c145075e158c12681670bf2017402c80bd00c200440f8800504da05c41918b030946177438285a30df21ca44db88ad012117760a2815100c207c40028849078e15d420888fb125a08bc4ad898289472c6c0fe8b8c875f038c1d7832104e90ebe0a2815100c2017400881f1000a128c0e68275073e1abc00983150bf208e456183af0f562efca0685dd0b461be433e8583138d17761178a9115060d545bb456f80c2478c2b8806125a6478c9a7857b0afa1044526452380c24b4c8f1934f0afa0d02251c1f1028a1a721a0c133082219b211bc1cb06ee0d0433b8b5503f216a411b88e689271e7c4b9446d8bc21ad42cf86c126a221921a5d11b06950ebe4b38ae50eea3d1a1a7c4b307d50d2e1a7888106b20d2a0bfc17f13d2261a189c46d051301ec291828882ff2ac42e58aae8023037c008410f8b0215e42ee401182fe13fc030805d00b2001413b80130fc222ec08786c70d76241c008826d0c5a19ec2a94093843e38a2008c01104ee024c48d8786821f07c413b817f09fe051c008801309960f3402e80591176054c0ae8943062609b4361875d00c201640f880050d5a135436a88b50cca331c50f9475021e236a189c05d00b2004400988bb04ee1f840bf815302ba0c4c361809382a6057427784a3100e23ca008c0df04ee05fc03080050022024c08a84930d7612341d786d089db0bf45e3449382fe024c0f88277028e09b43ae84ff09de018400884cb079a13b402e80591176054c0ae8005281a1b0c4fd86ad09aa1b5449586650cfe321c5a98bb1150e2de45d7874f0c2e4dca049c1f104ee05fc27f814709de0184008805d00b222ec3f0815302ba001413a849324a6) (ReplayFast.packedGroup 6 0x5b400981a5022a04bc08681430346069408e811f023205b41c281eb031a03420a1c01104f504be08e8119013205b41c281eb0022004c106858d00a60634377884b23a643fc917410d8eb604341a1906f0bc504360c790fe813305b41c280130132055408c811f023a053c0c686ef179a1d548ff810d02fe013c106885481bb11941348466813300440b68385002602640ad836d022a043413f409986da074c04c816d070a07ac00881ad035200d40cf4099825e004c0f5809903b6278c0b6836d108503564ae83468133004404c80c9024a004406e80990192035413d40dd81321d6c06a80c911f10266097816d03d6152c0d5809f0132050c2808385002207442d780dc828700440f5812f02da152c0d6836504fd04be2a5850109fe04740b68385029e04640c6801100261bbc0d0811f028607ac8858459063a013c10687492532160c09741a183420694a078077056a1bdc2108cd70ae651ca0e7c22311fd035619080d48397072c0e7884c88db25742c442c783ba0b1a230c02b048a33621bcc5f506f1106e40380d68823086c2be89a2846b008c16c823487cb270c13c43d585aa00444e543d183a600d43ef43cf88fa4b321e4ca3508fa2ffa1e2c9f925a90ece22091cc875f20f483243a9894a1392047c08f061a10b21c7c1c5239d0e3651d84f5146d08c600e800d0462153a1c0c31122450de62d284410c21040600883f725b5000e0808eaf043e000c79141398096437a080c3791e96462400885b70c8a058c13f81350271028602581f7006a038c0a8814502ae1fec050810100c90de600182231e450d463468956869f004413c434b83ee09e4131880480c70044031400386960044001834f1e9619149ca400380220d2c0a8815d1e920d4472180030d5e3cfc3bd922d28d23cc425f8b1a800737547218f2d05a608bc0c18a610362000c9308f30800712fc2b2907f00050d468488d13006a1024052819d1e62108c1179256869f0d2c00883792122012c95680631de200d41e8434b8022020401c8d13028a055c1a5844f0fbd0d2e0ab815100b60514008808107fa3d2c01c8d131baa0d2c13f8275069e09241228f2d1de2213c4d6434f869e0d441bcc2211d5d0d4644f8274869f37547218f2d05a608bc2f38d9886973754721831b072e3cb41178733030609245304341a45a249a03dc07b0fc1067601a92b1212206741bd427184e20d3a19cc11922410cd638386fb0cf20a042ed43278a9e09e217ec9d310a10bd617a923a85ef0e7403240bb893e2c92022c0bb00890b063d582c085df00dc0af42e9983a088c30042e3848a3be216bd11702210b1e17188ee858306c403e817a857b39447498e910db2337214cc7570b3e1be4301863d0ffa0f92147d3e907850a1e0b291448507004413f417b94de00444f8828702f613bc27b84f114ee29c453483c90d160af445587550bbe02cc16e80b714c2424c5318383070a299c532833906ee0a0c67e417b85ae29d400889f103ce0af4455875702f60a3c53381f3062a0e841378a5f015e0a6453b918306f10a663ab82dd0dfa0b02147c17b0766080c416830d10420b1c53b417b94c605ec8298a670602080a0bdca6305ae29d453082fd0406299c0bd8a77051e0a620bdc1f30706298c53082fd0eae0af4190811504de0d9c52f817b132a299216bc2d714ee00444f881e7261620cc423863485af00444f881e7261620b4410862f058e298c16b8a670602106a16bc01113e2079c985882d0f9220841638a6310621f0c15e81150692414c1b38a6114ca470c539855d0d1629c417e9362858f456c15e88950dda1bac5378a6514e64dfc2989147079229c2160c8950b9e135215eca690e7222ac1638a750c36187415e8a770a0219ac12042bd857a004443a8a6d058227c2163c62f058e0af4536801113e211e416042c794ea0b5c1638a6e85af29d453b872b0c261ce4008850113e21b6c17c832114ce079424093de858f00444f885c50c261ce40f38481260e13c4538904124be4d7a15ec61f0c561da415e42c183ce431c05886130e721de43be8803106611841bc83cb09ea4d7c53842bd802227c2143c48114ea0a1c14cc60d14d50a3e147853d14dd0a3e8298a6106161d2c143801113e2079c2af828f14ea172c2f8866914dd0a3e3a5828703ce157c419877d04de414452f428788f611f453a800513e1092e2b38bf0846f17d46c6421d918e4d0a107c40f08a507e613a86af22e507c61c5827483db1d543c58607111507564888e56834f119423581d30a1d065e15f87f8821f07e4041810e82ff047408c81f9004e17b44f5412f8286047408c81eb03f2043c00a8075076e1a7a087c23f047a063421541079476021c5584105a65e41aa07ec01103a9039665e8a810439038658f84811409003e007801700c5037e17b82d281bb011c06540bf839a041205ec5c3037102ee3ce84931bf902e651c8ae4813723345814097816e0ba43ea407d80fa36b449c407d9cc637ac0c28fba80c32a7c550405986720d4419a86188087138c2de865b0d31004613b800103e2004404d8059023e010a02cc0010022018405c805880c302fc03080010022025c04d807d000a043c3d840b9802200040cb80dd0fc1016600c80e08023000403e800500c2043c1c68059017a004405c82c523d102e600081f103a6))))) (q (q (q (ReplayFast.packedGroup 6 0xe1c32742e18b3a2402163c73d11510b060fb8a5883370a6c0cd42b5819a2742051c8671205000600080a284f7198419d42698eae276212ec59f11b909562d18970847b13ec11e4235803207ac49b4233807e4162114c41f1296106210dc64514a5083e00891fc83db183c1dc828103d9082e41b81071bad07663df93fc83af25dc4598de30306394a0d5c5f724d6279a0d3c25f093102962ce80a50c8a1e6484a90b511a2267495993410b0e17cc3aa889504ee02dc34589070022448c2bb827f04f245cc1358857014e071488c820b0e2a0d9c987869303560952052c645012f09dc49a403b80761e6400881d7127e003c239811506360c540a8892317120a54489403b80221f5c008809704de2d6c01d8bfd1462079c0528b730f6e1dfc82840a5962e075c11384068077025c137914d162e00440eb89a50076101a04bc0112426187c3af8b1703ae0e0c4d286030c1200ec0528aa7057207cc88c826f229a07640d3846b0dd64b3c063809711322f741f383551b7107660eb826f16b645343228011134a00ec05282b9154e187c3af8b17070607645ef9479017a07344f7910d0dd62f74601822906aa1f3a0ecc3830ebe187c4ec8603162e075c322826f229a2f7c5ad80bd03b21bac37686ff18062f7429a894883b31c5c28e8916814b1824301861f0ebe0e0c0f78d9d04de19140d38bdf017a029424d8899122e27bc2d485c920d5029639886ff206a06bc144906a8077187c1c180a70f2e516405281ef1b3a00ec64581a728f222e437f880a83af0dc45c481fd162d01e613b916504b64ab44d8827500f20b9c17b41ab8ce63822082c0d90f0218e2012c7530ae20f1c0d5862720d6030c23285bd06521d042bd8571004a472c1078610804b0414313906b08ca16d43a085810af615c4323802513b21d320eac69305d106ae313846507c60ca483580c3039a16f43a0846904f2126c30687850e0222f2082c62708ca0f7c2de83e30ea61d0423481050356437c0ae815104ea0e5c5df840f058106ae313906b03a607140e6846507be0ca43a9874106f600dc281815e820b189c2bd82b5020906a608b8a96834700d4071946482ff06a4739817f1d0a068c0d5417f82fe013473b81a903a905fe0d1817f1cee07640ea417f82fe3a6411081d71c5907d601a92da83ab18bc0bf8e991ce616ac1e585950446088472b8e2d0096205c0ea90fb0fca1d942e6869b034605740a28e9309d62efa0eac17f1d320884716804b1ce6068c03180351b6210cc74241ab8022076c0bf8e99035636c4111827f03aa092407041ab884643ec3f190670fde00d42248e7b03564b6c73b41db80221ac20ebc0570b82068c03180351b6205fc0eb8e9883b300e403141d783ae015c65482230436086472b881707020b840d18ae50da208ba0ebc24528da38d20d5c457103633247168e3521224ab20d4d3f9034705fc74c81a91ce60fc41fd8e931d0a00e400880131952088c1108e571c5a012c40b8157028a068c12081d104ea098412d80651c6a17b44118db1048a075a0d1c27904fe068c91681aa83af012c1fd83f1102e469409041d184de0c5492641ab863625320d4c01102fe3a641da80810446395a0d1c29b04f209fc1308263072e0e7c163822e8343012c88a835f03e601942f68822833f0f9413a417f82fe00442ce86450bfa09e20bfd2531ce6166c0198e8524be39dc0bf8e7b084a115c1dd87e30fde419c40d8cc91c5a517c71a417fa4a6004465485f502fe38b40c7821f1cad063e322801101024e520bfc6450b3a16dc1a590ea82b700d4a31414f853a000a05ec013017903960df80e482870ddc1c186d08253426c4088bee80a3471c4da8051066104960d18868821b2e1c04040d581aa16b44c7872b064d035613f82750c4209aa065c02d08190306039849c813307ac00992371595020e0f58013035a06c40378169006a2b2203ac011002607ac280815f00be020c099809912d243fc36c8a7d1b4201d413f82790eba21fc36d8391029a1a243d685a70469026600880990d9209fc3888766813302642e885d503d614046d091890182004400985010e8a07ac02d805f11ce4b443508687046a09e2060c0110026017c02d85ed03d6051493880648133004446a832104ba07ac0e681d90a020744008801300be01d46d088d5063e0c8404c802703a60fdc3f386cf0ba217540658265025218ec17e4099818209f203ac1eb00220e140b6809900ea0354086842b02be074419086bd0506004c2eb856b0c3e188484880ca821b02640a780d500ea074c08681eb1b4205b40088145231226344638143068e09ac09285ea8287026403a810d028a26340a18365118e0354008801304fe08cc2e94143828a0044009881d028648ba0a7c10d00ea0da418f82d4821b035403a809902da0e140f5801100261b240af810d246600d44f19235282a1bc41bd410d81aa01d40f580990d92057c6d081d312ba2f3206ac09903d601d46d0810d02be1b6487f81d301aa053c388881c829f00440098143806a278c91a40d582da505406a412f93aa11f42378a08821b07ac03a80110132368418f816d06da2f340fa81ad03520a542a5927681a30c8414140758232047403a8321028227d42154075a3fe07ac1c2816d02320434068807100ea1132086c01303ad034608f81190132) (ReplayFast.packedGroup 6 0xe94260911309be146405b40cb831210dc065407b80ee01ea13dc73104f60bca172c05f00b60dbc3d841f1831e12a4496416d86aa063a061c16d06ca06b2016c02d01d50266421816b013101760f5801303a6011c061805c81b303645ae413b826607ac177837681b30d3c06c85d70a02059c31f86090c0603ba06cc0111422079c0088a1101b211f45af860d069d03665b3874b027613bc90780d882770d3c1728b6303e204ec322809483e307c45ac8ad9063607f45a942e583e22d641728b6709ea44ec7bd866706360e5c0a8873b16a503665b38b5d069e1d2c0088a1109de13f42b091e116c620cc5b086810efa036405681bd09b643d2172cb6705ca2d64185905316a50b961868b6685470e2c9eb835b0699073e05b86eb0941014e029845880d3024432080910eae01a201dc03b022e4f6c0bf41ab848a2162047c08f02fe0a8c001408f854a1dba01dc117152e05fc2568e86805b00440ae803b07ea025401681ab0fc61fbc0478ebb1ee2329c40d845505ca3dda0d5c45d21f5023e0ae809500760fd4047827904ea057404a802d0a1611740a9814702b2270c0d58711043e141417e8e2a812b1474963402d88ba057428581cf005a164c1dd87ed0f461ddc216827504f2051c0ac89c30356088c0a9815d0a16073c22e81a904420252172c82705ca11c204ace9d00ce091404a8d8b02162c92216c03b07ea023e916845d02ba13bc0a9850110da215c137842d011e06a426285668077057422e84ef02a6143c0d4803b17fe13144c0450f88ba00ec47293aa88bb05742118d6101d6142c0e7850f086614720e7c51b08b903ae47f81cf01d5147610f82231db9146e10f82231b85143e963843308b9142e3c2806d00de11c223cc9f7156611e455d42779b4a08846d7400184ee000210dc277043507b613b81ec89f709dc3f4441184ee104205ec277017913b613b8742875f09dc1d7407b84ee01ea275c27709f50f4613b83d084e309dc138429984ee0a6219ac27706690ea613b83a8814309dc05044e584ee238a271c27711410a5e13b8296899709dc44e433384ee0cca263c27714a5130e13b88ce898309dc4a0419584ee065225fc277149912ce13b8542877f09dc1df44b184ee274a134c27704d112be13b89c681db09dc07644ab84ee229a12ec27704b9129613b8888894709dc43c44a184ee257a24fc2771289126e13b897a893309dc48f41b984ee06e2249c2770da103be13b80ee891709dc473447b84ee1c0a238c2770fc111be13b88c888b709dc45c445984ee2242226c27710a5111e13b870c887b09dc3fe405384ee014a218c277101d00c613b8030803f09dc00f442b84ee12ca210c2770941106613b849a881f09dc22d440d84ee10f2142c27705090fe613b840e847309dc11c43e784ee0fe21e6c27707990ef613b83bc874f09dc1d343a584ee0e921c8c27707210dee13b837a862f09dc18b43e384ee4182162c27705890a0613b828083bb09dc0ee411384ee044a074c27701d1039e13b80e6816f09dc05b406584ee01921efc26310510f1e4fb8abd13ae2aca1c2c27710f50c6613b888e858321c416042e7809a437a161c2c30ff1068626281a085c3004c33b867505b20d3a0e4c3190d1a07244ab867722b61964009850b041a2d5427f91c705ce0e1408a8274839309dc009850b041a1a342db83c703920b821e3c385022a0a0a1dcc18f070f00dc3fc438584ee1a3400987110da2142c33d831906a10e0e08f881c86ef09dc0f587cc86db04c4205419d84ee06721a3c03928ad0cde52b848118ad0bf697c8ee885ef113c17e406984ee01a20d0c4c302fd063e0d0818f0846473472c82f703460cda17bc18f0846473417b8e588343068401c818f0846318a0d0c18f1cb20cec0198e45068e068472f43479cb2063c17bcda90866397a0c7c2f7068e063c73382231c8a0cec1fd844b1cbe0db473142f7868e0bdc6d4802b031e399c2ca82211c46012c031800d00724ab472c8e31077609143f6877708c2033430688e104fd0d1e0c78e6706ee0d1c1c0d45b06750d1e17b8da9031e399c01d8b17044209d41228e2304b638c217bc18f1cce397c17b845106ee0c3e13b834685ef068c72e80e3006a063c7338595061e113c72c803307761f8c833838100e238c4664845725b6396a038c0e30f7e01c417b88008703063c187844f1cce0cec1bbc2231c890c3e0718785014e01bc5d941a1831e399c21884251cca39742fa870f088e05fc73086a50c9612c456290f2831f397c13b92530c8a00641878da9002200d40c7827f1c8a087c71185b703410c3e92986450b3a00440c7921104f239149168927043e09140fe8e231c620c3c4a6436d8aaa399219bce5d084a397a11ec01107e202020e5c0110571015613b825b066e09d41cc839b039601520ffc277047902ee4e680bb02f506a60ff8e20830f1bbc23341858352061c0c28dee8353293c7e041178352045c26384af20310da63e8886f096e13148114355923a130425d8fc28697004490943478ff61e120bac1751abd0cee0088080867343243e0905e86631a0c57e43298c620014097400182660e9c00043278022029a0c8c2770321072e0e681ca850f14e4143431d83e6171a13dc73704f504b60968338809f013c88a42fd802248d217bc5f722c903b62cf80ec85cf)) (q (ReplayFast.packedGroup 6 0x16ac0fa862f0c163934916825721f61f8c3f290630eca17343518e5108e2142c4748da70356392a0fac01104fe07cc03281f5048609147228da7006a4ac20fac01106823932028c219209e170400881f700a20fd414c857f04fd01461a38e4728da38bc8278e4d04ae43ec3f1906304322f7c1268011001e01440fa909b1b4e091411580e1162e0c943238605077909ce99d88b684af109421982539c96068c6d340c383de030a104c667100e0b54104423186f21104114c64703a9082633384ef1caa1b6493242038b82015c21840d3843e3b62068c2290a4d02b6390825680ef18843ab86950afd000605680d10462000455b800513ee034c54e8077040611dc55990a70fb220642b3839504ea141c1e5938b095a2ad2069c0ad000a27dc0f3823100ee03440008ab70d3623140f9875f04de05ec53d83c70c3e034c545831509960e82069c0af04120b7c3e387c50efe1ed4069824504a508c6000828d156d02b60008ab701a202b4068869b12422aec03b8001156e1a043598863106a004413989f6815b13cc55a407780ee2a7405680d080ef0c340684001954e000403b40d184620af40688abc846308c415e828284630af455d801113ee12040f3874f157a2314553813d156e08c455980b10c2a0724545805f00b60dfc0958685218e110c3bc852f10061db441d89090dbe1434201885b157108c65538abd057a004446282790a0207cc3ae80c90c56072402f805b09160c143988459046221fa182c5010eba1b6c350859f07ee0e4449242bd957a231415e8305154d0af615e832115790c162eb823a857b0af45598abd154e0bc613a850707b2220a15ec00513ee11dc54e8abd154e140403b8ab7057a0a3410142bd85f20c04a12868d15150a362788ab484e713d467c40ad8616414c542407780ee2a72000c05b09fa44cc0f98001027a2af4056826f14f6430415e8d0b15160c1410493ad1d6d02b609e8abd00b6017c27e91330022004c09980ad21823b7c4e084e705320c54460940307ee197c84d818d08f215046a9828d081d02b655d813d157a342c54580ad060a29ec19c82090f4a353a056c1f3015a2aec09e8abd002227dc18282f1088504f6099832121aa09cc09e40ad802227dc02d805f002602b405883e3156605cc1eb86d285e32af40f9801113ee016c02f84fd0026079c1788abb1242261455983d728062704545906914f6032483889b507c605cc95142f189fa07cc000913304de474453d82bd0f522a2c1048eb70aaa3ad215ec26f14f605ec18a839715160824452836080ef01dc17c830d157a15641784077802227dc02f84fd002604cc15e8ab321aa41041eb8abd0e724a5c1b2830714fe119403b849728fd0d969d68202860f13f400889f7026611dc8de8ab285e32aec19f83cb002227dc09982f11566435455342f18ea2207a15ec1e5016211dc17890c707261c743bc8abd100647ec19f41c1838213e20d2ca8d09ee13c461b41179d723e52036c03701c61fd4958806d0589006e82981f3034a057c0e982992132448c2be84a30b7616fc8c4826f040e23bc5aa801b022d06be0fe8120822f2d54195867101ae0af4509911908f6045c5b78bb1060a1e9a0d2c1af077e012c0a98151027e0044009840b034906be025803700c6054c0a8813f03e6004c1df811f060e102c17285ed13fe01b41b281ae877f054409f804b077e0f4c153821487a7012c01b815302a207cc00983d304c2122a1e9c037003a414c09143bfa0a60e1a0d2c1a507c90a660f9813114a909960088013026643f40af804d2122197a100d399162505ae1df850282cf165c9f0412d837e430204fc6f90e0a08a405b84190b464d0438880190e1e0b6400881eb083a36741a782630c5605ac0b383d304be0994645844f013e278c32b8659032204b414c8163010228cc150895b1faa3cf4808900704023fda14cc01101a905ae37c8705045202dc20c834f0c561c4400881eb1b3a1c3c2d19341003206c481f9035060e05ac02d890e848f101c09082470de505ae0f581af02d6335a114c2990452107600886dc8533194c2d182d90cf908a632987390e2200642d1860304d228bc482871100320a64301860d000a168c37c870f05b20cac170842d27d210745df8228883b00645fc8d9d08be07144924229800a08a49e390b9083910b608f850b036110769f489b285b319dc37c871100320b6430185a908310b6600882d885c32e1c97681b085b31be4170844d133d06ce00981b282cf09340b382d886eb1be43828299098d05060a083b686df00e482d410f83d613ac087436986ea0b52183c11d06ed033e067836903920c1a1b4cae3019e0c040e48ade86b7524c909435582620dda152cf93054a3c7a0d0c4b70fa20da40d08e8e852f202424f41d58c7e1c5438086090bea004c24984d30b52075414b8355245a11ac35781cd13ba0d6c83b429780261c04265829703aa19141aa922d0d7e1abc016cd6100590d6e009850300410d5630480130bea1c042698715083a290400e84aa852f0754304864527d10756009870109961c54827842b0c8a0a5c35481f90d5e075214bc7150e02182400985f5092616a426984cb052e14a4215804d24da0d3602f817285fb17d4a3284490f95044e37c811285e71b1c10dc7050df2086a011c5a30e0a181c215802285df) (q (ReplayFast.packedGroup 6 0x1c5438786ff024a21a46ee8dd71bce06ac27786030c12006420c8a2f02b608ec306852f056611cc1b5847d0aad04960d586030c121c5400c86ff083228bc31f870f0c1a1c242a484b1024a379c6eb8ddf056604dca2d8dd883af1c3c08f8368824b180c304871500321bfc20c8a2f0e1218fc2a484b122e613bc38780050a5e2e1c09288071ae20da44a941ab82c2180c304871500321bfc20c8a2f0d2218fc387815b047618340028709000e06ac8b9854927d212c45118bcd03ae049440383d507dd075e0038de71bae0e0c6ef84a7208906ae0b086030c121c5400c86ff083228bc348870f02b608ec306800510d2375c43b93e90a9a288c239948f1531058630186090e2a006437f8419145e056c11d8161177e001a0b0c6030c121c5400c86ff083228bc0ad823b0a05056e32281438e121bfc140912d0e121bfc140859d0e2a00643878143118e226c16e85f72246004413f8279075a44620a1c5010e121bfc1408645277104be346849906a1015665782d101ad001e0eb804b025e001c008801304fe09e413080551bc200d409c821703e604c41d3848a80ab001c7b1815b21f61fb43bb87e320c604bc0088279049a075c02a8ef700660f7c7bd856d048a08ac0d5926924ae099c493832506a63dd40be829b082a3d540b0814283af07d47c8412f8ada04bc6f0803505fa001c7b1815b03ea3e3487d82210fc63adc83381d7027210042e0916311ea085c3238128825f001c7b1815b03ea3e341108eb700aa3bdc122812f0c1a2c5a097c00703ea3e341108eb70c7e004c10b84010b8215fa003c0070c7e001c3068007025e07d47bd856d06523e44301805502c23bdc2498996825f15b4003812f0c3e0824235944d071d08262b68cd4825f335485c40078ada00e482e80111ef601c44938857000e113c6f0808708ea03768b9828280e30fc401ed22d069d001e00881f51ef601c47b1800706f200f47c8894f124d00f60388f63007215b482e80070ada3dec00880711ec62e1c6f082451dee4acc3fb884f06f21c5412c8f8b1eea0fc47b680dd0922115c525400780e23d8c01c8f7b0c5e00f40038f75025e102417b83f11dee3db412184831eaa109c38a8f8a825f00f40038f750c5e01c47b18f7b0ada378421482451dee01541048eb6800f01c47b1800704621fda01ec0711ec600e42b6944b0c1a01c47b180111ef6281c214812f0079082666a87f31ed901c6038815b876a00447bd84230ec610cc0ad8de080e315b41048de1006a0bf47ba8f7b03ea43ec3f1906700e23bdc66484571eda01347c681d70022004c1108eb70b82458c15d8bdf209e04cc139836d0c0e029a038c20900e23782104c1f521f61fb43bb84611dee01547c841f583ea494c7b141f59ef615b432292111eda166c019801104fe0a3413c8eb7245a249c42b81fd084625341dd87e30fde206c7ba844906e21fda0ebcf7508aa11a466481d6825f04bc4ef826683af48ac77b41a986f24f44232414f8522294414a412d878615c493641058546242a011c6f90e0a0e4401140cd855e053a065c0d70d460b8c43b406b893a0b4a029c29d125101460f38104805713fc88b401f803e06a4015801f1c4216742d086452422391c95990b51c9238bc72587f11c9900ae00f8e21084606a42ce801124a619149088e4704f209fc724859b0066393491683bb0fc61fbc40d8e4b034611148b9892708ea07f40eb83711299007e146801f00a2108c01540519c9a015471780511b4e091400f828d00d60044029834707ea391c7288219041101ae58b91cd04ae391a029c0551c5e01446d38245003e012c00880531ac2391c10c9257100e059c047405380a2369c00f828d1ca21004129820880a3015471780350346393472581f505bd007e1ef804b003e191c02886f9025901461ef828d003e191c02a8e2f04c201446d3805300aa38bc6d3824507be007c72680050376391c10c8b1701960332029c207087218342d181f700a617d4406816113b6073a029c2451c9a0014a3c812e80a30f7c00f8e4d0c8e001402a8e2f009607dc0d190df1c96014403585ef1c92115c5d58e4725164944a288083038207ac1b6870100a5007e2d1828d00aa38bc02582bd003e369c01a81a31c9a392c16fc05100d617bc724845717564a24723401f8df2168c72a820703ee0914382843908b222642fa8e4b003e2454387842f1ca50af637c804b093e00444c9428d8022462432291d321d604d4131899305b9059e385870108b204b417582630925032e2cd80130bea1114729816702fe032c3f1825082cf168c0b0816704c6067e37c8705016d059e4148255249903361da870f08a500ae02a8e2f0056369c22781a31c8e3934725805100d617bc6138e4880ab004402a825b033d00ae015817f1caa1654122828d1ca6032c3b8879b0fc611841028167019a0a6c0478e4703760d1c1fd8e510db201cc09040cb9ca60914033804b03ee419c15e8e4710e6032c722860f0c0e1c2c380831904c604b215ec441068e393472592551c910a3612292911c8e495c38a8806841313bc72a817f0db208243518055080a2cb2129ce4d24a6094c729836f02fe1c541044253884e10d41294219884610cc2128da702b6392a0fac59d1caa168c0bf85a51c8e15cc2c7857103524744027835f00a2093412d8e491c5e) (ReplayFast.packedGroup 6 0x140c0b58469245a28b4a4385f51af204a4305828882d70fa417a816b0a42116210bc3330a050816141802f82ba00ba05bcd71044627ea017c019005e0ffc1028117005e0fd400880b704f248b40304205805e0fd400880b704f248b427e850107fe0fec239839b02b2054c00c8205042e29740308094842f085c24884c900c203aa10bc88711b6025445f83df04c22a941c28184840b01840bf40b7805e11cc137863f0c1a02da0c2d00704463de208bc117044623f20bfc01f0446087c71540b787fe004c265924d005900be0178645002608ec017863f08e60e6c00985030c12180c38084d2805f11cc05b814702b2054c008801920a600ba05bc46f0cf61aec249402f833a0e6c1b38279212231540bf8217005e236c035922d019218ac43f8d7904f602da017ca1901ae256c0178839030a3c3c1228599040a0de45018af10f4222fc6de87eb04a1085e13c84d5101221fc0a68a33012905fe007817f143206ce80a82231f0105fe46d800300d618ac1de400382fe000c14f808e830b09342348a331c163a0c787848f1fed00660ae8711003205e600887ba8033006430681788033004402586f90e0a11640df87110032168c0ae8473138a160c32c88d682f31c44008815d02f21eec31f843c82f30614388801902f21be438285a30f76180c0d984d30a050616388801902f20dd46b08011010200b20bcc71100321b2c36386b70476126203dc07b255206142fa860900f6107c37592a902f231520c2c9b50c12061410ac47304e905e60bc847101924cbc0c28344842303343b9420f8bb2286a046c20f024902260448a0f011a2802107c089011a280a105c25f047e1ba405b4209a8b602020fbd00d0446001a0fac9a910ad07c66b0828e83af02d40d8840702f506ee0d8888c835f09fc3ac8373013e149c093912b1016028c13541ab819a2662042c4ed0109066e3aa878b016d031e0098151118e41ac23584ed009a331c483865f21f900960638463004a0faa0c7c0cd054906162fa82290c21060e008894c82e302dc87f825d0dad05b64f9886c82c31ac485c921282b7408412182491b9d04e60a881b0817f11940c380f7125d01ae0088a32807b00f405f806b25d9040e23991fc817f00e4420925327f20fec1f8803d007204bc2d380190272040c1bc857708ce195c32c80be820700e492993f9007a0fec097813902662e1c081412f85aa04ba09cc60d20b5040e0d8818f002211d44598223030900f601e811527f20a0c02d811507e20fec929875b04ea18840818817093e1be412041038c42093c441403d820600f401c815105a6416c30680fd0079040e01e831127f20fec9298019020604e47624103807a4fe41889253003204e49fd93f907e200e4008803d0622016c08191a3110a056c91682b482b705c401e413980b6055c10a826109f603742084103803215a40818421004d00f60a893f9028a0fc41fd81390b4e1454688803d035e162201ec1390b4e4fe41f883fb028a145401c905b00220fbc7d6860d007a253209cd3f902a20fc41fd801124a600e409c895102b61694306906482b7056c11782ab108205b20adc0c103e226a4248413981ae08bc39d873f00e6030444281f1066e313423e8555217230cc21f82b682673ec41118f50825f20dc36c841a820b046c07b882481ff063c1568f18817704149eb40a1a00e40342688fea80c300440fb875904f2098c02580610c0e183c18c80a1015101860258279051a09841318759212a448c18a9173025e029c239871106e21c5438084930732059c176869700ca209c03091cd00c60cbc01b892300022c5c42b8ac70aa2382a030c04b03ee215c02f885b006201840a985410a66035c0668f7c80c3029c02a8061017620e2050c5bb0b7e0fe43ac81bf0dda15740cf857b09ca16dc2e0857d0422096c130826d212a04cc0cd905301fe028484881390376335a050c0a10f062022050c0d70526150410b91a50142110471c82468267414c07f894d2066054411740dd80b6017c31440a3881a45942758c5504be0cf403240898112022c0bd409b8e2a01ae239820e8087010c38a806b08e64b42035c0110e1e1c240ad806b0c0e1c5400c860f107e152c228844500861bfc2978473013613bc281824b09a6184c2b3843b1455026e00c883f000e1dd45df813309a612fc051919f0cc6082c04d846914661372035c04302b61c3c03586d901ba058400882b910d221dc51d8c21180e11fc6ee41618e1e056c03586d900861c5409b40dd8086037209bc01101b501ae021871500220a4a021c15b0e2a006437f80050c1a182411d8603083228bc03581370086001a09bc121034a022c4424043808645cc03586030c121c5400c86ff083228bc348863f0e1e056c11d860d000a1c2429784ef03ae24642ab838901160daa021c06b02c2180c304871500321bfc20c8a2f0d221c3c0ad823b0c1a1c24021813705aa0b3c9408a23256d04de31f8005026e001c48c89910a5a022c1d54137800a054c00f8807024a060c7ad8f53096a02ea092c0010a8e05ea021c1610c06182438a80190dfe106451786910c7e056c11d860d0e120e9402183af120a10042df802c80d7180c304871500321bfc20c8a2f0c7e1c3c00287090356049443481f5026e377c177806a826f0a6c6f3813705aa4a046ec41f5800a)))) (q (q (ReplayFast.packedGroup 6 0xac02880910d92011a028c0c3005616847e880170b3e014473f84c5066a402a028c0c30056005c1648046802f030c0158051002e011e0298006802f01cc00b80c3005604042d080110b8a01d49ff8085008e016c2f080c717fa301424a8a30810b01cc00a8001002e046c06181010022004c2e28085030e024c51e94451485024e0398013002e030c080811b010a061c2d093ff0b8a13c427b8093092a30d419f8c3a8127309419f8c2a80eb046c0098c31147e2ffc00e805b184602140c34073802e03f4008827f018600ac1c7801705aa0b441cd8399094a0a6416a836305a224ec1f385750439014607e80178186040400885c5002e01d4039922d04fa0e5c0a8873f173e286c5a7861700a101ce0a88b97005604042d08caf00e60e8c6114075802e030c01581010b4200442e2815100ea32bc03983a31862007451f4075973e007450d4051815e014200ec0b10c2a014200bc0c3005604042d080110b8a005c0318093003a031446d8b99009208946798001018213dc03a8054818b00541be409380c6004c1728001009206ac0fd88da80932e7c50d8b99288a47b45cb922d169d005e02d804b0092005c24685e102120a540d58b88805704042d0801107fe0bcc0ae815302b212342f0800f21220dec03188db00560cfc35d804b0b0a0cb40498b988187017c49f40538186014c10f81e31db1030e00880678d620fdc0fa40538186017c9298fd107ee004c0698d0d0b6e46248e98f0b009e0d54126922d064e43ec70387e30fda019c029824520c61e8c79d822d1f4e0bac2f284e51f59030e02580d2808300540204075802a01d2059c30d186502b62b985830bea15da041c011056a2212014c0ad0a02017c0e4801324a646242ea85d7136a02cc463854f04d626ac46a8115003a264c03680290c0e4aa438a808281671744009866b0c4a03b2056c5011326004c36d86d90fa61c4408a860325a10296071924c81070cbc22980a481030044041892704ce038400980b302f602045a38413144e17ec1a64081967a14fc0088083124e283423b847d01022d0c27881e702ca02b45a481c915fa04ac0db871b102a20b489c40ad82ca02045a184870a7e13c43ca8681036a1ef4418882d079620648648821245a1364288828715b606f43d780ac81670044041892704ce03840408b43167a13c450681e703d603448f3834f0a962d1c91680c9090e0f2c1e687bd202e14045a44083802209fc059817b06e602cc0bd80c51656152c08a8b49002a2cf40408b430186020c584816f036a2d1a062c0e9167902ce0088a0d03be2cf40408b430a7e13c42ad8831105e21743c680b303e6414c57890f11612071c1b3911923ba29e417c810f169102ce0408b4309e205f45898201018a0602040cb3d010205ec29f811901aa2c4c06782f901662d2427b810d0612455c57e8af126ba2c22059c1c909fe02cc57e82fb15e1035608c81f3023a2d2427f80d4823b414c578810b023214fc3ca84f70cd220c440984cf090a05dc58f41198a7e19fc34b868b15fa2d243ca84f7106221740868b1320a62bc417f810f8cd214ea086c303019d020659e80810a962cac14180e980222834829890d22e62bc45a482f9062a0cc41e74081869e07ac00a8011050645cc1b98759062a020404181af02d2413c3c891a3163d035619f813d06420992068c53123ce2d1a067c567019e2d0c2788b3c819f159c0678b4909ee2cf2067c68b163e0044820892710bd010e0218716818b2c4c0ce8af1108a2c7c062801301b90316988830115f90236092808d041d023e00c84008007000c04740b98846029c1974003855e000a04ec37908d20d3a049c09313c1020e00a8bb2810307bc0b780150359019600a80110362020c3eb4057841609aa00ac13f023204740f58057002a064c032818d03f1015e09f8119023a17dc0874015827e047c08c811d03d6004400980d5002a055404e8115062a053c1cf809f1b3a02041a7818d028203a40ca80d1024e1c5c206854f018a015c03080a90c1e051a040c0130c7e18343018609050a4bb42748081177e02e204ec09d002b035409f8119023a047c0f58011002604340e1940d08e6033c13a827f031a0edc0e28065032a0054101816f0e3e48b466b8b16821b04fc08c811d023e07ac0c8818d0429035608680d5038704fc009847304ea016c1db410d81aa046408e8011013a02040869281289a0b8411a85fb0c1a027c09380610a9e0d3a06ac1c304ea027408e940d027e047c08c81eb0022004c0c683b700ca06440ca801502de03542038203245a335c1a5409d8232047408f8011002609d413f8141038a02741098882838b18842a7419d86b20d5c0bd40798bee01e2075c01101d502de2c580b6825b0fc4096417f824e20aa0a3c1cd062504ce39882c681d707141e840e382620a9a05bc57507c100be071819c805b0ec41ed401982a6081400c802f005a191c31f827500260ffc1fd815d02b2051c02f805b09fa02dc10b809504c211c41bb80dd0176227c09940b7816e0e14130811702fe13240754217805a0fd4102802f04ea141c00891fd02d900b6017802d025300444df402d825200bc0ae8205000a47f4016416ba122003c01a91cb06f626242a74129840a0014017827504c211c431f815d0096191c00c829721224ab40ac800f042e) (ReplayFast.packedGroup 6 0x16940048ce90e1e1c4404f9451129a075c2fb81a7001900f600985a50c7e002467486030019007e024871100120b348e6801100264984204800b0b4a181c50c800d034e075a005c0090016000c00f871101fd002e14d8009007e002c37c8711013e048c23980f50686016401e400b8536002c9408047076a0024819818f00963584220801100360274292849103d225b2025c8d307e20a6c005804706f200240088013076a006c92986d9007e169405f88570c0e1b9c1d48082803f0aa4158801e808f1834a2d403983e64b42015c01100121eea013c0110012040a00dc039005600249298013007e02541a3804b0022054c0a5801500c62704027803d008e006c1618073205a098412d82c5091601bc276840700520484379401b8096018c00a814b027e054c00883df040e1b642a0810514fe009c27583a7080e2cdc0bd8a0f03be431c3bc90c923162b7413082c501ba006c54c404fa4a6025400a814b02a6014c0e6804f04c2111c2df8073232e0e1a029d253007e0254025801502960d1c00982c501ce05cc1be809502a6012c4e0814b05960afc36c8541079a07dc0d98185094e014c62884d11e65014e2538c5101e202841118f6a808f014c0054039808e00ac0049253012a015401c825b10822e1c38881d680ab00e492980950096018c1fd88db0db2150402a80d702ce0b52023c02b008e494c03486af012901a601c924d009601a40314047808e00aa039c0a50129011e0049253012a011c4e1827480d30fec14c8274808f00e4926804b00c600441fd829904f900ae03a804700563c1c00480110bee19142ce861101360764284827e805701a47cd807500e6058c0348f9b00ea19140398009044e004401593b880e716cc2d8849280d300247af806900123d7c322859d00ee01cc1a48079024e19141138115127a04d44d540798c8a00240a14077a26e087c7654075801201a47af407380123d7c023806984463f5202dc0c10075015e36c85410356035a00dc01b0a9d014e903849d059d011e023859f0e5a044c10d40478252011c8298068808f002417985d10bae1b0435a801104f200a412f8170805700a41a7402585ae044407c81a08047231c4c6819a803b005404c400d8156067a005c015046500260048079001a004413c827f062a28b40304009801a0044011827f072e002400e832101b500260068011004609e413f8397073a0064005800906360c840a880530e7e256c7d8824304923c3c705825f02d5008e2d1866700320034005800900220be413f82790df20e7c1cb8ee127f6008c18792b3046e12644db93f10e1e027c33f86b9039a02044bf84cd0a5614ca011c00d0df20044004827f0b460064009801d001e0c6c190831502a24dbc30382a1095e122200ec33b0896113c008800d001209fc1cb801300b6054454a80b502f6101c2fb842122ca315406e84fa801b0074306801102ba002c00480130fb6003418f83110c8e008c398814d0c0618245178ee10c6e01fc26b838c804718fc323831100220544007819f09260fe406f400d8056002413a87db0026003439886030c12011a006c63f0c8e055c0a281510146067c24983f90375002e322800d00160c5c008801309364e52006c00d0bc1002e2618097002219ec19d844b04fe0e5c093400980160024006c3fd06750026008800b0012007413c4009801608f400c80090676169430693e880130a0c005833b04de0de423480610022002c19d826f06f211a4248839710ae113c493844b001a00240ae87ab097212ec01e815b004604e423a402386ba06244a68861059209da006c33b04de0de4234885708960e5c1cf85a5002617dc03c825f0966057411e80ef02fe095437c831b09c5002e006860d001500360088a33234e004400584410045002e00886b10c8a0044358834b0c3e4ec400886b10696187c3ab86090c06004c005800d0dd609c4916802b04e9003600686b10696187ca3f8161129e51e405e802480470cec0098a3304f209fc23480c9245a18ac1cf8397088a17d420b860f00460b04293850900ad019e5ff805180a22fdc82987ff173101460288c33002228fc0f280b315ea1f743bf801900ce0e2c0088073034a506c13a40738412001a028c38b002201cc02890a70fba1dfc0088a3f03ca019a039c2f104fd019e51f8c2302da431a028c30103922f2a023c07711260c8a015c15100a20c8418a831b003a2b94033839703e6011c31b802b03a60524236402b864200740238637062a0c6c572806704de0e5c3af81f3005619742818588808f011c033c15d063600741cb832100a60146033801d072e0c6c18a832100220744848800f00a1019e00e860d0fb5014e57287750e7501460ae826f0ebe004c4dc80510c7e168c0cf8603145e1cd2028c63f114a0a2c1b0822f09c1012630691cc808f18fc18d832100260cac0dc402b847203cc0ff401d8c1a0e0200bc0170b42004449f833b1341005e00b85a1002224fc19d827f216a1e4c23940178022019c00b859f07e600ac0618101002217146188a3f003a308c91691d301b208348348bca8057005c2cf80c30056040400980470092317c31181a48093012433c80168093011c00b80c3020200442d085c501221b2419f82d90cea0004024810b00a2007c7af911d139d01461548711077240b2023c0170186)) (q (ReplayFast.packedGroup 5 0x45cc0008541003b076c01a813703fa0dc40134001808600045968087003900ae004832722e6006a014c0050055008e01b8b208027004c0114011802200a2021c011011100fe0088336807b004c0f6403b802609c201bc011020d00d6008826680670044862402780221e3a012c0130915008600882aa803f0044493401d8022291200dc011000a09fa00ac005069d002e00280110015003e0048ddd0c9a088c1468e0a801b0014004871102f1001600786450c1a00340f88645000a0034047400f8c8a001400685a5011d0016306800d0c7e003c1a5846b0036002400a8013000a07340109076800b003c1a5801b001a18fc235800502c20054004870f0a2e0ecc02e80eb039601141e440158c1a005200dc00d29010056007800d0696187c0028161078a00243ab807b001a48b400980ad0c3e1824375889901c9003e007864500121d5c37c863f087a24140df8094801f0064322800d0c1218349f4800f006a00143069235014e47fc00c800922e61e5c32286d90a8200542c88b20801f006432280090db215040068005003e10045908a3b0c1a301c0458ddd0446382a006c019001a1834013863f0036003c02683ed0b7a0fe4032400f803618fc007860d001a001400e945923ed006e007860d000a029c31f8027001a191400980090c121d5c11d826900360f6448280a90c920e940ee8043025a0b3c81980d7011a20dc43e879f242a00cc0ba86a71c31006e31f82690eae009c3068005009a04b41f6857d0b7a0fe40e780250035009e007801307ba18fc0dc401b8172019a007c01b000a003c650804d002618243ab860308b61bac14284be80370034004800505ce4b6c01b881d138632841a3864524da15f42de826907f2078401280bb025d005600980a701d604ea006c04d0eae1c0421587110e2a2414002860d28d207543018609002618fc160800d03720e9405b83ed02220b6c02881f90171003600981330925002e00586b106b611048d3400ba4a616940058cd51351002e005800d08960fec2488009004e0f7c388851305d212e408b400b8036003401383c1002a065c005837125a1006e1bc803f20d6124400d800d0c0e112c5c380130b4a00241f883fb01de00ec04f836900b500ee248801308ea07048ca937f075200ec041803c807f00241fd838e807b1c4403e400d90ae51a40d4400b801a16948b6803d0022002c306803e807b234c006c01100360124004800d05a2002c50c801e803700f40088009001a0b4400583b5013a253400d403f807e253201ec0110c1a3584a34864512f1007e1da801a801b003400f803d00e100fe1f889a8801b00f400880130016) (q (ReplayFast.packedGroup 4 0x7641a7922d058226d2003c0050139000e00180050839000e00180050306001400181fd003d000e0078003000a0184141400380060ffc00480948007003c001859d000a00241a78283000e04544658010800f001414180090e5d000e00a800f001a00240098005000e17dc8b280570016060c81980030e8e0b12005c00d000e00042348445221200142848282800f000400680090026001400583790802015c0268007010200cc0648417050600a41cc805f0049001e005800506f2003400981a3000e0334002800b06f2068c0008445000e0034009800900ae1b6406b8183002e506c06491c50c56092441b828307320e6c111803103160082003c00d0026002402b86d9000e251c065800911ee251c25e800504220b8c351803e8017000400680090026001402b84690016060c819800300da0662009c01300324dbc148800500120004141809b0a11006600780fb01ee0014004803902bd004e007801b00020014004813103e6057c02f80f7069e00b40c680610639003e00280290e16000400c80090e0200f4388801d00d6150404d8013005e0104011800e803b005401487010e160004303860f245a18ac026803a80030064000401790ee27b445140018056003400280090506005c36c8001003a003a000c00d0012001400b86d90506) (ReplayFast.packedGroup 0 0x5050600a40018711000e0004385860f0c0e002404d80050a12)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32653 : (runProg 6 (evenMask 217) (s32653,get4 s32653 0) p32653).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H4_R1_H1_R1_H4_R1.H4 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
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
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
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
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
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
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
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
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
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
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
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
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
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
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z923 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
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
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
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
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1261 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1307 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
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
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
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
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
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
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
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
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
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
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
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
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2087 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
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
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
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
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2366 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2471 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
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
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2550 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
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
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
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
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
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
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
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
  have Z2965 := (m.sepC 57 (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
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
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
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
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3138 := (m.upC 60 0 [62, 52, 44] (by decide))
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
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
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
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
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
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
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
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3911 := (m.poolC true [21] [16, 32] 1 0 (by decide))
  have Z3943 := (m.poolC true [38] [16, 32] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4279 := (m.poolC true [21, 37] [32] 0 0 (by decide))
  have Z4280 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4376 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4412 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4480 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5882 := (m.poolC false [9] [30, 46] 0 1 (by decide))
  have Z5902 := (m.poolC false [24] [30, 46] 0 1 (by decide))
  have Z5938 := (m.poolC false [45] [30, 46] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 39] [30] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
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
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6274 := (m.poolC false [18, 43] [30] 1 0 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6300 := (m.poolC false [20, 24] [46] 0 1 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [20, 36] [46] 0 1 (by decide))
  have Z6322 := (m.poolC false [20, 39] [30] 1 0 (by decide))
  have Z6324 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6424 := (m.poolC false [24, 39] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6468 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 43] [30] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 39] [30] 1 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6610 := (m.poolC false [36, 43] [30] 1 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6634 := (m.poolC false [39, 43] [30] 1 0 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6638 := (m.poolC false [39, 45] [30] 1 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [30] 1 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6678 := (m.poolC false [43, 51] [30] 1 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 24, 43] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 40, 43] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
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
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [18, 20, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [18, 20, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [18, 20, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [18, 29, 40] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [18, 43, 45] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [20, 24, 43] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [20, 40, 45] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [20, 43, 57] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [20, 45, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [24, 27, 45] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [24, 29, 40] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [24, 34, 39] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [24, 34, 45] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [24, 36, 43] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [24, 39, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [24, 40, 43] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [24, 40, 45] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [27, 40, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 36, 40] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 39, 40] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 40, 45] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 39, 40] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 40, 43] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [39, 40, 43] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [39, 40, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  intro h18 h20 h36 h48 h68 h76 h82 h84 h86 h88 h104 h106 h118 h126
  have u18 := posOk (f:=f) (i:=18) ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mpr h18)
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := Z1
  have u65 := Z2
  have u4 := (R u68 Z141 68)
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u24 := (R u88 Z1182 88)
  have u112 := (R u48 Z2454 48)
  have u49 := Z2507
  have u113 := Z2508
  have u54 := (R u118 Z2753 118)
  have u62 := (R u126 Z3177 126)
  have u63 := Z3230
  have u127 := Z3231
  have u17 := (R u49 (R u18 (R u1 Z821 1) 18) 49)
  have u47 := (R u63 (R u48 (R u15 Z2411 15) 48) 63)
  have good : Claims4 f s32653 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3675,Z7811,(R u1 Z3 1)⟩,⟨(R u18 Z881 18),Z4766,(R u18 Z881 18),(R u18 Z881 18)⟩,⟨(R Z1865 u104 104),(R Z5755 u36 36),(R Z1865 u104 104),(R Z1865 u104 104)⟩,⟨(R u113 Z2745 113),Z7011,(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨Z247,(R Z3988 u86 86),Z247,Z247⟩,⟨Z1235,Z5104,Z1235,Z1235⟩,⟨(R u48 Z2050 48),Z6084,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨(R u63 Z3024 63),(R Z7154 u104 104),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u65 Z450 65),(R Z4292 u86 86),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u20 Z1399 20),(R Z5352 u86 86),(R u20 Z1399 20),(R u20 Z1399 20)⟩,⟨(R u76 Z2288 76),Z6412,(R u76 Z2288 76),(R u76 Z2288 76)⟩,⟨(R u126 (R u118 Z3212 118) 126),Z7439,(R u126 (R u118 Z3212 118) 126),(R u126 (R u118 Z3212 118) 126)⟩⟩,⟨⟨Z685,Z4496,Z685,Z685⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5535 u106 106),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2533 113),(R Z6644 u104 104),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3399,(R Z7672 u104 104),Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3733,Z7843,(R u65 Z30 65)⟩,⟨(R u20 (R u18 Z974 18) 20),Z4820,(R u20 (R u18 Z974 18) 20),(R u20 (R u18 Z974 18) 20)⟩,⟨Z1923,(R Z5786 u36 36),Z1923,Z1923⟩,⟨(R u127 Z2841 127),Z7056,(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R Z294 u86 86),(R Z4024 u106 106),(R Z294 u86 86),(R Z294 u86 86)⟩,⟨(R u18 Z1293 18),Z5143,(R u18 Z1293 18),(R u18 Z1293 18)⟩,⟨Z2135,Z6150,Z2135,Z2135⟩,⟨Z3082,(R Z7300 u104 104),Z3082,Z3082⟩⟩,⟨⟨(R u76 Z499 76),Z4340,(R u76 Z499 76),(R u76 Z499 76)⟩,⟨(R u76 Z1439 76),(R (R Z5380 u36 36) u86 86),(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨Z2340,Z6472,Z2340,Z2340⟩,⟨(R u63 Z3238 63),Z7575,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨Z714,Z4544,Z714,Z714⟩,⟨Z1655,Z5557,Z1655,Z1655⟩,⟨(R u113 Z2570 113),Z6706,(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3495,Z7693,Z3495,Z3495⟩⟩⟩,⟨⟨⟨Z88,Z3794,Z88,Z88⟩,⟨Z1075,Z4870,Z1075,Z1075⟩,⟨(R u118 Z1956 118),(R Z5820 u106 106),(R u118 Z1956 118),(R u118 Z1956 118)⟩,⟨(R u88 Z2892 88),Z7104,(R u88 Z2892 88),(R u88 Z2892 88)⟩⟩,⟨⟨(R u79 Z340 79),Z4148,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1321,Z5166,Z1321,Z1321⟩,⟨Z2152,Z6258,Z2152,Z2152⟩,⟨Z3108,(R Z7346 u104 104),Z3108,Z3108⟩⟩,⟨⟨(R u76 Z594 76),Z4400,(R u76 Z594 76),(R u76 Z594 76)⟩,⟨Z1495,(R Z5403 u86 86),Z1495,Z1495⟩,⟨(R u48 Z2363 48),Z6524,(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨(R u127 Z3261 127),Z7618,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u79 Z742 79),Z4604,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1751,Z5606,Z1751,Z1751⟩,⟨(R u113 Z2636 113),Z6927,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3572,Z7727,Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u76 (R u68 Z185 68) 76),Z3862,(R u76 (R u68 Z185 68) 76),(R u76 (R u68 Z185 68) 76)⟩,⟨(R u88 Z1161 88),(R Z5074 u86 86),(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨(R Z2002 u47 47),Z6032,(R Z2002 u47 47),(R Z2002 u47 47)⟩,⟨(R u113 Z2956 113),Z7122,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u68 Z390 68),(R Z4260 u86 86),(R u68 Z390 68),(R u68 Z390 68)⟩,⟨Z1369,(R Z5328 u86 86),Z1369,Z1369⟩,⟨Z2219,Z6300,Z2219,Z2219⟩,⟨(R u63 Z3136 63),Z7388,(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩,⟨⟨Z618,Z4460,Z618,Z618⟩,⟨(R Z1525 u62 62),(R Z5481 u106 106),(R Z1525 u62 62),(R Z1525 u62 62)⟩,⟨(R u48 (R Z2479 u47 47) 48),Z6588,(R u48 (R Z2479 u47 47) 48),(R u48 (R Z2479 u47 47) 48)⟩,⟨Z3317,Z7646,Z3317,Z3317⟩⟩,⟨⟨(R u15 Z761 15),(R Z4668 u106 106),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z1809,(R (R Z5665 u36 36) u106 106),Z1809,Z1809⟩,⟨(R Z2698 u84 84),Z6977,(R Z2698 u84 84),(R Z2698 u84 84)⟩,⟨Z3620,Z7759,Z3620,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u17 17),Z3686,(R Z7822 u104 104),(R (R u1 Z18 1) u17 17)⟩,⟨(R u20 Z922 20),(R Z4791 u86 86),(R u20 Z922 20),(R u20 Z922 20)⟩,⟨Z1879,(R (R Z5761 u36 36) u106 106),Z1879,Z1879⟩,⟨(R u126 (R u118 Z2790 118) 126),(R Z7018 u104 104),(R u126 (R u118 Z2790 118) 126),(R u126 (R u118 Z2790 118) 126)⟩⟩,⟨⟨Z262,Z3996,Z262,Z262⟩,⟨(R Z1260 u17 17),Z5113,(R Z1260 u17 17),(R Z1260 u17 17)⟩,⟨Z2086,Z6100,Z2086,Z2086⟩,⟨(R u127 Z3049 127),Z7159,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨Z466,(R Z4304 u86 86),Z466,Z466⟩,⟨Z1407,(R Z5360 u86 86),Z1407,Z1407⟩,⟨Z2303,Z6428,Z2303,Z2303⟩,⟨(R u126 (R u118 Z3217 118) 126),Z7448,(R u126 (R u118 Z3217 118) 126),(R u126 (R u118 Z3217 118) 126)⟩⟩,⟨⟨Z691,Z4508,Z691,Z691⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z5542 u36 36),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2537 113),Z6660,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3420,Z7677,Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3745,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1025,(R Z4842 u106 106),Z1025,Z1025⟩,⟨Z1928,Z5793,Z1928,Z1928⟩,⟨(R u127 Z2850 127),Z7062,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R Z298 u86 86),Z4044,(R Z298 u86 86),(R Z298 u86 86)⟩,⟨(R u18 Z1299 18),(R Z5149 u36 36),(R u18 Z1299 18),(R u18 Z1299 18)⟩,⟨Z2140,Z6166,Z2140,Z2140⟩,⟨Z3088,Z7306,Z3088,Z3088⟩⟩,⟨⟨(R u15 Z530 15),Z4352,(R u15 Z530 15),(R u15 Z530 15)⟩,⟨Z1465,(R Z5385 u86 86),Z1465,Z1465⟩,⟨Z2344,Z6482,Z2344,Z2344⟩,⟨(R u127 Z3249 127),Z7583,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨Z718,(R Z4558 u36 36),Z718,Z718⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5563,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2594,Z6890,Z2594,Z2594⟩,⟨Z3517,Z7708,Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3830,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u18 Z1093 18),Z4877,(R u18 Z1093 18),(R u18 Z1093 18)⟩,⟨(R u118 Z1960 118),Z5826,(R u118 Z1960 118),(R u118 Z1960 118)⟩,⟨Z2912,Z7109,Z2912,Z2912⟩⟩,⟨⟨(R u79 Z346 79),Z4158,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1330,(R Z5173 u106 106),Z1330,Z1330⟩,⟨Z2156,(R Z6266 u104 104),Z2156,Z2156⟩,⟨Z3112,Z7350,Z3112,Z3112⟩⟩,⟨⟨(R u76 Z601 76),Z4414,(R u76 Z601 76),(R u76 Z601 76)⟩,⟨Z1500,(R Z5415 u86 86),Z1500,Z1500⟩,⟨(R u126 Z2384 126),(R Z6544 u104 104),(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨(R u63 Z3269 63),Z7626,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u79 Z746 79),(R Z4624 u106 106),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R Z1763 u106 106),(R Z5615 u36 36),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u20 Z2660 20),(R Z6939 u104 104),(R u20 Z2660 20),(R u20 Z2660 20)⟩,⟨Z3589,(R Z7741 u104 104),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),Z3868,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1171,(R (R Z5078 u36 36) u86 86),Z1171,Z1171⟩,⟨(R Z2027 u104 104),Z6044,(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨Z2981,Z7127,Z2981,Z2981⟩⟩,⟨⟨(R u1 Z414 1),(R Z4270 u86 86),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1376,(R Z5332 u86 86),Z1376,Z1376⟩,⟨Z2238,Z6316,Z2238,Z2238⟩,⟨(R u127 (R u126 Z3152 126) 127),Z7396,(R u127 (R u126 Z3152 126) 127),(R u127 (R u126 Z3152 126) 127)⟩⟩,⟨⟨(R u79 Z645 79),Z4472,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1532,Z5509,Z1532,Z1532⟩,⟨(R u49 Z2515 49),(R Z6604 u104 104),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3324,Z7651,Z3324,Z3324⟩⟩,⟨⟨(R u48 (R u15 Z768 15) 48),Z4698,(R u48 (R u15 Z768 15) 48),(R u48 (R u15 Z768 15) 48)⟩,⟨Z1814,(R Z5708 u36 36),Z1814,Z1814⟩,⟨(R u49 Z2713 49),(R Z6985 u104 104),(R u49 Z2713 49),(R u49 Z2713 49)⟩,⟨Z3637,Z7767,Z3637,Z3637⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3703,(R Z7827 u104 104),(R u65 Z22 65)⟩,⟨Z961,(R Z4806 u106 106),Z961,Z961⟩,⟨Z1896,(R Z5766 u36 36),Z1896,Z1896⟩,⟨(R u118 (R Z2802 u86 86) 118),Z7023,(R u118 (R Z2802 u86 86) 118),(R u118 (R Z2802 u86 86) 118)⟩⟩,⟨⟨Z269,Z4006,Z269,Z269⟩,⟨Z1282,(R Z5128 u36 36),Z1282,Z1282⟩,⟨Z2096,Z6120,Z2096,Z2096⟩,⟨(R u127 Z3057 127),Z7164,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R Z482 u12 12),Z4320,(R Z482 u12 12),(R Z482 u12 12)⟩,⟨(R u76 Z1423 76),(R Z5368 u86 86),(R u76 Z1423 76),(R u76 Z1423 76)⟩,⟨(R Z2317 u47 47),Z6440,(R Z2317 u47 47),(R Z2317 u47 47)⟩,⟨(R u126 (R u118 Z3221 118) 126),Z7475,(R u126 (R u118 Z3221 118) 126),(R u126 (R u118 Z3221 118) 126)⟩⟩,⟨⟨Z702,Z4520,Z702,Z702⟩,⟨Z1629,(R Z5546 u36 36),Z1629,Z1629⟩,⟨(R u49 Z2543 49),Z6674,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3456,Z7682,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3760,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1063,(R Z4859 u36 36),Z1063,Z1063⟩,⟨Z1935,(R Z5799 u106 106),Z1935,Z1935⟩,⟨(R Z2880 u54 54),Z7071,(R Z2880 u54 54),(R Z2880 u54 54)⟩⟩,⟨⟨(R u15 Z309 15),Z4132,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R u18 Z1305 18),(R Z5155 u36 36),(R u18 Z1305 18),(R u18 Z1305 18)⟩,⟨Z2144,Z6242,Z2144,Z2144⟩,⟨Z3094,Z7332,Z3094,Z3094⟩⟩,⟨⟨(R u79 (R u76 Z544 76) 79),Z4374,(R u79 (R u76 Z544 76) 79),(R u79 (R u76 Z544 76) 79)⟩,⟨Z1479,(R Z5391 u86 86),Z1479,Z1479⟩,⟨(R u48 Z2349 48),Z6496,(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨(R u127 Z3253 127),Z7596,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨Z722,(R Z4568 u36 36),Z722,Z722⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5569 u106 106),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2621 113),Z6900,(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3528,(R Z7715 u104 104),Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3843,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1142,(R Z4883 u106 106),Z1142,Z1142⟩,⟨(R u118 Z1970 118),(R Z5841 u106 106),(R u118 Z1970 118),(R u118 Z1970 118)⟩,⟨(R u49 Z2932 49),Z7113,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨Z368,Z4168,Z368,Z368⟩,⟨(R Z1338 u82 82),Z5185,(R Z1338 u82 82),(R Z1338 u82 82)⟩,⟨Z2191,Z6274,Z2191,Z2191⟩,⟨Z3116,Z7359,Z3116,Z3116⟩⟩,⟨⟨(R u76 (R u68 Z605 68) 76),Z4428,(R u76 (R u68 Z605 68) 76),(R u76 (R u68 Z605 68) 76)⟩,⟨Z1505,Z5423,Z1505,Z1505⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6558,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u63 Z3273 63),(R Z7636 u104 104),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u79 Z750 79),Z4640,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R Z1786 u36 36),Z5640,(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨Z2681,Z6959,Z2681,Z2681⟩,⟨Z3602,(R Z7749 u104 104),Z3602,Z3602⟩⟩⟩,⟨⟨⟨(R u65 Z226 65),Z3882,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u88 Z1218 88),(R Z5082 u86 86),(R u88 Z1218 88),(R u88 Z1218 88)⟩,⟨Z2033,Z6060,Z2033,Z2033⟩,⟨(R Z2990 u62 62),Z7134,(R Z2990 u62 62),(R Z2990 u62 62)⟩⟩,⟨⟨(R u1 Z426 1),(R Z4278 u86 86),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1389,(R Z5337 u86 86),Z1389,Z1389⟩,⟨(R u48 Z2243 48),Z6328,(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨(R u127 Z3163 127),Z7422,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u79 Z656 79),Z4480,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u126 Z1539 126),Z5515,(R u126 Z1539 126),(R u126 Z1539 126)⟩,⟨(R u113 Z2525 113),Z6616,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3372,Z7657,Z3372,Z3372⟩⟩,⟨⟨(R u79 (R u76 Z789 76) 79),(R Z4752 u86 86),(R u79 (R u76 Z789 76) 79),(R u79 (R u76 Z789 76) 79)⟩,⟨(R u68 Z1848 68),(R Z5714 u36 36),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u118 (R u113 Z2727 113) 118),Z6993,(R u118 (R u113 Z2727 113) 118),(R u118 (R u113 Z2727 113) 118)⟩,⟨Z3644,(R Z7797 u104 104),Z3644,Z3644⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3719,Z7836,(R u65 Z26 65)⟩,⟨(R Z966 u84 84),(R Z4816 u36 36),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1918,(R (R Z5772 u36 36) u106 106),Z1918,Z1918⟩,⟨(R u63 Z2826 63),Z7030,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨Z282,Z4016,Z282,Z282⟩,⟨Z1287,Z5136,Z1287,Z1287⟩,⟨(R Z2130 u106 106),Z6136,(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨Z3068,Z7171,Z3068,Z3068⟩⟩,⟨⟨(R u76 Z486 76),(R Z4332 u36 36),(R u76 Z486 76),(R u76 Z486 76)⟩,⟨(R u76 Z1430 76),(R (R Z5374 u36 36) u86 86),(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨Z2327,Z6456,Z2327,Z2327⟩,⟨(R u63 Z3232 63),Z7567,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨Z708,Z4532,Z708,Z708⟩,⟨(R u88 Z1646 88),(R Z5552 u106 106),(R u88 Z1646 88),(R u88 Z1646 88)⟩,⟨(R u49 (R u18 Z2550 18) 49),Z6686,(R u49 (R u18 Z2550 18) 49),(R u49 (R u18 Z2550 18) 49)⟩,⟨Z3467,Z7689,Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3764,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R Z1070 u86 86),(R Z4865 u36 36),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z1946,Z5809,Z1946,Z1946⟩,⟨(R Z2884 u24 24),Z7096,(R Z2884 u24 24),(R Z2884 u24 24)⟩⟩,⟨⟨(R u79 Z328 79),Z4140,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1315,Z5160,Z1315,Z1315⟩,⟨Z2148,Z6250,Z2148,Z2148⟩,⟨Z3101,Z7339,Z3101,Z3101⟩⟩,⟨⟨(R u79 Z555 79),Z4388,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1490,(R (R Z5397 u86 86) u106 106),Z1490,Z1490⟩,⟨Z2355,Z6514,Z2355,Z2355⟩,⟨(R u127 Z3257 127),Z7607,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u15 Z731 15),Z4590,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R Z1734 u36 36),Z5579,(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨(R u113 Z2632 113),Z6921,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3553,Z7722,Z3553,Z3553⟩⟩⟩,⟨⟨⟨(R u76 (R u68 Z172 68) 76),Z3854,(R u76 (R u68 Z172 68) 76),(R u76 (R u68 Z172 68) 76)⟩,⟨(R Z1154 u24 24),Z4891,(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z1983,Z5860,Z1983,Z1983⟩,⟨(R u113 Z2947 113),Z7118,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R (R Z378 u4 4) u24 24),Z4180,(R (R Z378 u4 4) u24 24),(R (R Z378 u4 4) u24 24)⟩,⟨Z1355,(R (R Z5320 u86 86) u106 106),Z1355,Z1355⟩,⟨(R Z2212 u47 47),Z6282,(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨Z3121,(R Z7378 u104 104),Z3121,Z3121⟩⟩,⟨⟨(R u76 (R u68 Z609 68) 76),Z4440,(R u76 (R u68 Z609 68) 76),(R u76 (R u68 Z609 68) 76)⟩,⟨Z1512,(R Z5457 u106 106),Z1512,Z1512⟩,⟨(R u48 (R Z2475 u47 47) 48),(R Z6576 u104 104),(R u48 (R Z2475 u47 47) 48),(R u48 (R Z2475 u47 47) 48)⟩,⟨(R u127 (R u126 Z3294 126) 127),Z7640,(R u127 (R u126 Z3294 126) 127),(R u127 (R u126 Z3294 126) 127)⟩⟩,⟨⟨(R u79 Z754 79),(R Z4654 u106 106),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1797,Z5660,Z1797,Z1797⟩,⟨Z2694,Z6972,Z2694,Z2694⟩,⟨Z3616,Z7754,Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u65 Z237 65),Z3943,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u88 (R (R Z1231 u84 84) u86 86) 88),Z5088,(R u88 (R (R Z1231 u84 84) u86 86) 88),(R u88 (R (R Z1231 u84 84) u86 86) 88)⟩,⟨Z2040,(R Z6074 u104 104),Z2040,Z2040⟩,⟨(R u126 Z3004 126),Z7147,(R u126 Z3004 126),(R u126 Z3004 126)⟩⟩,⟨⟨(R u65 Z441 65),(R Z4284 u86 86),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1394,(R (R Z5342 u36 36) u86 86),Z1394,Z1394⟩,⟨(R (R Z2266 u12 12) u36 36),Z6402,(R (R Z2266 u12 12) u36 36),(R (R Z2266 u12 12) u36 36)⟩,⟨(R u126 (R u118 Z3208 118) 126),Z7431,(R u126 (R u118 Z3208 118) 126),(R u126 (R u118 Z3208 118) 126)⟩⟩,⟨⟨(R u79 Z660 79),(R Z4488 u106 106),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1553,(R Z5525 u106 106),Z1553,Z1553⟩,⟨(R u113 Z2529 113),(R Z6634 u104 104),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3392,(R Z7667 u104 104),Z3392,Z3392⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),Z4760,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1858,Z5723,Z1858,Z1858⟩,⟨(R u113 Z2738 113),Z6997,(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3668,(R Z7802 u104 104),Z3668,Z3668⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3680,(R Z7818 u104 104),(R u1 Z5 1)⟩,⟨(R u18 Z882 18),(R Z4785 u86 86),(R u18 Z882 18),(R u18 Z882 18)⟩,⟨Z1871,(R Z5756 u36 36),Z1871,Z1871⟩,⟨(R u126 (R u118 Z2781 118) 126),Z7012,(R u126 (R u118 Z2781 118) 126),(R u126 (R u118 Z2781 118) 126)⟩⟩,⟨⟨Z249,Z3990,Z249,Z249⟩,⟨Z1236,(R Z5105 u36 36),Z1236,Z1236⟩,⟨(R Z2053 u36 36),Z6088,(R Z2053 u36 36),(R Z2053 u36 36)⟩,⟨(R u63 Z3025 63),(R Z7155 u104 104),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u65 Z452 65),(R Z4294 u86 86),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1401,(R (R Z5353 u36 36) u86 86),Z1401,Z1401⟩,⟨(R (R Z2289 u106 106) u112 112),Z6416,(R (R Z2289 u106 106) u112 112),(R (R Z2289 u106 106) u112 112)⟩,⟨(R u126 Z3213 126),Z7440,(R u126 Z3213 126),(R u126 Z3213 126)⟩⟩,⟨⟨Z688,Z4502,Z688,Z688⟩,⟨(R u127 (R u79 Z1589 79) 127),Z5536,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u113 Z2534 113),(R Z6652 u104 104),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3412,Z7673,Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3735,Z7845,(R u65 Z31 65)⟩,⟨(R u20 (R u18 Z985 18) 20),Z4821,(R u20 (R u18 Z985 18) 20),(R u20 (R u18 Z985 18) 20)⟩,⟨Z1924,(R Z5789 u106 106),Z1924,Z1924⟩,⟨(R u127 Z2846 127),Z7057,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨Z295,Z4028,Z295,Z295⟩,⟨(R u18 Z1296 18),Z5145,(R u18 Z1296 18),(R u18 Z1296 18)⟩,⟨Z2137,Z6152,Z2137,Z2137⟩,⟨Z3085,Z7302,Z3085,Z3085⟩⟩,⟨⟨(R Z510 u106 106),(R Z4342 u106 106),(R Z510 u106 106),(R Z510 u106 106)⟩,⟨(R Z1442 u84 84),(R Z5382 u86 86),(R Z1442 u84 84),(R Z1442 u84 84)⟩,⟨Z2341,Z6474,Z2341,Z2341⟩,⟨(R u63 Z3241 63),Z7577,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨Z715,Z4548,Z715,Z715⟩,⟨Z1659,(R Z5559 u106 106),Z1659,Z1659⟩,⟨(R u118 (R u113 Z2572 113) 118),Z6708,(R u118 (R u113 Z2572 113) 118),(R u118 (R u113 Z2572 113) 118)⟩,⟨Z3496,Z7696,Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3823,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u18 Z1081 18),Z4873,(R u18 Z1081 18),(R u18 Z1081 18)⟩,⟨Z1957,(R Z5821 u106 106),Z1957,Z1957⟩,⟨(R u118 Z2896 118),Z7106,(R u118 Z2896 118),(R u118 Z2896 118)⟩⟩,⟨⟨(R u79 Z341 79),(R Z4152 u36 36),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1324,Z5167,Z1324,Z1324⟩,⟨Z2153,Z6260,Z2153,Z2153⟩,⟨Z3109,Z7347,Z3109,Z3109⟩⟩,⟨⟨(R u76 Z595 76),Z4404,(R u76 Z595 76),(R u76 Z595 76)⟩,⟨Z1496,(R Z5405 u86 86),Z1496,Z1496⟩,⟨Z2366,Z6532,Z2366,Z2366⟩,⟨(R u127 Z3262 127),Z7619,(R u127 Z3262 127),(R u127 Z3262 127)⟩⟩,⟨⟨(R u79 Z743 79),Z4612,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R Z1759 u106 106),(R Z5608 u36 36),(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨Z2645,Z6929,Z2645,Z2645⟩,⟨Z3575,Z7729,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R (R u68 Z190 68) u84 84),Z3863,(R (R u68 Z190 68) u84 84),(R (R u68 Z190 68) u84 84)⟩,⟨(R u88 Z1162 88),(R Z5075 u86 86),(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨Z2016,Z6038,Z2016,Z2016⟩,⟨(R u113 Z2958 113),Z7123,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u88 (R u68 Z391 68) 88),(R Z4262 u86 86),(R u88 (R u68 Z391 68) 88),(R u88 (R u68 Z391 68) 88)⟩,⟨Z1370,(R Z5329 u86 86),Z1370,Z1370⟩,⟨Z2229,Z6304,Z2229,Z2229⟩,⟨(R u63 Z3138 63),Z7389,(R u63 Z3138 63),(R u63 Z3138 63)⟩⟩,⟨⟨(R u15 Z621 15),Z4462,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1527,(R Z5488 u106 106),Z1527,Z1527⟩,⟨(R u49 Z2509 49),Z6592,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3318,Z7647,Z3318,Z3318⟩⟩,⟨⟨(R u48 (R u15 Z762 15) 48),Z4676,(R u48 (R u15 Z762 15) 48),(R u48 (R u15 Z762 15) 48)⟩,⟨Z1810,(R Z5670 u36 36),Z1810,Z1810⟩,⟨(R Z2699 u84 84),Z6978,(R Z2699 u84 84),(R Z2699 u84 84)⟩,⟨Z3632,Z7762,Z3632,Z3632⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3690,(R Z7823 u104 104),(R u65 Z19 65)⟩,⟨(R u20 Z923 20),(R (R Z4792 u86 86) u106 106),(R u20 Z923 20),(R u20 Z923 20)⟩,⟨Z1885,(R Z5762 u36 36),Z1885,Z1885⟩,⟨(R u118 Z2791 118),(R Z7019 u104 104),(R u118 Z2791 118),(R u118 Z2791 118)⟩⟩,⟨⟨Z263,Z4000,Z263,Z263⟩,⟨(R Z1261 u17 17),Z5118,(R Z1261 u17 17),(R Z1261 u17 17)⟩,⟨Z2087,Z6106,Z2087,Z2087⟩,⟨(R u127 Z3050 127),Z7160,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨Z478,(R Z4306 u86 86),Z478,Z478⟩,⟨(R u20 Z1409 20),(R Z5361 u86 86),(R u20 Z1409 20),(R u20 Z1409 20)⟩,⟨Z2304,Z6430,Z2304,Z2304⟩,⟨(R u126 (R u118 Z3218 118) 126),(R Z7469 u104 104),(R u126 (R u118 Z3218 118) 126),(R u126 (R u118 Z3218 118) 126)⟩⟩,⟨⟨Z693,(R Z4514 u36 36),Z693,Z693⟩,⟨Z1606,(R Z5543 u36 36),Z1606,Z1606⟩,⟨(R u113 Z2538 113),Z6664,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3451,Z7678,Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z41 1) 18),Z3756,(R u18 (R u1 Z41 1) 18),(R u18 (R u1 Z41 1) 18)⟩,⟨(R Z1044 u17 17),(R Z4849 u36 36),(R Z1044 u17 17),(R Z1044 u17 17)⟩,⟨Z1929,Z5794,Z1929,Z1929⟩,⟨(R u127 Z2852 127),Z7065,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R Z299 u86 86),(R Z4126 u86 86),(R Z299 u86 86),(R Z299 u86 86)⟩,⟨Z1300,(R (R Z5150 u36 36) u106 106),Z1300,Z1300⟩,⟨Z2141,Z6168,Z2141,Z2141⟩,⟨Z3091,Z7320,Z3091,Z3091⟩⟩,⟨⟨(R u15 Z531 15),Z4360,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1470,(R Z5387 u86 86),Z1470,Z1470⟩,⟨Z2345,Z6484,Z2345,Z2345⟩,⟨(R u127 Z3250 127),Z7585,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨Z719,(R Z4560 u36 36),Z719,Z719⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5564,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2597 49),(R Z6894 u104 104),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3521,(R Z7712 u104 104),Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3831,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R (R Z1100 u24 24) u54 54),Z4878,(R (R Z1100 u24 24) u54 54),(R (R Z1100 u24 24) u54 54)⟩,⟨(R u118 Z1967 118),Z5829,(R u118 Z1967 118),(R u118 Z1967 118)⟩,⟨(R u49 Z2920 49),Z7110,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨Z349,Z4160,Z349,Z349⟩,⟨Z1333,(R Z5175 u106 106),Z1333,Z1333⟩,⟨Z2157,(R Z6268 u104 104),Z2157,Z2157⟩,⟨Z3113,(R Z7355 u104 104),Z3113,Z3113⟩⟩,⟨⟨(R u76 (R u68 Z602 68) 76),Z4416,(R u76 (R u68 Z602 68) 76),(R u76 (R u68 Z602 68) 76)⟩,⟨Z1501,Z5418,Z1501,Z1501⟩,⟨(R u126 Z2394 126),Z6548,(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨(R u63 (R u48 Z3270 48) 63),Z7631,(R u63 (R u48 Z3270 48) 63),(R u63 (R u48 Z3270 48) 63)⟩⟩,⟨⟨(R u79 Z747 79),Z4628,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1765,(R Z5618 u106 106),Z1765,Z1765⟩,⟨(R u20 Z2665 20),Z6941,(R u20 Z2665 20),(R u20 Z2665 20)⟩,⟨Z3591,Z7743,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u1 Z213 1),Z3875,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1181,(R Z5079 u86 86),Z1181,Z1181⟩,⟨(R Z2028 u104 104),Z6052,(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R Z2986 u62 62),Z7131,(R Z2986 u62 62),(R Z2986 u62 62)⟩⟩,⟨⟨(R u1 Z415 1),(R Z4272 u86 86),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1382,(R (R Z5333 u86 86) u106 106),Z1382,Z1382⟩,⟨Z2240,Z6320,Z2240,Z2240⟩,⟨(R u127 (R u126 Z3153 126) 127),Z7411,(R u127 (R u126 Z3153 126) 127),(R u127 (R u126 Z3153 126) 127)⟩⟩,⟨⟨(R u79 Z646 79),(R Z4474 u36 36),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R u126 Z1533 126),Z5510,(R u126 Z1533 126),(R u126 Z1533 126)⟩,⟨(R u49 Z2518 49),Z6608,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3326,(R Z7653 u104 104),Z3326,Z3326⟩⟩,⟨⟨(R u79 (R u76 Z785 76) 79),Z4700,(R u79 (R u76 Z785 76) 79),(R u79 (R u76 Z785 76) 79)⟩,⟨Z1815,(R Z5709 u36 36),Z1815,Z1815⟩,⟨(R u49 Z2717 49),Z6987,(R u49 Z2717 49),(R u49 Z2717 49)⟩,⟨Z3639,(R Z7779 u104 104),Z3639,Z3639⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3710,(R Z7829 u104 104),(R u65 Z23 65)⟩,⟨Z962,Z4813,Z962,Z962⟩,⟨Z1899,(R (R Z5768 u36 36) u106 106),Z1899,Z1899⟩,⟨Z2806,Z7026,Z2806,Z2806⟩⟩,⟨⟨Z270,Z4008,Z270,Z270⟩,⟨Z1283,(R Z5131 u106 106),Z1283,Z1283⟩,⟨Z2107,Z6124,Z2107,Z2107⟩,⟨(R u127 Z3061 127),Z7166,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R Z483 u12 12),Z4322,(R Z483 u12 12),(R Z483 u12 12)⟩,⟨Z1424,(R Z5370 u86 86),Z1424,Z1424⟩,⟨(R Z2318 u47 47),Z6446,(R Z2318 u47 47),(R Z2318 u47 47)⟩,⟨(R u126 Z3222 126),Z7479,(R u126 Z3222 126),(R u126 Z3222 126)⟩⟩,⟨⟨Z703,Z4522,Z703,Z703⟩,⟨(R Z1630 u24 24),(R Z5548 u36 36),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u49 Z2544 49),Z6676,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3458,Z7684,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z45 1) 18),Z3761,(R u18 (R u1 Z45 1) 18),(R u18 (R u1 Z45 1) 18)⟩,⟨Z1064,(R Z4860 u36 36),Z1064,Z1064⟩,⟨Z1937,(R Z5800 u106 106),Z1937,Z1937⟩,⟨(R (R Z2881 u24 24) u54 54),Z7079,(R (R Z2881 u24 24) u54 54),(R (R Z2881 u24 24) u54 54)⟩⟩,⟨⟨(R u15 Z315 15),Z4134,(R u15 Z315 15),(R u15 Z315 15)⟩,⟨(R u18 Z1306 18),Z5157,(R u18 Z1306 18),(R u18 Z1306 18)⟩,⟨Z2145,Z6244,Z2145,Z2145⟩,⟨Z3096,Z7333,Z3096,Z3096⟩⟩,⟨⟨(R u79 (R u76 Z545 76) 79),Z4376,(R u79 (R u76 Z545 76) 79),(R u79 (R u76 Z545 76) 79)⟩,⟨Z1480,(R Z5392 u86 86),Z1480,Z1480⟩,⟨(R u48 Z2350 48),Z6500,(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨(R u127 Z3254 127),(R Z7598 u104 104),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z723,(R Z4572 u36 36),Z723,Z723⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5570 u106 106),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2622 113),Z6917,(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3536,(R Z7717 u104 104),Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3847,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R Z1150 u24 24),(R Z4884 u106 106),(R Z1150 u24 24),(R Z1150 u24 24)⟩,⟨(R Z1972 u104 104),(R Z5844 u106 106),(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R u113 Z2940 113),Z7114,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R (R Z374 u4 4) u24 24),Z4170,(R (R Z374 u4 4) u24 24),(R (R Z374 u4 4) u24 24)⟩,⟨(R Z1339 u82 82),(R Z5313 u86 86),(R Z1339 u82 82),(R Z1339 u82 82)⟩,⟨Z2197,Z6276,Z2197,Z2197⟩,⟨Z3118,Z7361,Z3118,Z3118⟩⟩,⟨⟨(R u76 (R u68 Z606 68) 76),(R Z4430 u36 36),(R u76 (R u68 Z606 68) 76),(R u76 (R u68 Z606 68) 76)⟩,⟨Z1506,(R Z5424 u106 106),Z1506,Z1506⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6560,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u63 (R u48 Z3274 48) 63),Z7637,(R u63 (R u48 Z3274 48) 63),(R u63 (R u48 Z3274 48) 63)⟩⟩,⟨⟨(R u79 Z751 79),Z4642,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R Z1788 u36 36),Z5650,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z2684,Z6966,Z2684,Z2684⟩,⟨Z3613,(R Z7750 u104 104),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3885,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u88 Z1228 88),(R Z5083 u86 86),(R u88 Z1228 88),(R u88 Z1228 88)⟩,⟨Z2034,Z6064,Z2034,Z2034⟩,⟨(R Z2991 u62 62),Z7136,(R Z2991 u62 62),(R Z2991 u62 62)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4279 u86 86),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1390,(R Z5338 u86 86),Z1390,Z1390⟩,⟨Z2245,Z6330,Z2245,Z2245⟩,⟨(R u127 Z3164 127),Z7423,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u79 Z657 79),Z4482,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u126 Z1542 126),Z5519,(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R u113 Z2526 113),Z6620,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3375,(R Z7660 u104 104),Z3375,Z3375⟩⟩,⟨⟨(R u79 (R u76 Z790 76) 79),Z4754,(R u79 (R u76 Z790 76) 79),(R u79 (R u76 Z790 76) 79)⟩,⟨Z1852,(R Z5715 u36 36),Z1852,Z1852⟩,⟨(R u118 (R u113 Z2731 113) 118),(R Z6994 u104 104),(R u118 (R u113 Z2731 113) 118),(R u118 (R u113 Z2731 113) 118)⟩,⟨Z3645,(R Z7798 u104 104),Z3645,Z3645⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3722,Z7837,(R u65 Z27 65)⟩,⟨(R Z967 u84 84),Z4817,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1919,(R Z5774 u36 36),Z1919,Z1919⟩,⟨(R u127 Z2834 127),Z7031,(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨Z284,Z4018,Z284,Z284⟩,⟨Z1288,(R Z5138 u36 36),Z1288,Z1288⟩,⟨(R Z2131 u106 106),Z6140,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨Z3071,Z7294,Z3071,Z3071⟩⟩,⟨⟨(R u76 Z488 76),Z4334,(R u76 Z488 76),(R u76 Z488 76)⟩,⟨(R u76 Z1432 76),(R (R (R Z5375 u36 36) u86 86) u106 106),(R u76 Z1432 76),(R u76 Z1432 76)⟩,⟨Z2328,Z6460,Z2328,Z2328⟩,⟨(R u63 Z3233 63),(R Z7571 u104 104),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨Z710,Z4534,Z710,Z710⟩,⟨(R u88 Z1647 88),Z5553,(R u88 Z1647 88),(R u88 Z1647 88)⟩,⟨(R u49 (R u18 Z2551 18) 49),Z6688,(R u49 (R u18 Z2551 18) 49),(R u49 (R u18 Z2551 18) 49)⟩,⟨Z3488,(R Z7690 u104 104),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3765,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z1071 u86 86),(R Z4866 u36 36),(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨(R Z1948 u54 54),Z5814,(R Z1948 u54 54),(R Z1948 u54 54)⟩,⟨(R (R Z2885 u24 24) u54 54),Z7097,(R (R Z2885 u24 24) u54 54),(R (R Z2885 u24 24) u54 54)⟩⟩,⟨⟨(R u79 Z331 79),Z4142,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1317,Z5162,Z1317,Z1317⟩,⟨Z2149,Z6252,Z2149,Z2149⟩,⟨Z3105,Z7340,Z3105,Z3105⟩⟩,⟨⟨(R u79 Z556 79),Z4390,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1492,(R (R Z5398 u86 86) u106 106),Z1492,Z1492⟩,⟨Z2357,Z6516,Z2357,Z2357⟩,⟨(R u127 Z3258 127),(R Z7613 u104 104),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u15 Z732 15),Z4592,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R Z1735 u36 36),Z5584,(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R u113 Z2633 113),Z6922,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3557,Z7723,Z3557,Z3557⟩⟩⟩,⟨⟨⟨(R u76 (R u68 Z176 68) 76),Z3858,(R u76 (R u68 Z176 68) 76),(R u76 (R u68 Z176 68) 76)⟩,⟨(R u88 Z1156 88),Z4892,(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨Z1990,Z5882,Z1990,Z1990⟩,⟨(R u113 Z2952 113),Z7119,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R (R Z379 u4 4) u24 24),Z4184,(R (R Z379 u4 4) u24 24),(R (R Z379 u4 4) u24 24)⟩,⟨Z1356,(R Z5324 u86 86),Z1356,Z1356⟩,⟨(R Z2214 u47 47),Z6284,(R Z2214 u47 47),(R Z2214 u47 47)⟩,⟨Z3122,(R Z7379 u104 104),Z3122,Z3122⟩⟩,⟨⟨(R u76 Z610 76),(R Z4444 u106 106),(R u76 Z610 76),(R u76 Z610 76)⟩,⟨Z1514,(R Z5464 u36 36),Z1514,Z1514⟩,⟨(R u48 (R Z2476 u47 47) 48),Z6580,(R u48 (R Z2476 u47 47) 48),(R u48 (R Z2476 u47 47) 48)⟩,⟨(R u127 Z3295 127),Z7642,(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨(R u79 Z755 79),(R Z4656 u106 106),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z1798,Z5661,Z1798,Z1798⟩,⟨(R Z2695 u84 84),Z6974,(R Z2695 u84 84),(R Z2695 u84 84)⟩,⟨Z3617,Z7755,Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u65 Z238 65),Z3978,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R u88 (R Z1232 u86 86) 88),Z5093,(R u88 (R Z1232 u86 86) 88),(R u88 (R Z1232 u86 86) 88)⟩,⟨(R u48 Z2044 48),(R Z6076 u104 104),(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨(R u126 Z3009 126),Z7151,(R u126 Z3009 126),(R u126 Z3009 126)⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z4286 u86 86) u106 106),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1395,(R (R Z5345 u86 86) u106 106),Z1395,Z1395⟩,⟨Z2276,Z6404,Z2276,Z2276⟩,⟨(R u126 Z3209 126),Z7433,(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨Z669,Z4490,Z669,Z669⟩,⟨(R u63 (R u15 Z1563 15) 63),Z5530,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2530 113),(R Z6636 u104 104),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3393,(R Z7668 u104 104),Z3393,Z3393⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R Z4761 u106 106),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u68 Z1859 68),(R Z5733 u106 106),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u113 Z2739 113),Z6998,(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3670,Z7803,Z3670,Z3670⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3682,(R Z7819 u104 104),(R u1 Z8 1)⟩,⟨(R u18 (R Z889 u17 17) 18),(R (R Z4789 u36 36) u86 86),(R u18 (R Z889 u17 17) 18),(R u18 (R Z889 u17 17) 18)⟩,⟨Z1873,(R Z5758 u36 36),Z1873,Z1873⟩,⟨(R u118 Z2782 118),Z7013,(R u118 Z2782 118),(R u118 Z2782 118)⟩⟩,⟨⟨Z258,Z3992,Z258,Z258⟩,⟨(R Z1257 u17 17),Z5106,(R Z1257 u17 17),(R Z1257 u17 17)⟩,⟨Z2083,Z6090,Z2083,Z2083⟩,⟨(R u63 Z3037 63),(R Z7157 u104 104),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨Z455,(R Z4296 u86 86),Z455,Z455⟩,⟨(R u20 Z1403 20),(R Z5354 u86 86),(R u20 Z1403 20),(R u20 Z1403 20)⟩,⟨Z2295,Z6420,Z2295,Z2295⟩,⟨(R u126 (R u118 Z3214 118) 126),Z7441,(R u126 (R u118 Z3214 118) 126),(R u126 (R u118 Z3214 118) 126)⟩⟩,⟨⟨Z689,Z4504,Z689,Z689⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5537,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2535 113),Z6654,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3417,Z7674,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3738,Z7850,(R u65 Z32 65)⟩,⟨(R (R u20 (R Z995 u4 4) 20) u24 24),Z4823,(R (R u20 (R Z995 u4 4) 20) u24 24),(R (R u20 (R Z995 u4 4) 20) u24 24)⟩,⟨Z1925,Z5790,Z1925,Z1925⟩,⟨(R u127 Z2847 127),Z7058,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R Z296 u86 86),Z4032,(R Z296 u86 86),(R Z296 u86 86)⟩,⟨(R u18 Z1297 18),Z5146,(R u18 Z1297 18),(R u18 Z1297 18)⟩,⟨Z2138,Z6156,Z2138,Z2138⟩,⟨Z3086,Z7303,Z3086,Z3086⟩⟩,⟨⟨Z512,(R Z4344 u106 106),Z512,Z512⟩,⟨Z1447,(R (R Z5383 u86 86) u106 106),Z1447,Z1447⟩,⟨Z2342,Z6476,Z2342,Z2342⟩,⟨(R u63 (R Z3247 u47 47) 63),(R Z7581 u104 104),(R u63 (R Z3247 u47 47) 63),(R u63 (R Z3247 u47 47) 63)⟩⟩,⟨⟨Z716,(R Z4554 u36 36),Z716,Z716⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5560,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u118 (R u113 Z2573 113) 118),Z6885,(R u118 (R u113 Z2573 113) 118),(R u118 (R u113 Z2573 113) 118)⟩,⟨Z3508,Z7706,Z3508,Z3508⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3826,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u18 Z1082 18),Z4874,(R u18 Z1082 18),(R u18 Z1082 18)⟩,⟨(R u118 Z1958 118),Z5823,(R u118 Z1958 118),(R u118 Z1958 118)⟩,⟨(R u118 (R u88 Z2898 88) 118),Z7107,(R u118 (R u88 Z2898 88) 118),(R u118 (R u88 Z2898 88) 118)⟩⟩,⟨⟨(R u79 Z343 79),Z4154,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1326,Z5169,Z1326,Z1326⟩,⟨Z2154,Z6262,Z2154,Z2154⟩,⟨Z3110,Z7348,Z3110,Z3110⟩⟩,⟨⟨(R u76 (R u68 Z599 68) 76),Z4410,(R u76 (R u68 Z599 68) 76),(R u76 (R u68 Z599 68) 76)⟩,⟨Z1497,(R Z5406 u86 86),Z1497,Z1497⟩,⟨(R Z2373 u62 62),Z6536,(R Z2373 u62 62),(R Z2373 u62 62)⟩,⟨(R u127 Z3263 127),Z7623,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u79 Z744 79),Z4616,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1761,(R Z5609 u36 36),Z1761,Z1761⟩,⟨Z2647,Z6931,Z2647,Z2647⟩,⟨Z3577,Z7731,Z3577,Z3577⟩⟩⟩,⟨⟨⟨Z194,Z3864,Z194,Z194⟩,⟨(R u88 Z1165 88),(R Z5076 u86 86),(R u88 Z1165 88),(R u88 Z1165 88)⟩,⟨(R Z2024 u104 104),Z6040,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨Z2961,Z7124,Z2961,Z2961⟩⟩,⟨⟨(R u88 (R u68 Z396 68) 88),(R Z4266 u86 86),(R u88 (R u68 Z396 68) 88),(R u88 (R u68 Z396 68) 88)⟩,⟨Z1371,(R (R Z5330 u36 36) u86 86),Z1371,Z1371⟩,⟨Z2236,Z6306,Z2236,Z2236⟩,⟨(R u63 Z3140 63),Z7391,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u15 Z622 15),Z4464,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1529,(R Z5489 u106 106),Z1529,Z1529⟩,⟨(R u49 Z2511 49),Z6600,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3320,Z7648,Z3320,Z3320⟩⟩,⟨⟨(R u15 Z766 15),Z4684,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z1812,(R Z5680 u106 106),Z1812,Z1812⟩,⟨Z2700,Z6979,Z2700,Z2700⟩,⟨Z3633,Z7763,Z3633,Z3633⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3691,(R Z7824 u104 104),(R u65 Z20 65)⟩,⟨Z937,(R Z4796 u86 86),Z937,Z937⟩,⟨Z1893,(R Z5763 u36 36),Z1893,Z1893⟩,⟨(R u126 (R u118 Z2793 118) 126),(R Z7021 u104 104),(R u126 (R u118 Z2793 118) 126),(R u126 (R u118 Z2793 118) 126)⟩⟩,⟨⟨Z267,Z4002,Z267,Z267⟩,⟨Z1262,(R Z5120 u106 106),Z1262,Z1262⟩,⟨Z2089,Z6108,Z2089,Z2089⟩,⟨(R u127 Z3051 127),Z7162,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R Z480 u12 12),(R Z4308 u86 86),(R Z480 u12 12),(R Z480 u12 12)⟩,⟨(R u20 Z1412 20),(R (R Z5363 u36 36) u86 86),(R u20 Z1412 20),(R u20 Z1412 20)⟩,⟨Z2305,Z6432,Z2305,Z2305⟩,⟨(R u126 Z3219 126),(R Z7470 u104 104),(R u126 Z3219 126),(R u126 Z3219 126)⟩⟩,⟨⟨Z694,(R Z4516 u36 36),Z694,Z694⟩,⟨(R Z1627 u24 24),(R (R Z5544 u36 36) u106 106),(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u113 Z2540 113),Z6670,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3452,Z7679,Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3758,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z1046 u17 17),Z4850,(R Z1046 u17 17),(R Z1046 u17 17)⟩,⟨Z1931,(R Z5796 u106 106),Z1931,Z1931⟩,⟨Z2855,Z7067,Z2855,Z2855⟩⟩,⟨⟨Z300,(R Z4128 u86 86),Z300,Z300⟩,⟨(R u18 Z1302 18),(R Z5152 u36 36),(R u18 Z1302 18),(R u18 Z1302 18)⟩,⟨Z2142,Z6234,Z2142,Z2142⟩,⟨Z3092,Z7321,Z3092,Z3092⟩⟩,⟨⟨(R u79 (R u76 Z539 76) 79),Z4364,(R u79 (R u76 Z539 76) 79),(R u79 (R u76 Z539 76) 79)⟩,⟨Z1471,(R Z5388 u86 86),Z1471,Z1471⟩,⟨Z2347,Z6490,Z2347,Z2347⟩,⟨(R u127 Z3251 127),Z7587,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨Z720,(R (R Z4562 u36 36) u106 106),Z720,Z720⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5566 u106 106),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2598 49),Z6896,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3522,(R Z7713 u104 104),Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3832,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1129,Z4880,Z1129,Z1129⟩,⟨Z1968,Z5835,Z1968,Z1968⟩,⟨(R u49 Z2921 49),(R Z7111 u104 104),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨Z353,(R Z4162 u106 106),Z353,Z353⟩,⟨(R Z1335 u82 82),(R Z5176 u106 106),(R Z1335 u82 82),(R Z1335 u82 82)⟩,⟨Z2158,Z6270,Z2158,Z2158⟩,⟨Z3114,Z7356,Z3114,Z3114⟩⟩,⟨⟨(R u76 Z603 76),Z4422,(R u76 Z603 76),(R u76 Z603 76)⟩,⟨Z1502,(R Z5421 u36 36),Z1502,Z1502⟩,⟨(R (R Z2396 u106 106) u112 112),Z6552,(R (R Z2396 u106 106) u112 112),(R (R Z2396 u106 106) u112 112)⟩,⟨(R u63 Z3271 63),Z7633,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u79 Z748 79),Z4630,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1782,Z5623,Z1782,Z1782⟩,⟨(R Z2668 u36 36),Z6942,(R Z2668 u36 36),(R Z2668 u36 36)⟩,⟨Z3593,Z7744,Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3880,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u88 Z1216 88),(R Z5080 u86 86),(R u88 Z1216 88),(R u88 Z1216 88)⟩,⟨Z2029,Z6056,Z2029,Z2029⟩,⟨(R Z2987 u62 62),Z7132,(R Z2987 u62 62),(R Z2987 u62 62)⟩⟩,⟨⟨(R u1 Z420 1),(R (R Z4274 u36 36) u86 86),(R u1 Z420 1),(R u1 Z420 1)⟩,⟨Z1387,(R Z5334 u86 86),Z1387,Z1387⟩,⟨Z2241,(R Z6322 u104 104),Z2241,Z2241⟩,⟨(R u127 (R u126 Z3154 126) 127),Z7412,(R u127 (R u126 Z3154 126) 127),(R u127 (R u126 Z3154 126) 127)⟩⟩,⟨⟨(R u79 Z647 79),(R Z4476 u36 36),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R u126 Z1536 126),(R Z5511 u36 36),(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨(R u49 Z2521 49),Z6610,(R u49 Z2521 49),(R u49 Z2521 49)⟩,⟨Z3327,Z7655,Z3327,Z3327⟩⟩,⟨⟨(R u79 Z786 79),Z4704,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z1817,(R (R Z5710 u36 36) u106 106),Z1817,Z1817⟩,⟨(R u49 Z2718 49),Z6988,(R u49 Z2718 49),(R u49 Z2718 49)⟩,⟨Z3641,Z7783,Z3641,Z3641⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3716,(R Z7831 u104 104),(R u65 Z24 65)⟩,⟨(R Z964 u84 84),Z4814,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1900,(R (R Z5769 u36 36) u106 106),Z1900,Z1900⟩,⟨(R u63 Z2814 63),Z7027,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨Z272,(R Z4012 u36 36),Z272,Z272⟩,⟨Z1285,Z5133,Z1285,Z1285⟩,⟨Z2108,Z6128,Z2108,Z2108⟩,⟨(R u127 Z3062 127),Z7167,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨Z484,Z4326,Z484,Z484⟩,⟨(R u76 Z1426 76),(R Z5371 u86 86),(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨(R Z2319 u47 47),Z6448,(R Z2319 u47 47),(R Z2319 u47 47)⟩,⟨(R u126 (R u118 Z3223 118) 126),Z7482,(R u126 (R u118 Z3223 118) 126),(R u126 (R u118 Z3223 118) 126)⟩⟩,⟨⟨Z704,Z4524,Z704,Z704⟩,⟨(R Z1631 u24 24),(R Z5549 u36 36),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u49 (R u18 Z2545 18) 49),Z6678,(R u49 (R u18 Z2545 18) 49),(R u49 (R u18 Z2545 18) 49)⟩,⟨Z3460,Z7686,Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3762,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨Z1065,(R (R Z4861 u36 36) u106 106),Z1065,Z1065⟩,⟨Z1939,Z5804,Z1939,Z1939⟩,⟨(R (R Z2882 u24 24) u54 54),Z7081,(R (R Z2882 u24 24) u54 54),(R (R Z2882 u24 24) u54 54)⟩⟩,⟨⟨(R u15 Z318 15),Z4136,(R u15 Z318 15),(R u15 Z318 15)⟩,⟨Z1307,(R Z5158 u106 106),Z1307,Z1307⟩,⟨Z2146,Z6246,Z2146,Z2146⟩,⟨Z3099,(R Z7336 u104 104),Z3099,Z3099⟩⟩,⟨⟨(R u79 Z550 79),Z4378,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1481,(R Z5394 u86 86),Z1481,Z1481⟩,⟨(R u48 Z2352 48),Z6504,(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨(R u127 Z3255 127),Z7599,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u15 Z727 15),(R Z4578 u36 36),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1712,Z5574,Z1712,Z1712⟩,⟨(R u113 Z2623 113),Z6919,(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3540,Z7718,Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3848,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R Z1151 u24 24),(R Z4886 u106 106),(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨Z1977,(R Z5845 u106 106),Z1977,Z1977⟩,⟨(R u113 Z2943 113),Z7115,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R Z375 u4 4),Z4172,(R Z375 u4 4),(R Z375 u4 4)⟩,⟨(R Z1340 u82 82),(R Z5315 u86 86),(R Z1340 u82 82),(R Z1340 u82 82)⟩,⟨Z2198,Z6278,Z2198,Z2198⟩,⟨Z3119,Z7365,Z3119,Z3119⟩⟩,⟨⟨(R u76 Z607 76),(R Z4432 u36 36),(R u76 Z607 76),(R u76 Z607 76)⟩,⟨Z1508,Z5426,Z1508,Z1508⟩,⟨(R u48 Z2465 48),Z6568,(R u48 Z2465 48),(R u48 Z2465 48)⟩,⟨(R u127 (R u126 Z3291 126) 127),Z7638,(R u127 (R u126 Z3291 126) 127),(R u127 (R u126 Z3291 126) 127)⟩⟩,⟨⟨(R u79 Z752 79),Z4644,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R Z1789 u36 36),(R Z5653 u36 36),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨Z2687,Z6970,Z2687,Z2687⟩,⟨Z3614,(R Z7751 u104 104),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u65 Z232 65),Z3886,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u88 (R (R Z1229 u84 84) u86 86) 88),(R Z5085 u86 86),(R u88 (R (R Z1229 u84 84) u86 86) 88),(R u88 (R (R Z1229 u84 84) u86 86) 88)⟩,⟨(R u48 Z2038 48),Z6068,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨(R u126 Z2992 126),Z7141,(R u126 Z2992 126),(R u126 Z2992 126)⟩⟩,⟨⟨(R u65 Z437 65),(R Z4280 u86 86),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1392,(R Z5340 u86 86),Z1392,Z1392⟩,⟨(R u48 Z2248 48),Z6332,(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨(R u127 Z3165 127),Z7424,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u79 Z658 79),Z4484,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R u126 Z1545 126),Z5521,(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨(R u113 Z2527 113),Z6628,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3378,Z7662,Z3378,Z3378⟩⟩,⟨⟨(R u79 Z792 79),(R Z4758 u36 36),(R u79 Z792 79),(R u79 Z792 79)⟩,⟨(R u68 Z1853 68),Z5717,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u118 (R u113 Z2732 113) 118),Z6995,(R u118 (R u113 Z2732 113) 118),(R u118 (R u113 Z2732 113) 118)⟩,⟨Z3661,(R Z7799 u104 104),Z3661,Z3661⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3725,Z7839,(R u65 Z28 65)⟩,⟨Z969,Z4818,Z969,Z969⟩,⟨Z1920,(R Z5776 u36 36),Z1920,Z1920⟩,⟨(R u127 Z2837 127),Z7035,(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨Z288,Z4020,Z288,Z288⟩,⟨(R u18 Z1290 18),Z5139,(R u18 Z1290 18),(R u18 Z1290 18)⟩,⟨(R Z2133 u106 106),(R Z6144 u104 104),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨Z3073,Z7295,Z3073,Z3073⟩⟩,⟨⟨(R u76 Z496 76),Z4336,(R u76 Z496 76),(R u76 Z496 76)⟩,⟨Z1433,(R (R Z5376 u36 36) u86 86),Z1433,Z1433⟩,⟨Z2330,Z6464,Z2330,Z2330⟩,⟨(R u63 Z3234 63),Z7573,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨Z711,Z4536,Z711,Z711⟩,⟨(R u88 Z1649 88),Z5554,(R u88 Z1649 88),(R u88 Z1649 88)⟩,⟨(R u118 (R u113 Z2568 113) 118),Z6692,(R u118 (R u113 Z2568 113) 118),(R u118 (R u113 Z2568 113) 118)⟩,⟨Z3491,Z7691,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3771,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z1072 u86 86),Z4868,(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨(R Z1950 u54 54),(R Z5817 u106 106),(R Z1950 u54 54),(R Z1950 u54 54)⟩,⟨(R u118 Z2886 118),(R Z7100 u104 104),(R u118 Z2886 118),(R u118 Z2886 118)⟩⟩,⟨⟨(R u79 Z334 79),Z4144,(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1318,Z5163,Z1318,Z1318⟩,⟨Z2150,Z6254,Z2150,Z2150⟩,⟨Z3106,Z7342,Z3106,Z3106⟩⟩,⟨⟨(R u79 Z557 79),Z4392,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1493,(R (R Z5400 u86 86) u106 106),Z1493,Z1493⟩,⟨(R u48 Z2359 48),Z6520,(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨(R u127 Z3259 127),(R Z7615 u104 104),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u15 Z735 15),(R Z4596 u106 106),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R Z1736 u36 36),(R Z5598 u36 36),(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R u113 Z2634 113),Z6924,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3559,Z7724,Z3559,Z3559⟩⟩⟩,⟨⟨⟨(R u76 (R u68 Z178 68) 76),Z3860,(R u76 (R u68 Z178 68) 76),(R u76 (R u68 Z178 68) 76)⟩,⟨(R u88 Z1158 88),Z4901,(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨(R Z1998 u47 47),Z5902,(R Z1998 u47 47),(R Z1998 u47 47)⟩,⟨(R u113 Z2953 113),Z7120,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u68 Z380 68),(R Z4254 u86 86),(R u68 Z380 68),(R u68 Z380 68)⟩,⟨Z1364,(R Z5325 u86 86),Z1364,Z1364⟩,⟨Z2217,Z6290,Z2217,Z2217⟩,⟨Z3123,(R Z7380 u104 104),Z3123,Z3123⟩⟩,⟨⟨(R u76 (R u68 Z611 68) 76),Z4448,(R u76 (R u68 Z611 68) 76),(R u76 (R u68 Z611 68) 76)⟩,⟨Z1517,(R (R Z5466 u36 36) u106 106),Z1517,Z1517⟩,⟨(R u48 (R Z2477 u47 47) 48),Z6582,(R u48 (R Z2477 u47 47) 48),(R u48 (R Z2477 u47 47) 48)⟩,⟨(R u127 Z3297 127),Z7644,(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨(R u79 Z757 79),(R Z4662 u106 106),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1799,(R Z5663 u36 36),Z1799,Z1799⟩,⟨(R Z2696 u84 84),(R Z6975 u104 104),(R Z2696 u84 84),(R Z2696 u84 84)⟩,⟨Z3618,Z7756,Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u65 Z239 65),Z3980,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u88 (R Z1233 u84 84) 88),Z5102,(R u88 (R Z1233 u84 84) 88),(R u88 (R Z1233 u84 84) 88)⟩,⟨(R u48 Z2045 48),Z6080,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨(R Z3015 u106 106),(R Z7152 u104 104),(R Z3015 u106 106),(R Z3015 u106 106)⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z4288 u86 86) u106 106),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u20 Z1396 20),(R Z5349 u86 86),(R u20 Z1396 20),(R u20 Z1396 20)⟩,⟨(R u76 Z2277 76),Z6406,(R u76 Z2277 76),(R u76 Z2277 76)⟩,⟨(R u126 Z3210 126),Z7434,(R u126 Z3210 126),(R u126 Z3210 126)⟩⟩,⟨⟨Z671,Z4492,Z671,Z671⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5532 u36 36),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2531 113),(R Z6638 u104 104),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3395,(R Z7669 u104 104),Z3395,Z3395⟩⟩,⟨⟨(R u20 (R u18 Z875 18) 20),Z4763,(R u20 (R u18 Z875 18) 20),(R u20 (R u18 Z875 18) 20)⟩,⟨(R u68 Z1860 68),(R Z5753 u36 36),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u113 Z2743 113),Z7000,(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3671,Z7804,Z3671,Z3671⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3684,(R Z7820 u104 104),(R u1 Z9 1)⟩,⟨Z917,(R Z4790 u86 86),Z917,Z917⟩,⟨Z1874,(R Z5759 u36 36),Z1874,Z1874⟩,⟨(R u126 (R u118 Z2787 118) 126),(R Z7017 u104 104),(R u126 (R u118 Z2787 118) 126),(R u126 (R u118 Z2787 118) 126)⟩⟩,⟨⟨Z261,Z3994,Z261,Z261⟩,⟨(R Z1259 u17 17),(R Z5108 u106 106),(R Z1259 u17 17),(R Z1259 u17 17)⟩,⟨Z2084,Z6092,Z2084,Z2084⟩,⟨(R u127 Z3045 127),Z7158,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨Z459,(R Z4302 u86 86),Z459,Z459⟩,⟨(R u20 Z1405 20),(R (R Z5356 u86 86) u106 106),(R u20 Z1405 20),(R u20 Z1405 20)⟩,⟨Z2300,(R Z6424 u104 104),Z2300,Z2300⟩,⟨(R u126 Z3215 126),(R Z7446 u104 104),(R u126 Z3215 126),(R u126 Z3215 126)⟩⟩,⟨⟨Z690,Z4506,Z690,Z690⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5540,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2536 113),Z6656,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3418,Z7675,Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3739,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1023,Z4824,Z1023,Z1023⟩,⟨Z1926,Z5791,Z1926,Z1926⟩,⟨(R u127 Z2849 127),(R Z7061 u104 104),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R Z297 u86 86),Z4040,(R Z297 u86 86),(R Z297 u86 86)⟩,⟨Z1298,(R Z5148 u36 36),Z1298,Z1298⟩,⟨Z2139,Z6160,Z2139,Z2139⟩,⟨Z3087,Z7304,Z3087,Z3087⟩⟩,⟨⟨(R u15 Z525 15),Z4348,(R u15 Z525 15),(R u15 Z525 15)⟩,⟨Z1452,(R Z5384 u86 86),Z1452,Z1452⟩,⟨Z2343,Z6480,Z2343,Z2343⟩,⟨(R u127 Z3248 127),Z7582,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨Z717,(R Z4556 u36 36),Z717,Z717⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5561,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2575 113),Z6889,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3512,Z7707,Z3512,Z3512⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3829,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1084,(R Z4876 u106 106),Z1084,Z1084⟩,⟨Z1959,Z5825,Z1959,Z1959⟩,⟨(R u118 (R u88 Z2900 88) 118),Z7108,(R u118 (R u88 Z2900 88) 118),(R u118 (R u88 Z2900 88) 118)⟩⟩,⟨⟨(R u79 Z344 79),Z4156,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1327,(R Z5172 u106 106),Z1327,Z1327⟩,⟨Z2155,Z6264,Z2155,Z2155⟩,⟨Z3111,Z7349,Z3111,Z3111⟩⟩,⟨⟨(R u76 (R u68 Z600 68) 76),Z4412,(R u76 (R u68 Z600 68) 76),(R u76 (R u68 Z600 68) 76)⟩,⟨Z1499,(R Z5409 u86 86),Z1499,Z1499⟩,⟨(R u126 Z2382 126),Z6540,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3264,Z7624,Z3264,Z3264⟩⟩,⟨⟨(R u79 Z745 79),(R Z4622 u106 106),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R Z1762 u106 106),(R (R Z5610 u36 36) u106 106),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u20 Z2654 20),Z6935,(R u20 Z2654 20),(R u20 Z2654 20)⟩,⟨Z3578,Z7736,Z3578,Z3578⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),Z3866,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1167,(R Z5077 u86 86),Z1167,Z1167⟩,⟨(R Z2025 u104 104),Z6042,(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨Z2965,Z7125,Z2965,Z2965⟩⟩,⟨⟨Z406,(R Z4268 u86 86),Z406,Z406⟩,⟨Z1375,(R Z5331 u86 86),Z1375,Z1375⟩,⟨Z2237,Z6312,Z2237,Z2237⟩,⟨(R u127 (R u126 Z3151 126) 127),Z7392,(R u127 (R u126 Z3151 126) 127),(R u127 (R u126 Z3151 126) 127)⟩⟩,⟨⟨(R u15 Z634 15),Z4470,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u126 Z1530 126),(R Z5492 u106 106),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨(R u49 Z2514 49),(R Z6602 u104 104),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3321,Z7649,Z3321,Z3321⟩⟩,⟨⟨(R u48 (R u15 Z767 15) 48),Z4688,(R u48 (R u15 Z767 15) 48),(R u48 (R u15 Z767 15) 48)⟩,⟨Z1813,(R Z5688 u106 106),Z1813,Z1813⟩,⟨(R u49 Z2712 49),Z6981,(R u49 Z2712 49),(R u49 Z2712 49)⟩,⟨Z3635,Z7765,Z3635,Z3635⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3697,(R Z7826 u104 104),(R u65 Z21 65)⟩,⟨Z960,(R Z4797 u86 86),Z960,Z960⟩,⟨Z1894,(R Z5765 u36 36),Z1894,Z1894⟩,⟨(R u126 (R u118 Z2796 118) 126),Z7022,(R u126 (R u118 Z2796 118) 126),(R u126 (R u118 Z2796 118) 126)⟩⟩,⟨⟨Z268,Z4004,Z268,Z268⟩,⟨Z1265,Z5127,Z1265,Z1265⟩,⟨Z2095,Z6112,Z2095,Z2095⟩,⟨(R u127 Z3056 127),Z7163,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R Z481 u12 12),Z4314,(R Z481 u12 12),(R Z481 u12 12)⟩,⟨Z1421,(R (R Z5366 u86 86) u106 106),Z1421,Z1421⟩,⟨(R Z2316 u47 47),Z6436,(R Z2316 u47 47),(R Z2316 u47 47)⟩,⟨(R u126 (R u118 Z3220 118) 126),(R Z7471 u104 104),(R u126 (R u118 Z3220 118) 126),(R u126 (R u118 Z3220 118) 126)⟩⟩,⟨⟨Z695,Z4518,Z695,Z695⟩,⟨(R Z1628 u24 24),(R Z5545 u36 36),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨Z2541,Z6672,Z2541,Z2541⟩,⟨Z3455,Z7681,Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z43 1) 18),Z3759,(R u18 (R u1 Z43 1) 18),(R u18 (R u1 Z43 1) 18)⟩,⟨(R Z1048 u17 17),Z4851,(R Z1048 u17 17),(R Z1048 u17 17)⟩,⟨Z1933,(R Z5797 u106 106),Z1933,Z1933⟩,⟨Z2859,Z7070,Z2859,Z2859⟩⟩,⟨⟨(R u15 Z308 15),Z4130,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R u18 Z1303 18),(R Z5154 u36 36),(R u18 Z1303 18),(R u18 Z1303 18)⟩,⟨Z2143,Z6236,Z2143,Z2143⟩,⟨Z3093,Z7331,Z3093,Z3093⟩⟩,⟨⟨(R u79 (R u76 Z543 76) 79),Z4370,(R u79 (R u76 Z543 76) 79),(R u79 (R u76 Z543 76) 79)⟩,⟨Z1478,(R (R Z5390 u86 86) u106 106),Z1478,Z1478⟩,⟨Z2348,Z6492,Z2348,Z2348⟩,⟨(R u127 Z3252 127),Z7592,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨Z721,(R (R Z4564 u36 36) u106 106),Z721,Z721⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5567 u106 106),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2610 49),Z6898,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3524,(R Z7714 u104 104),Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3842,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1141,Z4881,Z1141,Z1141⟩,⟨(R u118 Z1969 118),(R Z5838 u106 106),(R u118 Z1969 118),(R u118 Z1969 118)⟩,⟨(R u49 Z2927 49),Z7112,(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨Z357,(R Z4164 u106 106),Z357,Z357⟩,⟨(R Z1336 u82 82),Z5184,(R Z1336 u82 82),(R Z1336 u82 82)⟩,⟨Z2159,Z6272,Z2159,Z2159⟩,⟨Z3115,Z7357,Z3115,Z3115⟩⟩,⟨⟨(R u76 Z604 76),Z4426,(R u76 Z604 76),(R u76 Z604 76)⟩,⟨Z1503,Z5422,Z1503,Z1503⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6556,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u63 (R u48 Z3272 48) 63),Z7635,(R u63 (R u48 Z3272 48) 63),(R u63 (R u48 Z3272 48) 63)⟩⟩,⟨⟨(R u79 Z749 79),Z4632,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1783,(R Z5636 u106 106),Z1783,Z1783⟩,⟨Z2678,Z6943,Z2678,Z2678⟩,⟨Z3595,(R Z7748 u104 104),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3881,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u88 Z1217 88),(R (R Z5081 u86 86) u106 106),(R u88 Z1217 88),(R u88 Z1217 88)⟩,⟨(R u48 Z2032 48),Z6058,(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨Z2989,Z7133,Z2989,Z2989⟩⟩,⟨⟨(R u1 Z423 1),(R (R Z4276 u36 36) u86 86),(R u1 Z423 1),(R u1 Z423 1)⟩,⟨Z1388,(R Z5335 u86 86),Z1388,Z1388⟩,⟨Z2242,(R Z6324 u104 104),Z2242,Z2242⟩,⟨(R u127 Z3162 127),Z7418,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u79 Z648 79),Z4478,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1538,(R Z5514 u106 106),Z1538,Z1538⟩,⟨(R u49 (R Z2524 u17 17) 49),Z6612,(R u49 (R Z2524 u17 17) 49),(R u49 (R Z2524 u17 17) 49)⟩,⟨Z3335,Z7656,Z3335,Z3335⟩⟩,⟨⟨(R u79 Z787 79),Z4724,(R u79 Z787 79),(R u79 Z787 79)⟩,⟨Z1846,(R Z5711 u36 36),Z1846,Z1846⟩,⟨(R u49 Z2719 49),Z6989,(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3642,Z7790,Z3642,Z3642⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3718,Z7833,(R u65 Z25 65)⟩,⟨(R Z965 u84 84),Z4815,(R Z965 u84 84),(R Z965 u84 84)⟩,⟨Z1901,(R (R Z5771 u36 36) u106 106),Z1901,Z1901⟩,⟨(R u63 Z2815 63),Z7028,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨Z275,Z4014,Z275,Z275⟩,⟨Z1286,Z5135,Z1286,Z1286⟩,⟨Z2122,Z6132,Z2122,Z2122⟩,⟨(R u127 Z3063 127),Z7169,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R Z485 u12 12),Z4328,(R Z485 u12 12),(R Z485 u12 12)⟩,⟨Z1427,(R (R Z5373 u36 36) u86 86),Z1427,Z1427⟩,⟨Z2326,Z6452,Z2326,Z2326⟩,⟨(R u126 Z3226 126),Z7483,(R u126 Z3226 126),(R u126 Z3226 126)⟩⟩,⟨⟨Z705,(R Z4528 u106 106),Z705,Z705⟩,⟨(R u88 Z1643 88),Z5551,(R u88 Z1643 88),(R u88 Z1643 88)⟩,⟨(R u49 Z2549 49),Z6680,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3465,Z7688,Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3763,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨Z1069,(R Z4862 u36 36),Z1069,Z1069⟩,⟨Z1942,Z5805,Z1942,Z1942⟩,⟨(R (R Z2883 u24 24) u54 54),Z7095,(R (R Z2883 u24 24) u54 54),(R (R Z2883 u24 24) u54 54)⟩⟩,⟨⟨(R u15 Z320 15),Z4138,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R u18 Z1308 18),Z5159,(R u18 Z1308 18),(R u18 Z1308 18)⟩,⟨Z2147,Z6248,Z2147,Z2147⟩,⟨Z3100,Z7338,Z3100,Z3100⟩⟩,⟨⟨(R u79 Z551 79),(R Z4384 u36 36),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1482,(R Z5395 u86 86),Z1482,Z1482⟩,⟨Z2353,Z6512,Z2353,Z2353⟩,⟨(R u127 Z3256 127),Z7601,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u15 Z728 15),(R Z4580 u36 36),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R Z1733 u36 36),Z5575,(R Z1733 u36 36),(R Z1733 u36 36)⟩,⟨(R u113 Z2624 113),Z6920,(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3542,Z7719,Z3542,Z3542⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3849,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R Z1153 u24 24),(R Z4887 u106 106),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z1978,(R Z5850 u106 106),Z1978,Z1978⟩,⟨(R u113 Z2946 113),Z7117,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R Z377 u24 24),Z4178,(R Z377 u24 24),(R Z377 u24 24)⟩,⟨Z1341,(R (R Z5317 u36 36) u86 86),Z1341,Z1341⟩,⟨(R Z2210 u47 47),Z6280,(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨Z3120,Z7372,Z3120,Z3120⟩⟩,⟨⟨(R u76 (R u68 Z608 68) 76),Z4436,(R u76 (R u68 Z608 68) 76),(R u76 (R u68 Z608 68) 76)⟩,⟨Z1511,Z5429,Z1511,Z1511⟩,⟨(R u48 Z2471 48),Z6572,(R u48 Z2471 48),(R u48 Z2471 48)⟩,⟨(R u127 (R u126 Z3292 126) 127),Z7639,(R u127 (R u126 Z3292 126) 127),(R u127 (R u126 Z3292 126) 127)⟩⟩,⟨⟨(R u79 Z753 79),(R Z4652 u106 106),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1796,(R Z5656 u106 106),Z1796,Z1796⟩,⟨Z2690,Z6971,Z2690,Z2690⟩,⟨Z3615,(R Z7753 u104 104),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u65 Z233 65),(R Z3911 u86 86),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u88 (R (R Z1230 u84 84) u86 86) 88),(R Z5086 u86 86),(R u88 (R (R Z1230 u84 84) u86 86) 88),(R u88 (R (R Z1230 u84 84) u86 86) 88)⟩,⟨(R u48 Z2039 48),Z6072,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨(R u126 Z3002 126),Z7144,(R u126 Z3002 126),(R u126 Z3002 126)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4282 u86 86),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1393,(R Z5341 u86 86),Z1393,Z1393⟩,⟨(R u48 Z2254 48),Z6336,(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨(R u127 Z3166 127),Z7429,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u79 Z659 79),(R Z4486 u106 106),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R Z1547 u86 86),(R Z5522 u36 36),(R Z1547 u86 86),(R Z1547 u86 86)⟩,⟨(R u113 Z2528 113),(R Z6632 u104 104),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3380,Z7664,Z3380,Z3380⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),Z4759,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u68 Z1854 68),(R Z5718 u106 106),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u118 (R u113 Z2733 113) 118),Z6996,(R u118 (R u113 Z2733 113) 118),(R u118 (R u113 Z2733 113) 118)⟩,⟨Z3663,(R Z7800 u104 104),Z3663,Z3663⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3729,Z7841,(R u65 Z29 65)⟩,⟨(R u20 (R u18 Z972 18) 20),(R Z4819 u106 106),(R u20 (R u18 Z972 18) 20),(R u20 (R u18 Z972 18) 20)⟩,⟨Z1922,(R Z5777 u36 36),Z1922,Z1922⟩,⟨(R u127 Z2840 127),Z7053,(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨Z291,(R Z4022 u106 106),Z291,Z291⟩,⟨Z1291,(R Z5141 u106 106),Z1291,Z1291⟩,⟨(R Z2134 u106 106),Z6148,(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨Z3079,Z7296,Z3079,Z3079⟩⟩,⟨⟨(R u76 Z497 76),Z4338,(R u76 Z497 76),(R u76 Z497 76)⟩,⟨(R u76 Z1436 76),(R (R Z5379 u36 36) u86 86),(R u76 Z1436 76),(R u76 Z1436 76)⟩,⟨Z2339,(R Z6468 u104 104),Z2339,Z2339⟩,⟨(R u63 Z3237 63),Z7574,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨Z712,Z4542,Z712,Z712⟩,⟨(R u88 Z1650 88),Z5556,(R u88 Z1650 88),(R u88 Z1650 88)⟩,⟨(R u113 Z2569 113),Z6700,(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3493,Z7692,Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3773,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z1074 u86 86),(R Z4869 u106 106),(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨Z1955,(R Z5818 u106 106),Z1955,Z1955⟩,⟨(R u118 (R u88 Z2889 88) 118),Z7102,(R u118 (R u88 Z2889 88) 118),(R u118 (R u88 Z2889 88) 118)⟩⟩,⟨⟨(R u79 Z335 79),Z4146,(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1320,(R Z5165 u106 106),Z1320,Z1320⟩,⟨Z2151,Z6256,Z2151,Z2151⟩,⟨Z3107,Z7343,Z3107,Z3107⟩⟩,⟨⟨(R u76 (R u68 Z593 68) 76),(R Z4396 u106 106),(R u76 (R u68 Z593 68) 76),(R u76 (R u68 Z593 68) 76)⟩,⟨Z1494,(R (R Z5401 u86 86) u106 106),Z1494,Z1494⟩,⟨(R u48 Z2361 48),Z6522,(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨(R u127 Z3260 127),(R Z7617 u104 104),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R (R u15 Z741 15) u47 47),Z4600,(R (R u15 Z741 15) u47 47),(R (R u15 Z741 15) u47 47)⟩,⟨Z1737,Z5599,Z1737,Z1737⟩,⟨(R u113 Z2635 113),(R Z6925 u104 104),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3560,Z7726,Z3560,Z3560⟩⟩⟩,⟨⟨⟨(R u76 (R u68 Z182 68) 76),Z3861,(R u76 (R u68 Z182 68) 76),(R u76 (R u68 Z182 68) 76)⟩,⟨(R u88 Z1159 88),(R Z5073 u86 86),(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨(R Z2001 u47 47),Z5938,(R Z2001 u47 47),(R Z2001 u47 47)⟩,⟨(R u113 Z2955 113),(R Z7121 u104 104),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u88 (R u68 Z385 68) 88),(R Z4258 u86 86),(R u88 (R u68 Z385 68) 88),(R u88 (R u68 Z385 68) 88)⟩,⟨Z1366,(R Z5327 u86 86),Z1366,Z1366⟩,⟨Z2218,Z6292,Z2218,Z2218⟩,⟨Z3124,Z7387,Z3124,Z3124⟩⟩,⟨⟨(R u76 Z614 76),Z4452,(R u76 Z614 76),(R u76 Z614 76)⟩,⟨(R Z1522 u62 62),(R Z5474 u106 106),(R Z1522 u62 62),(R Z1522 u62 62)⟩,⟨(R u48 (R Z2478 u47 47) 48),Z6584,(R u48 (R Z2478 u47 47) 48),(R u48 (R Z2478 u47 47) 48)⟩,⟨(R u127 Z3299 127),(R Z7645 u104 104),(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩,⟨⟨(R u15 Z760 15),(R Z4664 u106 106),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1808,(R Z5664 u36 36),Z1808,Z1808⟩,⟨(R Z2697 u84 84),Z6976,(R Z2697 u84 84),(R Z2697 u84 84)⟩,⟨Z3619,Z7758,Z3619,Z3619⟩⟩⟩,⟨⟨⟨Z244,(R Z3986 u86 86),Z244,Z244⟩,⟨(R u88 (R (R Z1234 u84 84) u86 86) 88),Z5103,(R u88 (R (R Z1234 u84 84) u86 86) 88),(R u88 (R (R Z1234 u84 84) u86 86) 88)⟩,⟨Z2046,Z6082,Z2046,Z2046⟩,⟨Z3018,(R Z7153 u104 104),Z3018,Z3018⟩⟩,⟨⟨(R u65 Z449 65),(R Z4290 u86 86),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1398,(R Z5350 u86 86),Z1398,Z1398⟩,⟨(R u76 Z2278 76),Z6408,(R u76 Z2278 76),(R u76 Z2278 76)⟩,⟨(R u126 (R u118 Z3211 118) 126),(R Z7437 u104 104),(R u126 (R u118 Z3211 118) 126),(R u126 (R u118 Z3211 118) 126)⟩⟩,⟨⟨Z682,Z4494,Z682,Z682⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5533,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2532 113),(R Z6640 u104 104),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3397,(R Z7670 u104 104),Z3397,Z3397⟩⟩,⟨⟨(R u20 (R u18 Z876 18) 20),Z4765,(R u20 (R u18 Z876 18) 20),(R u20 (R u18 Z876 18) 20)⟩,⟨(R u68 Z1864 68),(R (R Z5754 u36 36) u106 106),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u113 Z2744 113),(R Z7009 u104 104),(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3672,Z7808,Z3672,Z3672⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32653 ok32653)
