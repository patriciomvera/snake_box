import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H1_R1_H4_R1_H1_R1_H3_R1_H2_R1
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
private def s16241 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 138550948364346) (lf 57349) (lf 57349)) (node (lf 8929061901273753084066) (lf 1062952873400696888) (lf 8929061901273753084066) (lf 8929061901273753084066)) (lf 16040927463) (lf 3178841)) (node (node (lf 113259295359110) (lf 127550328602632) (lf 113259295359110) (lf 113259295359110)) (lf 1405154423445291032) (lf 9224480056519836713138) (lf 113260637044752)) (node (node (lf 87971199107220) (lf 9003074034455920082956) (lf 87971199107220) (lf 87971199107220)) (lf 12175328513094792527882) (lf 2072701) (lf 83565836697616)) (node (node (lf 319523) (lf 846766893926121508) (lf 319523) (lf 319523)) (lf 104576584825608357357895706) (lf 3293461) (lf 138548666662936))) (node (node (node (lf 872488965) (lf 1008926170815397978) (lf 872488965) (lf 872488965)) (node (lf 33538930286613) (lf 1062952873400926268) (lf 33538930286613) (lf 33538930286613)) (lf 1925227) (lf 3260771)) (node (node (lf 14161436819) (lf 666609714423037964) (lf 14161436819) (lf 14161436819)) (lf 138001394393259) (lf 2023543) (lf 89620667564060)) (node (node (lf 14698373275) (lf 9002776801278559600660) (lf 14698373275) (lf 14698373275)) (lf 5302214727) (lf 139104664395965) (lf 360464)) (node (node (lf 56628540137479) (lf 8707908128071660404772) (lf 56628540137479) (lf 56628540137479)) (lf 1843421) (lf 3195173) (lf 138548935098396))) (node (node (node (lf 13356032135) (lf 846753699786227720) (lf 13356032135) (lf 13356032135)) (lf 134702322573461) (lf 13429788193594314408036) (lf 3375473)) (node (node (lf 12147957909) (lf 6936723446222775697420) (lf 12147957909) (lf 12147957909)) (lf 68723570810925) (lf 2039929) (lf 819754099167117364)) (node (node (lf 8117288054694580748428) (lf 7748479269057321205780) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 14698602707) (lf 1958111) (lf 12214255632)) (node (node (lf 128654337392778) (lf 93464394399786) (lf 128654337392778) (lf 128654337392778)) (lf 106390194929471084095537184) (lf 3162419) (lf 16912449580))) (node (node (node (lf 13624500363) (lf 1098968476816801800) (lf 13624500363) (lf 13624500363)) (lf 30239992635415) (lf 8657969257) (lf 3391869)) (node (node (lf 12282159251) (lf 990868890009927692) (lf 12282159251) (lf 12282159251)) (lf 2105533) (lf 2056315) (lf 15033720928)) (node (node (lf 1237135) (lf 6936723459416915230756) (lf 1237135) (lf 1237135)) (lf 48934106587159) (lf 3219847) (lf 1135043453861691408)) (node (node (lf 11142328850567594852366) (lf 990889780730855474) (lf 11142328850567594852366) (lf 11142328850567594852366)) (lf 1925283) (lf 3506491) (lf 1135030259721961518)))) (node (node (node (node (lf 90119) (lf 123159664394326) (lf 90119) (lf 90119)) (node (lf 1482805) (lf 115454627168312) (lf 1482805) (lf 1482805)) (lf 16040911015) (lf 3244381)) (node (node (lf 10035172900632860393480) (lf 945859281344233480) (lf 10035172900632860393480) (lf 10035172900632860393480)) (lf 1531963) (lf 68727329300533) (lf 734172511369134104)) (node (node (lf 10738671764) (lf 6936714443421567451156) (lf 10738671764) (lf 10738671764)) (lf 13893197963) (lf 68726792364093) (lf 83570400100368)) (node (node (lf 1368227) (lf 7305757420083579682852) (lf 1368227) (lf 1368227)) (lf 9224371956933029609626) (lf 3424537) (lf 9298167903037351002136))) (node (node (node (lf 2483134469) (lf 9298276025712291807322) (lf 2483134469) (lf 2483134469)) (node (lf 64325255864341) (lf 8707908141265799938108) (lf 64325255864341) (lf 64325255864341)) (lf 16040960235) (lf 3211625)) (node (node (lf 29139004497941) (lf 6125057699778824273932) (lf 29139004497941) (lf 29139004497941)) (lf 1126003273486450858) (lf 7986798647) (lf 100066497314860)) (node (node (lf 51131384569877) (lf 9002812830075578630164) (lf 51131384569877) (lf 51131384569877)) (lf 999912930287337614) (lf 9335178535360133824700) (lf 7516553232)) (node (node (lf 1035927981061849222) (lf 6936741474914936373286) (lf 1035927981061849222) (lf 1035927981061849222)) (lf 2072797) (lf 3326245) (lf 9298275991627431346204))) (node (node (node (lf 1188963496839159814) (lf 765693303332175880) (lf 1188963496839159814) (lf 1188963496839159814)) (lf 134702322458773) (lf 13429788193594314358828) (lf 3228021)) (node (node (lf 1677910023) (lf 765688906225369100) (lf 1677910023) (lf 1677910023)) (lf 12685107357) (lf 70926621024313) (lf 98966986162228)) (node (node (lf 8117414157133615890572) (lf 8707709960891962720276) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 16309182611) (lf 8658067553) (lf 102262098051088)) (node (node (lf 24741897609229) (lf 8117414162626811232298) (lf 24741897609229) (lf 24741897609229)) (lf 1153045214564941984) (lf 3473719) (lf 1117012562409111596))) (node (node (node (lf 9887580933094851559428) (lf 93462246801416) (lf 9887580933094851559428) (lf 9887580933094851559428)) (lf 93696104730989123407757334) (lf 7852679219) (lf 3359103)) (node (node (lf 14429905047) (lf 846753701665669132) (lf 14429905047) (lf 14429905047)) (lf 614467) (lf 8255266875) (lf 16912769148)) (node (node (lf 6509830173) (lf 6936741473815424745508) (lf 6509830173) (lf 6509830173)) (lf 999917328870719638) (lf 3211529) (lf 9297861658262689251352)) (node (node (lf 63225878470707) (lf 8560136024794692288562) (lf 63225878470707) (lf 63225878470707)) (lf 7852597349) (lf 3162439) (lf 113261777895476)))) (node (node (node (node (lf 77978150488493595035746308) (lf 14630649946) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 64325255864371) (lf 134148203937848) (lf 64325255864371) (lf 64325255864371)) (lf 1908841) (lf 3318163)) (node (node (lf 5570207763) (lf 1062952873400696840) (lf 5570207763) (lf 5570207763)) (lf 67623924883483) (lf 139104933028083) (lf 89620399128600)) (node (node (lf 6107389979) (lf 747678905762365460) (lf 6107389979) (lf 6107389979)) (lf 1810635) (lf 114852675792886373586534460) (lf 85764994203664)) (node (node (lf 10773132750418740527108) (lf 8117414159328276348964) (lf 10773132750418740527108) (lf 10773132750418740527108)) (lf 53332555816989) (lf 3473693) (lf 85769423519772))) (node (node (node (lf 1543577607) (lf 765688908842614796) (lf 1543577607) (lf 1543577607)) (node (lf 64324987297813) (lf 1099008059235991640) (lf 64324987297813) (lf 64324987297813)) (lf 16040943787) (lf 3342697)) (node (node (lf 10182836931262867980292) (lf 6936714439023520940044) (lf 10182836931262867980292) (lf 10182836931262867980292)) (lf 1548349) (lf 16712130775) (lf 119857706909740)) (node (node (lf 85837127663781805736280076) (lf 945837291111645204) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (lf 7584096335) (lf 974943) (lf 376848)) (node (node (lf 15570616484) (lf 9002812839971183280166) (lf 15570616484) (lf 15570616484)) (lf 778327) (lf 3375405) (lf 1008905279020367916))) (node (node (node (lf 5033271307) (lf 1062930883167813640) (lf 5033271307) (lf 5033271307)) (lf 1098977826827436180) (lf 7449927727) (lf 3252619)) (node (node (lf 3691175943) (lf 8117333081340843999244) (lf 3691175943) (lf 3691175943)) (lf 12685058205) (lf 113643749955258445950812216) (lf 1116992774085738550)) (node (node (lf 778263) (lf 1044916484390453268) (lf 778263) (lf 778263)) (lf 14832787605) (lf 17249050873) (lf 14630469648)) (node (node (lf 59926403964941) (lf 8707755008982864412714) (lf 59926403964941) (lf 59926403964941)) (lf 876647) (lf 3227961) (lf 100063074762798))) (node (node (node (lf 9887652997286160605188) (lf 846774590507466760) (lf 9887652997286160605188) (lf 9887652997286160605188)) (lf 100617260679318) (lf 16846332147) (lf 3539327)) (node (node (lf 48929945346057) (lf 9002857861673805905932) (lf 48929945346057) (lf 48929945346057)) (lf 12027736550504384708614) (lf 16980599003) (lf 119857707090010)) (node (node (lf 10805813401) (lf 8560054952304818077732) (lf 10805813401) (lf 10805813401)) (lf 66526963769431) (lf 3326217) (lf 1008889885857513496)) (node (node (lf 92487031301390908245950482) (lf 9002956961756329164850) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (lf 7852564517) (lf 3244363) (lf 9150593965840568942644)))) (node (node (node (node (lf 1204363) (lf 138553498501216) (lf 1204363) (lf 1204363)) (node (lf 29140480991253) (lf 1099008059235991608) (lf 29140480991253) (lf 29140480991253)) (lf 1621361844068098150) (lf 3490145)) (node (node (lf 10403094675) (lf 134148203937800) (lf 10403094675) (lf 10403094675)) (lf 94905178124558541550600218) (lf 16980582645) (lf 819744752848519196)) (node (node (lf 12550627475) (lf 765693304271880212) (lf 12550627475) (lf 12550627475)) (lf 1810573) (lf 141304224719085) (lf 3087368208)) (node (node (lf 88255274414894044026257412) (lf 8707755005684329529380) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (lf 15101305051) (lf 3408159) (lf 102265050841116))) (node (node (node (lf 11208351879) (lf 666609712007053320) (lf 11208351879) (lf 11208351879)) (lf 103915996995733) (lf 1941613) (lf 3260781)) (node (node (lf 10537312403) (lf 8560027917512914272268) (lf 10537312403) (lf 10537312403)) (lf 33539064438813) (lf 16577781975) (lf 138549404860460)) (node (node (lf 103914386137229) (lf 1062930883168108564) (lf 103914386137229) (lf 103914386137229)) (lf 184725470445646) (lf 2105583) (lf 7516569616)) (node (node (lf 90068884478223274941366282) (lf 801734195918815274) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (lf 1827031) (lf 3408175) (lf 1008908577555300396))) (node (node (node (lf 11476770955) (lf 90163711868936) (lf 11476770955) (lf 11476770955)) (lf 31339772796967) (lf 131407344877774) (lf 3506553)) (node (node (lf 10268893331) (lf 801717703244398604) (lf 10268893331) (lf 10268893331)) (lf 516155) (lf 140754200477940) (lf 1008908582051905594)) (node (node (lf 1319063) (lf 9003001981259928535060) (lf 1319063) (lf 1319063)) (lf 1810581) (lf 2105593) (lf 16912449552)) (node (node (lf 59927477723149) (lf 8707908131370195288106) (lf 59927477723149) (lf 59927477723149)) (lf 1925351) (lf 3359035) (lf 981902372551442478))) (node (node (node (lf 3154255887) (lf 111055640920072) (lf 3154255887) (lf 3154255887)) (lf 31339772813337) (lf 16577880243) (lf 98966985670672)) (node (node (lf 31338296188937) (lf 1098955282677694476) (lf 31338296188937) (lf 31338296188937)) (lf 126458200121478) (lf 16846250203) (lf 1135030262339436640)) (node (node (lf 15100813465) (lf 6936777502612443775012) (lf 15100813465) (lf 15100813465)) (lf 1549291054346977304) (lf 3293453) (lf 117657945423896)) (node (node (lf 133602945179827) (lf 9003074055346641010738) (lf 133602945179827) (lf 133602945179827)) (lf 7047274567) (lf 3277139) (lf 8265123229802647207990))))) (node (node (node (node (node (lf 90117) (lf 117661569302606) (lf 90117) (lf 90117)) (node (lf 8929043885775664726162) (lf 1098981670956531768) (lf 8929043885775664726162) (lf 8929043885775664726162)) (lf 16577798375) (lf 3277145)) (node (node (lf 1140973577) (lf 129749620293640) (lf 1140973577) (lf 1140973577)) (lf 1405189058262908980) (lf 2007157) (lf 123156241842192)) (node (node (lf 87971199107220) (lf 6272631656766815633428) (lf 87971199107220) (lf 87971199107220)) (lf 12175328519691862294538) (lf 68727329366109) (lf 83565970915344)) (node (node (lf 352291) (lf 90165859516452) (lf 352291) (lf 352291)) (lf 9224371956933029675210) (lf 3326229) (lf 8265123213309972791320))) (node (node (node (lf 1409359877) (lf 9150593986731289870426) (lf 1409359877) (lf 1409359877)) (node (lf 64325524332597) (lf 1098981670956761148) (lf 64325524332597) (lf 64325524332597)) (lf 7315742795) (lf 3342691)) (node (node (lf 7748434236364146507923) (lf 6936642381429482881036) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 102816351084699) (lf 8121147479) (lf 1116982328255512604)) (node (node (lf 1286173) (lf 801722101290909716) (lf 1286173) (lf 1286173)) (lf 113813078204559) (lf 9445872513900345131228) (lf 117653515894800)) (node (node (lf 10847144907794593103878) (lf 9003074047650059616292) (lf 10847144907794593103878) (lf 10847144907794593103878)) (lf 16980386013) (lf 3227941) (lf 9150566931048665137180))) (node (node (node (lf 9739988966106397196292) (lf 990868890009567240) (lf 9739988966106397196292) (lf 9739988966106397196292)) (lf 103915996881045) (lf 13429734148749317144620) (lf 3408241)) (node (node (lf 12147990677) (lf 8707610877302113878028) (lf 12147990677) (lf 12147990677)) (lf 68723570810909) (lf 66528306077785) (lf 837768497676632116)) (node (node (lf 8117414157133615939732) (lf 846758099712180244) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 14430134419) (lf 1153058960071049438) (lf 100063074762768)) (node (node (lf 1053944578863022218) (lf 1062942977796014122) (lf 1053944578863022218) (lf 1053944578863022218)) (lf 140752589668572) (lf 3375413) (lf 1008923970718318636))) (node (node (node (lf 7453250302387237781643) (lf 91263223513096) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 65424633159703) (lf 13577380161132323242088) (lf 3416479)) (node (node (lf 14429642899) (lf 1044912086343680012) (lf 14429642899) (lf 14429642899)) (lf 2105505) (lf 8389615707) (lf 917539)) (node (node (lf 999887088542466190) (lf 8707610890496253411364) (lf 999887088542466190) (lf 999887088542466190)) (lf 103367511432038939215052822) (lf 3285391) (lf 8043483061248158040088)) (node (node (lf 11142328850567594819598) (lf 1062947375842525234) (lf 11142328850567594819598) (lf 11142328850567594819598)) (lf 1990819) (lf 3522875) (lf 136347495825454)))) (node (node (node (node (lf 155655) (lf 14362214486) (lf 155655) (lf 155655)) (node (lf 33538930286643) (lf 120952453791800) (lf 33538930286643) (lf 33538930286643)) (lf 16577781959) (lf 3277149)) (node (node (lf 1204243) (lf 103359999082504) (lf 1204243) (lf 1204243)) (lf 33539064487979) (lf 112434676557187077582389300) (lf 89620398571544)) (node (node (lf 1269787) (lf 738671708655091732) (lf 1269787) (lf 1269787)) (lf 14698504331) (lf 114852675792889672658419772) (lf 1116976278524854288)) (node (node (lf 1400995) (lf 7453331372673524531236) (lf 1400995) (lf 1400995)) (lf 9224371956382669815962) (lf 3490073) (lf 1116976278525575192))) (node (node (node (lf 2483200005) (lf 1117015860944175200) (lf 2483200005) (lf 2483200005)) (node (lf 33538661720085) (lf 9003056046445689634876) (lf 33538661720085) (lf 33538661720085)) (lf 16846266603) (lf 3228009)) (node (node (lf 10182728842672787832836) (lf 6272631652368769122316) (lf 10182728842672787832836) (lf 10182728842672787832836)) (lf 1126003273486450842) (lf 7986667575) (lf 102265520603180)) (node (node (lf 51131384569869) (lf 846758097833099284) (lf 51131384569869) (lf 51131384569869)) (lf 1071978770998050958) (lf 9445872510601273245884) (lf 136347495268368)) (node (node (lf 1368229) (lf 8707628905994274553894) (lf 1368229) (lf 1368229)) (lf 1810589) (lf 3162407) (lf 376876))) (node (node (node (lf 1188963496839159812) (lf 81367618715656) (lf 1188963496839159812) (lf 1188963496839159812)) (lf 846776247694688404) (lf 16980484331) (lf 3277173)) (node (node (lf 3691192343) (lf 6936741460621285212172) (lf 3691192343) (lf 3691192343)) (lf 16980091067) (lf 66527500640313) (lf 1135006073083625524)) (node (node (lf 221207) (lf 9002857866071852417044) (lf 221207) (lf 221207)) (lf 1089990970954113170) (lf 8658034801) (lf 1135009369000722448)) (node (node (lf 59926403964965) (lf 8560136020396645777450) (lf 59926403964965) (lf 59926403964965)) (lf 140752589668512) (lf 3506487) (lf 1117015860944044076))) (node (node (node (lf 9887652990688889487364) (lf 846770192460890120) (lf 9887652990688889487364) (lf 9887652990688889487364)) (lf 100617327796375) (lf 7986896947) (lf 3383707)) (node (node (lf 7896026202252887867526) (lf 8117414146134136815628) (lf 7896026202252887867526) (lf 7896026202252887867526)) (lf 680003) (lf 8255135803) (lf 1008919577168183374)) (node (node (lf 2214797329) (lf 7305676355290286866468) (lf 2214797329) (lf 2214797329)) (lf 1108007568553951382) (lf 3227913) (lf 810731499300421656)) (node (node (lf 63225610002451) (lf 9002857882564526833714) (lf 63225610002451) (lf 63225610002451)) (lf 7047258149) (lf 3293511) (lf 123157382692916)))) (node (node (node (node (lf 1138823) (lf 138553095848026) (lf 1138823) (lf 1138823)) (node (lf 33538661834789) (lf 1062970465587003448) (lf 33538661834789) (lf 33538661834789)) (lf 13282196226605860044900) (lf 3375457)) (node (node (lf 5570224147) (lf 1098981670956531720) (lf 5570224147) (lf 5570224147)) (lf 94902964506261946789871642) (lf 16712114419) (lf 1134996726496591896)) (node (node (lf 10537361555) (lf 6936723450620822208532) (lf 10537361555) (lf 10537361555)) (lf 1941707) (lf 139105067245805) (lf 10469212176)) (node (node (lf 10773348927599370608674) (lf 8560136017098110894116) (lf 10773348927599370608674) (lf 10773348927599370608674)) (lf 68725718605853) (lf 3490077) (lf 85769423536156))) (node (node (node (lf 2617319431) (lf 990868890009985036) (lf 2617319431) (lf 2617319431)) (node (lf 93091568025198314593337380) (lf 9003074085033454960744) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (lf 16846250155) (lf 3178861)) (node (node (lf 10182836931263069331460) (lf 7305649320498383061004) (lf 10182836931263069331460) (lf 10182836931263069331460)) (lf 33539064504365) (lf 16712130743) (lf 123156241842220)) (node (node (lf 86322065875085) (lf 81369766494228) (lf 86322065875085) (lf 86322065875085)) (lf 6510206993) (lf 115457138689183988937637950) (lf 113254932529168)) (node (node (lf 1400875) (lf 91265371144230) (lf 1400875) (lf 1400875)) (lf 778319) (lf 3391789) (lf 98963563118636))) (node (node (node (lf 5033517067) (lf 1098959680723648520) (lf 5033517067) (lf 5033517067)) (lf 9002857884217955877012) (lf 7449731119) (lf 3375481)) (node (node (lf 5838659591) (lf 8560054939110678544396) (lf 5838659591) (lf 5838659591)) (lf 16980091061) (lf 136905775554793) (lf 1135007172595253302)) (node (node (lf 516111) (lf 1062930883168370708) (lf 516111) (lf 516111)) (lf 2007251) (lf 17249050849) (lf 15033171984)) (node (node (lf 33538124849165) (lf 9002902914162754109482) (lf 33538124849165) (lf 33538124849165)) (lf 942183) (lf 3277113) (lf 102262098051118))) (node (node (node (lf 10537246859) (lf 97862440861704) (lf 10537246859) (lf 10537246859)) (lf 135252212596902) (lf 16443662547) (lf 10939293740)) (node (node (lf 31337759285257) (lf 8707754992490189996044) (lf 31337759285257) (lf 31337759285257)) (lf 118211393151111) (lf 16980598971) (lf 1117012565295038554)) (node (node (lf 1319069) (lf 8707628904894762926116) (lf 1319069) (lf 1319069)) (lf 53332287348761) (lf 3178765) (lf 83570400264216)) (node (node (lf 92487031319405306755432466) (lf 1098976173398622258) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (lf 1892455) (lf 3260747) (lf 1116991671688364084)))) (node (node (node (node (lf 1335435) (lf 16643981424) (lf 1335435) (lf 1335435)) (node (lf 64324987412517) (lf 8560199080687033729084) (lf 64324987412517) (lf 64324987412517)) (lf 1621361844068098148) (lf 3514795)) (node (node (lf 12013707411) (lf 1062970465587003400) (lf 12013707411) (lf 12013707411)) (lf 103916399648939) (lf 16712114357) (lf 837759151358033948)) (node (node (lf 14698111123) (lf 6936741465019331723284) (lf 14698111123) (lf 14698111123)) (lf 1941645) (lf 141304224719037) (lf 98959536521232)) (node (node (lf 12080947362) (lf 1044925280483475492) (lf 12080947362) (lf 12080947362)) (lf 1810651) (lf 3490079) (lf 119857237147676))) (node (node (node (lf 13355835527) (lf 738667307118723080) (lf 13355835527) (lf 13355835527)) (lf 134702859460787) (lf 68726792478765) (lf 3309933)) (node (node (lf 12147925139) (lf 8707601870102859120652) (lf 12147925139) (lf 12147925139)) (lf 68723570860077) (lf 16577781943) (lf 1335342)) (node (node (lf 121508719730837) (lf 1098959680723943444) (lf 121508719730837) (lf 121508719730837)) (lf 1728595) (lf 2056439) (lf 136347495284752)) (node (node (lf 90068884532266470469812234) (lf 6936777505910978658346) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (lf 1827023) (lf 3440943) (lf 15033172012))) (node (node (node (lf 13624254603) (lf 846766893925957640) (lf 13624254603) (lf 13624254603)) (lf 31339772796951) (lf 62129856946281) (lf 3187075)) (node (node (lf 10268893319) (lf 9002812825677532119052) (lf 10268893319) (lf 10268893319)) (lf 516151) (lf 136905708437736) (lf 102265521045562)) (node (node (lf 1319055) (lf 9003056024455457079316) (lf 1319055) (lf 1319055)) (lf 2007189) (lf 2105569) (lf 1117015860944044048)) (node (node (lf 11068532865973856059428) (lf 9003074050948594499626) (lf 11068532865973856059428) (lf 11068532865973856059428)) (lf 1990887) (lf 3391803) (lf 117655261069358))) (node (node (node (lf 5301985295) (lf 115454224302088) (lf 5301985295) (lf 5301985295)) (lf 66524279136309) (lf 16846315731) (lf 100066497314832)) (node (node (lf 48932092846089) (lf 8707854071681992327180) (lf 48932092846089) (lf 48932092846089)) (lf 1035945575865442438) (lf 16846250171) (lf 136350381572208)) (node (node (lf 1843361) (lf 801730899531415588) (lf 1843361) (lf 1843361)) (lf 1549304248956297240) (lf 3326221) (lf 123155503644696)) (node (node (lf 102816485367955) (lf 103359999082552) (lf 102816485367955) (lf 102816485367955)) (lf 7047274535) (lf 3293523) (lf 9298167919530025418806))))) (node (node (node (node (node (lf 155653) (lf 123159127523406) (lf 155653) (lf 155653)) (node (lf 8929061900174174208146) (lf 108857557303352) (lf 8929061900174174208146) (lf 8929061900174174208146)) (lf 15638257863) (lf 3293529)) (node (node (lf 1140957193) (lf 134148203675656) (lf 1140957193) (lf 1140957193)) (lf 11511308765289750364184) (lf 68727329415221) (lf 10939662352)) (node (node (lf 10268885140) (lf 6567779561946705330196) (lf 10268885140) (lf 10268885140)) (lf 14698537163) (lf 68727329366077) (lf 837753097467133968)) (node (node (lf 417827) (lf 1062939679261130788) (lf 417827) (lf 417827)) (lf 8191345281055680184474) (lf 3326231) (lf 9298140881439586730008))) (node (node (node (lf 2483101701) (lf 9298167939321234718810) (lf 2483101701) (lf 2483101701)) (node (lf 31339638464533) (lf 8560280145480326545468) (lf 31339638464533) (lf 31339638464533)) (lf 7315742763) (lf 3506535)) (node (node (lf 1220629) (lf 8707529812508821061644) (lf 1220629) (lf 1220629)) (lf 138001260109995) (lf 8121147447) (lf 1134996726765027356)) (node (node (lf 33537050976269) (lf 6936777493816350752788) (lf 33537050976269) (lf 33537050976269)) (lf 131405532684431) (lf 9445872513900345000124) (lf 119852807585808)) (node (node (lf 10847144912192639614982) (lf 6567806593440074252326) (lf 10847144912192639614982) (lf 10847144912192639614982)) (lf 15101304989) (lf 3260709) (lf 9150593952646429409308))) (node (node (node (lf 1188959098322862084) (lf 1062926485121237000) (lf 1188959098322862084) (lf 1188959098322862084)) (lf 134702859460773) (lf 13429788193594314407980) (lf 3482023)) (node (node (lf 810733705035423890) (lf 9002758782482003574796) (lf 810733705035423890) (lf 810733705035423890)) (lf 68723570745373) (lf 66528306077753) (lf 981883685752750132)) (node (node (lf 8117414157133615939724) (lf 8117414150532183326740) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 16309248211) (lf 8658067577) (lf 1135007169977434128)) (node (node (lf 1053944578863022218) (lf 1098971775351849002) (lf 1053944578863022218) (lf 1053944578863022218)) (lf 123709958095008) (lf 3359031) (lf 1117010363385823276))) (node (node (node (lf 1155085) (lf 846767993437601800) (lf 1155085) (lf 1155085)) (lf 93696104730989123407855654) (lf 1990771) (lf 3506557)) (node (node (lf 12282159239) (lf 1062926485121597452) (lf 12282159239) (lf 12282159239)) (lf 17181409440) (lf 8389615675) (lf 1335408)) (node (node (lf 2214830105) (lf 6567806592340562624548) (lf 2214830105) (lf 2214830105)) (lf 135804116164807) (lf 3350935) (lf 8264843990133075312664)) (node (node (lf 1466419) (lf 1098976173398360114) (lf 1466419) (lf 1466419)) (lf 133056612319394) (lf 3350935) (lf 138546787516462)))) (node (node (node (node (lf 548871) (lf 136353804124246) (lf 548871) (lf 548871)) (node (lf 31339638579237) (lf 127550328864824) (lf 31339638579237) (lf 31339638579237)) (lf 16577781927) (lf 3293533)) (node (node (lf 1812111379) (lf 990895278289027080) (lf 1812111379) (lf 1812111379)) (lf 32439015923739) (lf 13724918087124272316468) (lf 819744752580083736)) (node (node (lf 3959660571) (lf 8707601874500905631764) (lf 3959660571) (lf 3959660571)) (lf 129207314800843) (lf 114852675792889672658288700) (lf 1134990677302771728)) (node (node (lf 1466531) (lf 7748479277853414228004) (lf 1466531) (lf 1466531)) (lf 1810525) (lf 3375389) (lf 10469343260))) (node (node (node (lf 1105927) (lf 9298276029010826690656) (lf 1105927) (lf 1105927)) (node (lf 64325524299813) (lf 9003074060844199149628) (lf 64325524299813) (lf 64325524299813)) (lf 15906726059) (lf 3260777)) (node (node (lf 10182836931263069331474) (lf 6567779557548658819084) (lf 10182836931263069331474) (lf 10182836931263069331474)) (lf 1126003273486385306) (lf 16712130803) (lf 1335340)) (node (node (lf 85835946946058649289785356) (lf 891794094777892884) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (lf 1071978770998018190) (lf 1007735) (lf 138546786959376)) (node (node (lf 1908903) (lf 9002776811174164250662) (lf 1908903) (lf 1908903)) (lf 794719) (lf 3309863) (lf 123151745138732))) (node (node (node (lf 1138699) (lf 846758097832804360) (lf 1138699) (lf 1138699)) (lf 1098981675319574692) (lf 16913375466) (lf 3309941)) (node (node (lf 5838675991) (lf 7305676342096147333132) (lf 5838675991) (lf 5838675991)) (lf 103916399665309) (lf 113643749955258445950943320) (lf 837769597188259894)) (node (node (lf 221199) (lf 9002902902068126203924) (lf 221199) (lf 221199)) (lf 1810643) (lf 8658034785) (lf 13825064976)) (node (node (lf 33538124898317) (lf 8707709972986590625834) (lf 33538124898317) (lf 33538124898317)) (lf 843877) (lf 3522871) (lf 138546787516460))) (node (node (node (lf 9887652997286160605194) (lf 1062942977795899400) (lf 9887652997286160605194) (lf 9887652997286160605194)) (lf 135801968418983) (lf 8255332403) (lf 3441023)) (node (node (lf 1253401) (lf 8560136003903971360780) (lf 1253401) (lf 1253401)) (lf 1630279) (lf 16980599027) (lf 113260637323342)) (node (node (lf 6509830169) (lf 765702102512386084) (lf 6509830169) (lf 6509830169)) (lf 1108007568553853078) (lf 3260681) (lf 10200907800)) (node (node (lf 92484965266054652776169490) (lf 9002902918560800620594) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (lf 7852630117) (lf 3342663) (lf 12080513076)))) (node (node (node (node (lf 1204359) (lf 15033303136) (lf 1204359) (lf 1204359)) (node (lf 33538661834773) (lf 1098999263142838328) (lf 33538661834773) (lf 33538661834773)) (lf 1621357445551800420) (lf 3408225)) (node (node (lf 3422773267) (lf 127550328864776) (lf 3422773267) (lf 3422773267)) (lf 94905178124558541550665770) (lf 136905641320629) (lf 89620667007004)) (node (node (lf 12550643867) (lf 9002758786880050085908) (lf 12550643867) (lf 12550643867)) (lf 1663117) (lf 139105067245757) (lf 85769423388688)) (node (node (lf 10773348923200854310916) (lf 8707709969688055742500) (lf 10773348923200854310916) (lf 10773348923200854310916)) (lf 68725987057693) (lf 3522845) (lf 98966515908636))) (node (node (node (lf 4764803079) (lf 1098955282677489676) (lf 4764803079) (lf 4764803079)) (lf 93091568025198314593337364) (lf 15772246187) (lf 3195245)) (node (node (lf 86321931657363) (lf 738667310608580620) (lf 86321931657363) (lf 86321931657363)) (lf 33539064504349) (lf 16577880279) (lf 10939662380)) (node (node (lf 103914386186381) (lf 990873288056438804) (lf 103914386186381) (lf 103914386186381)) (lf 7583948817) (lf 2105595) (lf 117653515911184)) (node (node (lf 32438747504683) (lf 846767995316830246) (lf 32438747504683) (lf 32438747504683)) (lf 1843423) (lf 3522861) (lf 1008906378532012076))) (node (node (node (lf 9597722763) (lf 765702099425329160) (lf 9597722763) (lf 9597722763)) (lf 1098981675319459988) (lf 16040943823) (lf 3424633)) (node (node (lf 5838921751) (lf 8707628891700623392780) (lf 5838921751) (lf 5838921751)) (lf 16980091037) (lf 141303956283625) (lf 12483584058)) (node (node (lf 86441664369572614215221262) (lf 1098959680724205588) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (lf 1728661) (lf 2105597) (lf 917520)) (node (node (lf 59927477723173) (lf 1062942977796276266) (lf 59927477723173) (lf 59927477723173)) (lf 942187) (lf 3309881) (lf 15033172014))) (node (node (node (lf 10470137994) (lf 1098976173398310920) (lf 10470137994) (lf 10470137994)) (lf 135252212596886) (lf 16443662515) (lf 89620666875920)) (node (node (lf 48929945329673) (lf 9002902897670079692812) (lf 48929945329673) (lf 48929945329673)) (lf 126458200178887) (lf 16846315739) (lf 1135026963804553306)) (node (node (lf 15100813469) (lf 9002776810074652622884) (lf 15100813469) (lf 15100813469)) (lf 66526426882073) (lf 3195149) (lf 1116976278525018136)) (node (node (lf 102816619602099) (lf 9003001997752602951730) (lf 102816619602099) (lf 102816619602099)) (lf 7449944167) (lf 3244369) (lf 123157516910646)))) (node (node (node (node (lf 1335443) (lf 16912449648) (lf 1335443) (lf 1335443)) (node (lf 64324987412501) (lf 990895278289256508) (lf 64324987412501) (lf 64324987412501)) (lf 16712016103) (lf 3539297)) (node (node (lf 12013723795) (lf 6051198665889813790732) (lf 12013723795) (lf 12013723795)) (lf 138001394393267) (lf 16980549813) (lf 981874339434151964)) (node (node (lf 12550627467) (lf 765693306419363860) (lf 12550627467) (lf 12550627467)) (lf 129757137682572) (lf 141304224653501) (lf 100059182366736)) (node (node (lf 1368103) (lf 1062939679261392932) (lf 1368103) (lf 1368103)) (lf 16980353243) (lf 3522847) (lf 123155772080156))) (node (node (node (lf 11208417415) (lf 765688905285599240) (lf 11208417415) (lf 11208417415)) (lf 99517816152213) (lf 68727060930605) (lf 3342701)) (node (node (lf 99516339658901) (lf 9002749775282748817420) (lf 99516339658901) (lf 99516339658901)) (lf 68723570860061) (lf 16577650871) (lf 7516569635)) (node (node (lf 121508719730829) (lf 7305757411287486660628) (lf 121508719730829) (lf 121508719730829)) (lf 12470512451469747699730) (lf 2056431) (lf 12080021520)) (node (node (lf 102266058326154) (lf 9002812842170206535722) (lf 102266058326154) (lf 102266058326154)) (lf 1843297) (lf 3457327) (lf 917548))) (node (node (node (lf 11476787339) (lf 90165859352584) (lf 11476787339) (lf 11476787339)) (lf 31339772698647) (lf 7584211049) (lf 3219847)) (node (node (lf 12282175639) (lf 846753699786588172) (lf 12282175639) (lf 12282175639)) (lf 516143) (lf 140754200477928) (lf 1116994973108994106)) (node (node (lf 1269911) (lf 9003074038853966594068) (lf 1269911) (lf 1269911)) (lf 134155184259220) (lf 3162371) (lf 136347495825424)) (node (node (lf 11068532865973856059404) (lf 846774590507515954) (lf 11068532865973856059404) (lf 11068532865973856059404)) (lf 1892515) (lf 3440955) (lf 119854284357678))) (node (node (node (lf 13892706443) (lf 5906038792) (lf 13892706443) (lf 13892706443)) (lf 66524279136281) (lf 16846315699) (lf 102265520603152)) (node (node (lf 84628054252200188107210772) (lf 8707908114877520871436) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 1663051) (lf 16846119099) (lf 138549404860528)) (node (node (lf 1335331) (lf 8707664933691781955620) (lf 1335331) (lf 1335331)) (lf 51133398278219) (lf 3457297) (lf 10201464856)) (node (node (lf 102816619585683) (lf 990895278289027128) (lf 102816619585683) (lf 102816619585683)) (lf 6912794663) (lf 3342675) (lf 123157785346106))))) (node (node (node (node (node (lf 286725) (lf 13825343566) (lf 286725) (lf 286725)) (node (lf 8929061901273685835922) (lf 111056580591672) (lf 8929061901273685835922) (lf 8929061901273685835922)) (lf 16040911047) (lf 3359067)) (node (node (lf 2214731785) (lf 909830483788398600) (lf 2214731785) (lf 2214731785)) (lf 1405189058262892568) (lf 68727597867061) (lf 138549404860432)) (node (node (lf 10738671766) (lf 738671706507608084) (lf 10738671766) (lf 10738671766)) (lf 15772278987) (lf 68727329235005) (lf 10200743952)) (node (node (lf 1351843) (lf 1098968476816965668) (lf 1351843) (lf 1351843)) (lf 9224371956933029675162) (lf 3375385) (lf 1008889886931681304))) (node (node (node (lf 1409392645) (lf 1117012562409291866) (lf 1409392645) (lf 1409392645)) (node (lf 64325255864357) (lf 8707854098070271393852) (lf 64325255864357) (lf 64325255864357)) (lf 7181262891) (lf 3178857)) (node (node (lf 29138736029715) (lf 9002677717688710758412) (lf 29138736029715) (lf 29138736029715)) (lf 846779546229620890) (lf 7986896951) (lf 98966985670700)) (node (node (lf 51129237020685) (lf 8707664924895688933396) (lf 51129237020685) (lf 51129237020685)) (lf 1071978770998051014) (lf 9445872513899808129212) (lf 123151745122320)) (node (node (lf 12282290311) (lf 765703199876530214) (lf 12282290311) (lf 12282290311)) (lf 16980386013) (lf 3309861) (lf 1116978477548830748))) (node (node (node (lf 1188963496369373188) (lf 738671705165299720) (lf 1188963496369373188) (lf 1188963496369373188)) (lf 134702859460757) (lf 13429788191944845590572) (lf 3178869)) (node (node (lf 1237015) (lf 6567806579146423091212) (lf 1237015) (lf 1237015)) (lf 12685107381) (lf 66528305946681) (lf 1008905283517022260)) (node (node (lf 8117414155484147122316) (lf 8560136008302017871892) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 14698569875) (lf 8658067569) (lf 12482723856)) (node (node (lf 33538124898341) (lf 846770194340085802) (lf 33538124898341) (lf 33538124898341)) (lf 1153045214564941984) (lf 3424567) (lf 1008926169741606956))) (node (node (node (lf 24740957921293) (lf 91265370996744) (lf 24740957921293) (lf 24740957921293)) (lf 93696104730989123407855638) (lf 7852679251) (lf 3539325)) (node (node (lf 14429642887) (lf 1098955282677432332) (lf 14429642887) (lf 14429642887)) (lf 581699) (lf 8255332411) (lf 917571)) (node (node (lf 2214830097) (lf 765702100364902436) (lf 2214830097) (lf 2214830097)) (lf 1108007568553951430) (lf 3178761) (lf 9150287705672744402968)) (node (node (lf 32439284441139) (lf 846774592386596914) (lf 32439284441139) (lf 32439284441139)) (lf 7315726437) (lf 3547567) (lf 102266661453876)))) (node (node (node (node (lf 155659) (lf 123159932829786) (lf 155659) (lf 155659)) (node (lf 31339638579221) (lf 129749620555832) (lf 31339638579221) (lf 31339638579221)) (lf 15503777959) (lf 3342685)) (node (node (lf 3422724115) (lf 1044938474622779400) (lf 3422724115) (lf 3422724115)) (lf 67623924949035) (lf 13724936101522781798452) (lf 837759151089598488)) (node (node (lf 6107144219) (lf 9002749779680795328532) (lf 6107144219) (lf 6107144219)) (lf 1053962173398212746) (lf 114852675792889672121417788) (lf 85764859985936)) (node (node (lf 1351717) (lf 846766895805202468) (lf 1351717) (lf 1351717)) (lf 68725987057755) (lf 3391773) (lf 1008892084880769052))) (node (node (node (lf 1006706695) (lf 1135043453861691504) (lf 1006706695) (lf 1006706695)) (node (lf 64325524299797) (lf 1062977062656868440) (lf 64325524299797) (lf 64325524299797)) (lf 16040943819) (lf 3309929)) (node (node (lf 10182836929063844724740) (lf 738667308461096972) (lf 10182836929063844724740) (lf 10182836929063844724740)) (lf 1126002723126591642) (lf 16712130791) (lf 117658683621420)) (node (node (lf 85837127663781805736280084) (lf 909808493555810324) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 8781650092016033906830) (lf 1007727) (lf 102258474074128)) (node (node (lf 1908901) (lf 801731996895559718) (lf 1908901) (lf 1908901)) (lf 778331) (lf 3162411) (lf 12080021548))) (node (node (node (lf 2885787659) (lf 990873288056143880) (lf 2885787659) (lf 2885787659)) (lf 1098981675319574676) (lf 7584210991) (lf 3342709)) (node (node (lf 3691175955) (lf 765688908372852748) (lf 3691175955) (lf 3691175955)) (lf 139100906021045) (lf 113643749955258445950943288) (lf 100066497790006)) (node (node (lf 778267) (lf 9002920916466635718676) (lf 778267) (lf 778267)) (lf 16443482323) (lf 8657969249) (lf 14362001424)) (node (node (lf 59927477723179) (lf 9002857878166480322602) (lf 59927477723179) (lf 59927477723179)) (lf 876645) (lf 3178809) (lf 1135043453861691436))) (node (node (node (lf 9887652997285959254020) (lf 97860293378056) (lf 9887652997285959254020) (lf 9887652997285959254020)) (lf 135801968320663) (lf 16577896691) (lf 3506559)) (node (node (lf 31337759301641) (lf 8707709956493916209164) (lf 31337759301641) (lf 31337759301641)) (lf 12027736546106338197510) (lf 16980599019) (lf 1008926174237950042)) (node (node (lf 6509830161) (lf 8117333094534983532580) (lf 6509830161) (lf 6509830161)) (lf 9076798001593970114710) (lf 3293449) (lf 963853888912719896)) (node (node (lf 92487031319406406334308386) (lf 9002920932959310135346) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (lf 7315693605) (lf 3162443) (lf 138550545711156)))) (node (node (node (node (lf 1335431) (lf 136354475212896) (lf 1335431) (lf 1335431)) (node (lf 64325524299827) (lf 1062977062656868408) (lf 64325524299827) (lf 64325524299827)) (lf 1621361843598311524) (lf 3440993)) (node (node (lf 10134659219) (lf 129749620555784) (lf 10134659219) (lf 10134659219)) (lf 94905178124558541550665754) (lf 16980549875) (lf 810737553593761820)) (node (node (lf 14698127515) (lf 6567806583544469602324) (lf 14698127515) (lf 14698127515)) (lf 1941725) (lf 139105067180221) (lf 1134992876326060048)) (node (node (lf 10773348927598900822020) (lf 9002857874867945439268) (lf 10773348927598900822020) (lf 10773348927598900822020)) (lf 1567320846489067548) (lf 3359007) (lf 8264961085922410414108))) (node (node (node (lf 4765048839) (lf 990873288056496148) (lf 4765048839) (lf 4765048839)) (lf 103915996995749) (lf 9224444023324234301610) (lf 3244397)) (node (node (lf 10268876947) (lf 8117306059743079727116) (lf 10268876947) (lf 10268876947)) (lf 68723570860085) (lf 16577880247) (lf 136350381572140)) (node (node (lf 88521223348365) (lf 1044916484390191124) (lf 88521223348365) (lf 88521223348365)) (lf 7584096273) (lf 2105591) (lf 119852807602192)) (node (node (lf 58827831894059) (lf 8560136018197622521894) (lf 58827831894059) (lf 58827831894059)) (lf 1827035) (lf 3359023) (lf 12482723884))) (node (node (node (lf 10403029131) (lf 801730896981164040) (lf 10403029131) (lf 10403029131)) (lf 1499191) (lf 16040911055) (lf 3449251)) (node (node (lf 84023517546404981246148614) (lf 9002776796880513089548) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (lf 1135011022429913244) (lf 1153058410315284712) (lf 981886984287633466)) (node (node (lf 1319067) (lf 8707854076080038838292) (lf 1319067) (lf 1319067)) (lf 2007261) (lf 17249018081) (lf 16643981328)) (node (node (lf 59926403915789) (lf 1098971775352111146) (lf 59926403915789) (lf 59926403915789)) (lf 106994141370981130044981282) (lf 3326265) (lf 917550))) (node (node (node (lf 1171471) (lf 103358120001544) (lf 1171471) (lf 1171471)) (lf 135252212498582) (lf 16577880275) (lf 10939105296)) (node (node (lf 48932092846101) (lf 1062926485121859596) (lf 48932092846101) (lf 48932092846101)) (lf 126457663250566) (lf 16846315707) (lf 123156241973344)) (node (node (lf 1319065) (lf 801730897383931940) (lf 1319065) (lf 1319065)) (lf 66526963769369) (lf 3244301) (lf 83570400280600)) (node (node (lf 100617462112403) (lf 9003056040948131495986) (lf 100617462112403) (lf 100617462112403)) (lf 7986815079) (lf 3162451) (lf 12214730806)))) (node (node (node (node (lf 89070240874630) (lf 1117010363386036310) (lf 89070240874630) (lf 89070240874630)) (node (lf 33538930286629) (lf 1044938474623008828) (lf 33538930286629) (lf 33538930286629)) (lf 16644907238) (lf 3162467)) (node (node (lf 12013756563) (lf 6272559594774731063308) (lf 12013756563) (lf 12013756563)) (lf 103916399583387) (lf 1135043461982863540) (lf 1008895937198424092)) (node (node (lf 14698111115) (lf 8707628896098669903892) (lf 14698111115) (lf 14698111115)) (lf 1695823) (lf 139104664527037) (lf 102258474057744)) (node (node (lf 56628540203047) (lf 1098968476817227812) (lf 56628540203047) (lf 56628540203047)) (lf 14832853149) (lf 3178789) (lf 10469900316))) (node (node (node (lf 13355901063) (lf 76969572139016) (lf 13355901063) (lf 13355901063)) (lf 134702322573477) (lf 68726792429613) (lf 3285391)) (node (node (lf 10537345173) (lf 6272640659568023879692) (lf 10537345173) (lf 10537345173)) (lf 33538661785629) (lf 9150697582724241866934) (lf 7516741678)) (node (node (lf 6936696433977169445004) (lf 7453331363877431509012) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 12470512453668770955282) (lf 2023663) (lf 1116991671687872528)) (node (node (lf 128655344099490) (lf 846770192461004842) (lf 128655344099490) (lf 128655344099490)) (lf 6510321753) (lf 3506479) (lf 16643981356))) (node (node (node (lf 11476885643) (lf 1062939679260966920) (lf 11476885643) (lf 11476885643)) (lf 65424767508519) (lf 7584194665) (lf 3375485)) (node (node (lf 14429659287) (lf 76971719983116) (lf 14429659287) (lf 14429659287)) (lf 1548449) (lf 140754200461544) (lf 1135009371618508858)) (node (node (lf 1269903) (lf 6272640672762163413028) (lf 1269903) (lf 1269903)) (lf 48934106587207) (lf 3187075) (lf 138546787516432)) (node (node (lf 11142328850567594852390) (lf 97862440910898) (lf 11142328850567594852390) (lf 11142328850567594852390)) (lf 1990891) (lf 3473723) (lf 123152819290158))) (node (node (node (lf 13892706439) (lf 120952453529608) (lf 13892706439) (lf 13892706439)) (lf 66524279119897) (lf 16309182643) (lf 1335312)) (node (node (lf 87971199107220) (lf 9003056020057410568204) (lf 87971199107220) (lf 87971199107220)) (lf 12175328519692063694914) (lf 9298289549712696230074) (lf 1135043456478969976)) (node (node (lf 303139) (lf 9002812838871671652388) (lf 303139) (lf 303139)) (lf 104576584825608357357961242) (lf 3277077) (lf 136349643374616)) (node (node (lf 6863008549520194945170) (lf 1044938474622779448) (lf 6863008549520194945170) (lf 6863008549520194945170)) (lf 108203214782563847118569510) (lf 3424599) (lf 12483166266))))))
set_option maxRecDepth 524288 in
private def p16241 : Prog := (q (q (q (ReplayFast.packedGroup 6 0xf2c2cd81b903e212a4228859c8ccf163c2cc45958b2a199a561c11109d60a62560c8cf03ae275255fc15b02c2040255ec0dd04ed2ad620283269543103c17c4381821e0e4c271838094fb05d41d283c494f30c141c44a7187de075c5378a6194ea111a526c171017e05020a6c4e50a1e053432f85b703c119c6182866f824213f41c4466d950e04c2335c10d0261114e22981e28cd3058408346638782143c330c6250c29196e0aa862086a30d4452f465780e6007a328c5490c970e541e04645814211fc10241db8b66076a31fc50d07da143a314c02514f1186e1f68a708113059c04443a3876a0e8a0dfc189037d184616e8aa08b83109c2e042e785ce18a22f3c02b14c117960bf8a7c867b090c5264099831602620f6c18503d906460bf819083c30b740f041b9830606e2178c2e705e109a616d8268834b06040d241a38302068a0f1c2dd03c50c06174830084cb0b6c132429585b20a520efc2dd03bd065e0bf8196832705fc0c9419982fe06620f9c18503e507be0c281ee85d70bac19e42ef85ce0bba1c0c3af070116162f385848bc7179c2f145cd8bce17322dac5e70b69055630d81548b27186c2c940d78bca035a2d4c5e50b5115ee2f2857a8ae317942b8460d8c221832302c6110c0915e630885788bf718442fd45bd8c8a16f22ffc6570bfd189633186608bb7198c2ed45b38cc616ca2cec66b0b391576335855c8c0f19ac30345d98cd617622e2c66b0b89188e31f864a8c1718fc30546038c7e180a2e9c63f0ba5182632886088beb19442fa45f18ca217c22bbc6510aed166e32d859a8023196c00845f78cb617da299c6710a65188633785328c3f19b4299459d8cd214ca1ffc62507fd0f5e31083d68b37187c1eb45978c460f5a0aac59b02a916162ce81548abb165c0aa40d78b0a035a008c55d00210a4e16c8292852f0b6414b429985b20a621bfc3af06fd0d8e1d8836286070ba418142ff85d20bfa19fc2eb067d0f061d683c08893062c55a43b7876e112254bc427152d0d2e23f834a94df0fbc5374a63831a298a53fc2d914fd29ee1738a7a865f0eec19741bd831606f20e0c18b03812aee0c581be87070edc1c1432987760ca2193c3bb064d0cb61dd832c835306240d44a3f80ba28fa0ffc18d03fd080e0c6820286df0ee41b7436d87720db21b5c3b906d5081e0c68206840306341004205831a08120e2c18b03890d9e1dc836686d30ee41b4438b876e0e2a1c3c3b7070d0e161db838487130edc1c443c5876a0f121e1c3b507850f261da83c88387062c0e14a5f8772297a0a4c18d0291162632b85888b3316640aa4ab987b6127a2e3c6570b8d2ade01c8162956b01740e043c78b02193217dc041081e0bea1d1c3a3078d16562f38594956713cc1544ab181ba09c2557c6170cab195c32a4aad8a6e14ec2914aab94d205c40ae8142881b1034204854283e306140f84aa989e60aaa553c55505c92a960238aa38c5e15be308856e954301e40f14145822a05120e1c43500c2070a54fc545090e14320cdc187047e066a0ddc183009e06ea3b3c37506e6205a385c7670e16019c3ba4a9d8a7614d426e4a9b8a8e143254cc15d02012a5e0c1805303752a560ab815d020d160630885809527147c24f45838bca160a548c3d907b613fa2adc55b02f60b92293c5550a4d2a3e22782dd00f20782321c6610cc6190a546c3ed0a0a111a545ca4b0b3d13be27785510a852a262ad81088b83014c0dc43cb8cb61702084c3b502f60f2a082c10502b204221a5c0a10695099e16d82668b6f19ac2db4a878c2a163e331858e950b05dc541c0df020d13be27784ed07c9186630d86189503037426f4a7f89d6044414b414988fe02841014147828e055c0a44a7d87d6065a53dc3fd006e0bc253cc19514ef011432ec5a10ad319742b444df82ee041a26dc4df0a6e136a53ac6370b4529ce010808500d529c6281848e94df05fc01481d7033129b6211844294d705dc0814a6982e2040a31bc6510c6d299e2d381948ac7158c325848e94cb12f4074827494c711f427e820494c30fc4118819894bf12f4074836a94bb02c452dc5a50aff18fc2bf4a5980d60cd42214a5789a613542a1458b8b16186c32c444989e20e1a222c05900e90f3e22483cf08892956211844694a703ec263870a94a324ac122893a949b091411b8928948f0f4420a4007800e0014523409980b2070204bc099012e058a2d5c5c10cb6191a295ca4d0b5514a629485350a5528ee0c682411475291e23481f08bd7037407f432b87760caa2d6c5ad0c2217aa2d7ca470b5d17be32d85ee8bd30924521455f8abe17a2527c5e9149b196c3134a4b8cb616ba2ebc0df02c515962b285d68bf3158c2fc462987f20bba2b0c5610c5129262f78a478cb618ca522c65b0b55290e0c3819a94830fec20b457d8c8a15f2073c0e301ce007a070c0e501c2007a0a9c0db01b2007a0a6c153029a139414c850f0bb219ac32f408980ce022251fc189037928ee04d8475040528e60ac815d028906560bf8194946f28e451b8a3b132e08344f54a399472088c105821f12fd28f629a8115055528ee108822712f128de51b8a399472085c11689769473261c10989e4946f26044ee821b140528d601c803d02c520e651a88390042009444e4839946a211c0148838946b008c013802b1075) (q (ReplayFast.packedGroup 6 0x2b4428847b58f9609f43da4bb5950e0f022f6c5ed00892ece29c853f09ad2e865d088149763032c5cb466b82d20ae4335436389460d8a50ac5090a0a2852074c0e904ed2ebe0f3871e8f8b1f143ba4a678052299c58e40038052299c0014bad821e2b6c5744bab805606525d4c14b025d2d3611d8b4c826b015c09a4ba786e6202a5d2c121055d2cfe59f81a883470fec0d1852b8a5610525d1c121022e0b5a5d0c37710352e7e2c485c70caa2e5c07e821d09a12e762b3804496eb0ddc5ba4b9b894a032c32d476f8ee20dc43b747c586ee0dd43e147758eea1f2c1b987c4826b04d403a4b95853e07125c8c09b040528c604b80c4816313145184071827201b65b880c4800701c4001806c801f02c4007806e971b023c5c04b3f80260702246c3e9167d013e027848c96670f9c5994b25844a2c92519c16914652e0e2008b9496f305a45c64b5587222e0a59ec02916792d3e0158b78966b05fc5aa4b1587ce2cd257cc2dd162903960728b908c7f00945a745c185a22be21cfc39f0c7d060e0c185c08bcf05fc2f34ae3897a2b8a5ccc4010806150a5cbc4a504cd0e1e08b8386885f08941148860861f10bc1874b9588520f925c9c03b02c52e460d38276971f11e41024b8d87220f0211ac1e704691fc622a83e487330e643f84b8b80b207125c4c5390a7a148a5c3c17305c92e1624d84da9707043c0b48130970311a40f84b7f88ea127a52ec02b14ba065a5bec13908892dee2168b6e96f308940cb4a939526147c5bbc3df08992dd62a6866c96e70a6c403480386be0c844014b71803201d2590c02316411fbe1f582250fde002c5924b6f8a3e11325b6c13900e917b62b885ec8cbb0094019865c8827189c20947cd88be1f32246c1cd025601ba1ddc46709190ed61dd83b50e992dae00c80c496d300cc3144b19963206525b3c32116b12d9621681c496c7189c5994b61813608125afc42d08992d761228a4296b7133432a861e96b300dc1fe82ee96af108c1be82fe95430f6c101478988ea08123c2c01300e91e0e24e85248bf717ec3c48783072a1e123c4c39107261e223b4c20914851d961218a428a231524288476380822a82167c2cf155117ee3b187690ec902be2c085fb015e0dd41754b5583ae179a5a9c1c910d9299e2bc8a6694b301442118a58964f2c9c1024b51845a074c0cc4b4f87d60652035c05100d5068e1fd803303452d3614d820487f30fe401a82ee965f0fe459741bb884a07440dd4b4b87f62baa5a4c3f9082d2d1e1e981f0968b00cc07980429687109422382bd152d2d060198046967f13142464b3d83ae065259dc08516390b9e1fc803505cd2ce653a8442965f00d45974b3788be108c58dc443163618f259ac3f91667117c20a4b31808a2a8c20a4b2f86420bba596c02503292cae2bc8a72965314245874b2787be0712588cabb162206f22c5c58b01f92c9601580f30cb92c8e1ef849e964300d40798046963f00540d44b1d809e01aa2cbc597163716a40ca42e785ce011419a84149633154c20a4b17884e0c02584c3e9043a2c22178c2f107a60baa565c3eb1596179258ac3b300f60552584c46916112c4e207804103511fbe015822501e61fba588c3d9002606a2587c3ef033229d452a4a598b3e169c2d185ef0af218dc52c8300961b03ec0234b0b80a6109c1814b0989861232245c5a50c46122a1e3c0af078e1232583c47504012c16027806e900f01640de47ef815e296c2f247e786b613623cac40505f1167616c84e50b391d363ca874d100a0cd43a9474d866e0cc43a647958eaa201c199881488fb1e543f782bd0fcd11e623e84788a1f1394287419180560642581c53706d9040606f81008cbb011c32e81969603048427e838695db154424c84d88cc3152433043a382f20e8a0bdc17b07892b2616281b5159128ce1ca8130942f16a42cb425383ca120c129461d8b9a18720fbc0e1003e07dc13a466d82d2043c1c8866d07810e2e0b48aec84d309f406584a504d10d3e1a7838a901b203450b84c71465203626184cb14311d9e3bd876710111da61c787688ef32c0440683770ef12c061b883730efd2bfe25184d095fb0d041b34afb822a058a57cc173154d2b3e0e08455159d2bde3ab881b066e205a57ac23d14852bce1048ae5146d2bc60b982d5154d2bbe21681c0949b13ac5264aed821a13ac1c8829915b204c22e5c5cb04cd02de05b801e95d700cc0d24ae989c6143a573c1e714fd2b9604d81fe95c703a41b64661878219842864ae18b9a14ca0a6c1b5029929360da8a8f0bb60a6232bc11502850c2e1d5815d01b6036432b8a4c823f0c2c08f838895bf054c08344ab802a031206ac0d50956196a56ec15f06552b6e2ca81308ce30e6c3384ad98b2617822edc5db0b712b5e0af838895ab23ac042888c95a705d41e24ad18cc20f02567c43506551fc618283c50786055c29a83888e7f1fc439f47f38b1e04c23f8c7f3066e2a243f84113822602e40a1457b8af618f2566c4b50a8511e623c85429597105c2a9c5610b410e8e2a983a283730af40dc4ac9821a139414c4ac7885a2aea2ebc3b90bad2b160da829894f302fc082463f822e29e2254c553074e0f0a0dcc4e5021a0b641ca854902d20eb430986150bb2163c3128299052e04bc098850f0a1a18fc027842508d2023c22186331496) (ReplayFast.packedGroup 6 0x306625984d8982f261c4e281c911cd30560eb898e9827075c46f4c11896609ca5fcc115054d277e4ef821b14212c6e01283ef163528ce2a48a32979f09cc1388537172f05641724a6b83ea09cc138853b14d50ff629d853509b100de1fe8036959b0aec0a64213959a084a5bcc15705c905e60bc8bf88c2b05740ac8142876f1e24322809f076d163e08681690a9a0dc45bc86170c26185432a85d90b1e29fc097820f043a2bfa325c17305a2050a30ec16d0c96187459e4217842e08b41094217972e243c10b8904972f0854117897e885310a42158542956f0b0c55b4a2f844e087c511477989621de2248c49107c902c60588a2e96a3156426e4b3988d207ca393ca890e4d2c66258836a8c87190c231423588d2084411a45eb82ee17aa46aca1911aa239a586c033161910d62078a6503510186030843503812b761ed841e959b086c11682311249084e1098219045627aa109c94b042624a22d7c4b31579111e0e784470b5e2a5a098c10d057a04c21d6c559075911ee0de807d08f506861e5818108d2023c2cd801103422e021dcc3b915990f1e23c8206868f119c04883c68237046c1a3838495a30fc45a84a6b82ba0aaa533c4f30a4d23560e889c481570adc05548bb8ab22e1a3c3c1bd00ba2f3a26ec4b309b9170e20e83e48b0722ec0e388d48a230f7420f450b83b222ba267c3d9083d01be013812500dd116e1f78b3909790a561fd841484cb1094223423587f6096420b8627148a0f2c0d2800b03e108ce0428a668297166c3138b32819f152428840ab84f6079c25284e50a8a121c0a585c30ca6197c11a8233099e142c1f380ab0bba0a5c14a814f03962b4422d83f500562c62055c48709ca15140f3827b0296197c285850d071a129432984cf07ce170c11a8233005602942e38265167a2e5c1fd80c702a2033c568845b015605ec535878681570e5405585830829052e2e285d902952b6e1ca81690cc1124e24983e485eb101417a4821873a047a404c23f05551f1e56d850c87430e8423844f9904210f43e343b38f3a1dec05487ea861b13d41f2830d07110ec609084fd05550eb60bb82e486832a241d983ad100a2b7427c834107620eb440444f995ba0c1456e839b09f1155e29c84d88213155c0844add95120ebc1d6880e86df0c9c194853f02c20dba56bc327065214f456b44f987060e1429e8adc89eb13d427c83e496a70fc4283822d16a5303e200841f080a0cb2606c403096a0f92605c237148530260428196891b08a42464c07810a28d2602c05500b60caa601c4cb08350c0e2118302946b0084022447b978a070c19544778966150a17bc04105ed11c60bc83c486db28d40d442f7881e0bda0c8c4b906d9029e23d84770a85010e02180a7032111be238846f0a85114e0b382c500ce04c21a2c4f5068901ee03d8452895f12bc25683e486eb15646004363819a0dd41b14c0185a22e1a025c5510a45012644e821d11590006025800100912ffe2ab83c297fb102c2a14bfb9732107a5fcc55707911fa63f6873d066a1fa25fbcbf1064d1ab6356801e97eb0f642264bf3839e264a5f8c2f900760caa5d6c167058a019c5d64bb185a612741d485288167127429440ad816600140564b4580462d1222cc43108b107e625b81f8967b09f45d845e5804a179225ec3ef167903a625e80e8815f02440574b43839e2d0a3e2c24b0a3e09423bac81510220e443cf476f8eea1f143b74beb83ae259a4b4c54d078123be47788ab915625a24ecc9a113b223f2455c1d9039e0754455496992d222c40e588ca92d3075c4b44a7794ee2faa5f7cbef17d91166204845897df259c0e888ae97db261447281c9138525a60e881d912d120f65f6883c94ef29dc4b681d111692fb60e881d710a92fae4ea88f70392267258bc053162d2fa6474898f0392271a3c1c2d30f052f9e234848e96a7119c247483d907a072c41d49d983922762560c84516a6217a53bc1cb1581242e48580f31305065e0128a77032d2f960e38a2097c7075c5304be187de065a5efc869039621625eec8ed03ae264a477c8ef139a07244ca4bdb8312061c0d84bbd81ea24aa533c1c914cd2aa65598bbd15512f363dd83770ed90dfe271810f07260dfa031c15d02c2018c0a94ad185b2129413d81e70a6617342f1814b972e052c14b4037806e0692325c54506ee192a55bc27f06ee2b422c1c5830c6117262de85c88b2b0b0c2ca49dd9256277410c89808a8315045e68ab703512f6606e8bcc978f07d45e382aa97af0adc3cc450f872a143a5eac47504052ed629e853f06922ed25e6c03d17991de61a1836a83ef03940fb4003824e000a3b3c7790ecd2f3629e85410a722f325e9c05700aa058a5e8c43103812f3e02f8162979b10340d44bcb90360dc44054bc983ca29fa5e3c15d04e92ed624b84808b2b138c1c9810f0b2914b6243854d0a5928ce1ca8bb514652f162188aba973f032c2528b9e978703040824bc187b60f7c22c4595825e165454f4bbf894a162a5dec11d03812b462a480a9072a2b425ddc15d055d0d161a2830507052ea6214844c95a305941e086170c2a16242c78ba901f914b629683c08803100420f47f188ae1fc2312c6b707c907e60fc82748a5b185c30a86550c4a13442968a9e8a1f2b442874bb98bb22b222c5c58b09a12ede14d8aba8a23))) (q (q (ReplayFast.packedGroup 6 0x1b4431281db83ce06d44dd822712c9005e34080170822136a00bc2a90cfe0824129801b002e1ba416a8075029e094c16a867b074604120a7c67f0d02094c15886bb036a1bbc54789bb087216e411381da802f1aec2278547002e19042db8a8f036a1aa40f3814e802f151c35d844f003a005c00d8463087a1ab20a7c4e504a60ac435d85b70bb2184414b825f029e1672154c6990552035636686bb0cfe01e4340825305ba1adc35a86ab0dd60b8422782c905960ebc34a86b902ce043c2a384e301aa1abc1d3c4b109b10aa612982e10552309436a42a98d9a19fc129801b07c201d4377844d05961b7436d868f074e0aa2377c18d030e062c3778227042222b44afc96503a225f2377c681030e26ec37781c9119707444d146ef8d0206344e688da8d331b3433f868104a6006c1f083a5119626ac37782c905961a6403a844d1201232e33f818d030e089c1088229120a26a445686a90d33094c03382c90d311b3633f82530d7606340c3818b12be09ec13f82e113561b342438227042208a44b28905036a26a452488cb115a019c34c46cd92be09ec13f89ab04a60b8434086bb030e006c1f0818b137606d452486ef0d9a30941658075089a28cc5604a49831a06240c58273156209c429d8bbb0d1d28ce340895f137609fc13d82530d7606341f08189135606d4519844d05961b34558868e9467257c13d827f13561a044dd867f031a061c04289cd12fe072c4fc49cd8d02061c107820d121e26a445e49bb831a061c0c589bd041a25d24d5c18d03121aa4558868a92bf257c35a8a89186d26a6129801b16d9257e3408253031a061c00d818b12be27944c38c17043201d409c893a92bf1aec34082530dca06d4170818700360f8424388bf119601d4457869f187a0b2c22648cb84a6309416a86de917f1a043728253031a006c0e4821b046223645b68c2c8dcb06340c3818b1372259c10d89c48dc322fc35a46818dc2042434046e18412094c1f1849f0dc21a0634086e48dc314840bd46818cfe0cdc370433391961a0419946ed831a061c4878929041a24ea199c6ed06662a2437b48cb8d0a1a065448680918709945248b0a8dd71aac09086b08d031bac34048bf836a1b6a01fc03f172522a61c98bac8f0715543c144b5932e08744bc441b80fe007a20cc36715c612d410143cd88360f3420c4407880e2ff237fc2c1153d012602488bc8dfb140c1e746f98396075c45f46ef84a61b3436782cb0ddd1bd645481d112bd1bbe21e86d28d4726ac0e488c28d3f061c0c58bee8a1f05a4287469d82d228ca10bc2b1042d10d602084348d2700a4568469187d62d3a1a2c39b0689143e2a4850e8a8309ec5cf440988121502344c6bb0d8606d4353464382222932154c3370db1094e1548af104a50e8e00e83a301890aa62ad867b055206340c5825315661aec0da86d9031a062c1298ab30d7606d432142a9855219ee33b86758d660cdc35a42a9831a062c1298ab305521b640c6818b04a62acc321c67d066e1b6a154c01b00ea0aa434f8675066e1a82154c18d0312062c15c89a91376232c03382a90cf609640f38c350cf1151632183950a89190e34e838f0d3d15161c986ee874b1b3415386dc84c7098c0aa42b7874a050a159c5470c850a9e0c681891821094e35d818d07c2062c1548253054e1b3c1598bf90d9a1134354843d057606d44e642b384a60a9c1548699030e006c1f0818b089a01d435482c511dd0a9e129818d030e156c15386a31836092c12680a509060acc34286910df61bdc0b580cb04fa0ddc2a28bbe8567061c0c682a704961a8c0618c1b0ab6094c00d83e10316113403a8c3711de0b1453b868918750a9e15382b70d910a9e1f1818d003a061c00d83e1031628dc24f8559075a2e1c17280c502ae0a9c2268075056623bc4ee82790d150ade2ad8679066e1b1a129c68705521b4c57483e3031a061c37e82531836127c51b86ca855306340c48bce84a71a4c0b58ae90dfe1aec03c82a90dbe094c35c42a98a961aec22782dd031a062c09082a9054e1bd4270810b075e2e6a129c69315d21bfc13e816b0a961aec0c381b5151e16ec2e38b3d03ce1b2c129855b056e1be2574c18d003a06240c58559075a1a8c5c382e518221a4c36586a5018a055c36980a9054e09e4159892a8c87190c5744c3d8d36019c33e4c3b831a062c16282bb0db22fe434f4c1d82ee2a9a60dc18d030e3072351c18d030e306a344c68906ee1a8a15bc69306ee1bfa159c2b30d4e1b0c15d86ca85670acc15b82c10d550ace35c82b30dbd30e6486820f12f91a0e0c68189018e098413886a88d031a0434146eb866e0cd43754c378cee0cdc359468186621a0261ac18d030e0f840c5824d130226fc24e81cb089a2802616c18d030e248c10d890682430484616452d86ee14b25bcc53b0a6e0b1c5bc82aa84a7129406585890b8e195407e8b3d09a202941294c3385560a9c618c433013130be40c879d0726203a616c18d031613f41574c2b9306283c0e589c097bf2f7c4414c29838229da1d3c3a702f120f641e8ac0984f14f429244dd835a1372096c55d0b1a04b21e0c5490781199e03c866708a530961648b86984705dc610c55505960b922c7c2b50722163a5fcc2c917f1307e0d481b08caf0b3432b4a9982e22a6409f4c1d8182092a60dc49b0499) (ReplayFast.packedGroup 6 0x192e02e80808c87190c3258a2b098e287a325c4c50996288a321ca0313fe130c4fd4235898a0fa411a464180b230cc0de462581f603cc4a94611909a03dc445460181e6250a2efc877177a27ea2eec15f02b6050a26bc53b0a6a135a2edca03046224aa257c4af066516fe38982c50eb116f601983fb166116ae11489968b3b026c00f4581821e138c3e3448d926624c449a892d091a24ba27ac15314d10e0e27a8382801f009c2c08579001d165e04e80ea891b0c84246455d94ea1bf2246c803077e1234402454582121d321b4c0e706d1150e2168bb680d700a4035453189260b521ccc399040512d625a853111e607244e845318396075c46643cf8a120f3a223c425088d0d2e322866f069514be0ea84ef83a623da273c55909b112d6459899903a225aa08ec395071e1e6a08cc11d0232007a247c4d9095a080a246c3c507860564581421381ba058a0fac213096a24220c3c1f5058e061a244c03d0072058a242c3e9148111e6151816288ef13cc165852488df017c0b1446389ca0af456d442982e60454164813e876b0ed421480fb01ea241a214c85901ee211a1dac90b10b900fe1da803e880f0ed42034419876a10a2206c3b50f0d0f1e1da83c687c70ed45c743dd876a2fea1d7c3b517a5029e1da80a6874b0ed4237436d876a0db21d1c3b508ed0e7e1da8b9887330ed423c4379876a2bea1afc3b508190cce1da84ee85e30ed452b4097876a025a16bc3b50a85058e1da816285ab12bc26c42a9876a04cc51842a787a20c0214bc47516990a4e0128aca84e311a412c8b8d0b561232133c0251681098e00c81c484c3072c132425f8936136212ec35f14f5096e1f8821b17cd078624783d5151901ee53f85db00f506ee061864a829b00d40a641b787521264556418796f22f1c13a8535172d05f648081c913b5054622584ae829f0914404414d86be03d404883790c02157c2fb82f0824301f403f80b681ab10640718368802f005c12980d502421a1c16986788243035400b86bb05ba094c0c6801b0312062c03c81210d4e1b2c16582d50d121b0c34b8075021a059c033814d118e20c40aa88c9018e096c13886c08243094c16980d504a604840b3814e824303541298121058e1b7a090c0d50d72094c090810d029f0b4435241218d7606d403c814d06821aec16e818d03120554063812104e21b4a090c1890316048412d8261134d053635d81b504a60ac42df85e1025f07842978ac48243094c15886bb05ba06340c4818b052626942f0815504ba26e206ac0d50d0a19dc21e85470d76113c00b867904a60ac416382d10cfa053c0a640d5802e0ccc12982b10d76035416882c90d921a9c3618643066e1b141cc86c681ab005c19982530d76053c09082c701aa151c35a86a10db6059c0338ac915b204c206ac6bb01aa05441cc8675025e1a8436d86f700ce2b2456c866a825f094c15886bb089e10f419b814d0db1035635d807904a60ac416e83af09c605f435a86950d56113c0b3810f025e29fc06a85b70aba1a0c30840d584a60ac40c681870b1a0352097c253056206340c385e10bb2164c06ac65f025e2a6c05280d482fb1aec0be88a9021e10f422986db177216320bec25305621aec35086430d35054612982b10d761bc436b86b1089e10f40a641218a02094c36486a705ae1a5c2a3843d024222a4362414f803601d4280833307c20e340bd8545060a113418e40d589060942024c8af11ce086c46c4017802e1a0412986bb0092053c37286b501aa06d416586da829f012400b868104a61aec1708c250dc21b92024c14f002e1a04129818d030e0b840248c2505aa05444f28987037608644d486ec82a3005c0c6818702a226a4616821d046225da0a8c3e1089a1a0400b86e5029e1aec0c6818702fa062413186a90d5619cc35c81e7036e1214244897711b226bc4f1819f142e12f2024c2530d76113c0a780170cfe1a040c3801b00ea012406a82cb037605443558c3d117e22ba0a8c6e50d7606340c3817d031206d40db825f0d5219cc34a816f03ce04344bb88d9135e054401483f1033e139c2cb41bb831a061c0c589e5182e1aa40f386aa81ab006c03a8681002e1b941048253030e0f8422682d7051203544c38a1911ce06ec54584bc81ab082412982d705120f84226801b00ea053c00b826301aa1aa2024c01b00ea053c00b868107c2062c2a7854704be012422686b911aa098e45f869e8093006c03a86810412094c0c6818703160b2c35586d9187a305c45f83a30091097e372820904a61aec0c68187051206d416b86a90d66079c1d189e512ee076e118892282a31aec03c825305620b7414b85dd0bc2177c2f185c70b7a18440ed81510a62099a0edc2630a65053e12b80170d9a1a0435d83e3031a0f840c483dd03160a9c31286e504e609c40da853b02ba0abc1d240178d9a19fc199825305621aec1f1818d00360f840c483dd0316005c12b8c1104e609c437d853b02ba0abc1d286250c86053c379839f00e9005e366825300360f8400b82790d52076c1d282c9059601d422686ee83b7005c13c86a90d9e03b4340820904a61aec0c6818b036a053c4dd8071042208a448b40178d9a1a0435d818d030e062c154825f08c6005c35a81db0d9d118e35d818d030e062c34581db0d19097e35d83e3031a061c1f083dd0316)) (q (ReplayFast.packedGroup 6 0x28e0af80a2838310cc0e041459472051420648098c82045440347c186360c64294479988be16f20d2c3fb03491b561f78be3097914ee4cd845f133901060c48041003d0af60ec885a854b125c36a41b78f7e2d7a0a9c153054a1e8415d879882a70af43e04103836e2bb204fc53b0a6a027a05bc153016e040a3fdc3db083e307a3fcc76303611e5e3fd879707261fe2401c3eb07d20f9c4d146b983b222e234fc9d90d3e1ae44ec47a5824e0e5a151c163013b027415140a382c2028c20d47a38396235a073c0190686039a06acae301a9020602a80808da30d7c0d44685928e242448d884d11460fac119452d84fe14b233bcaf3045d0a8e02f82a28893057c3424431886211222cec18d0b3908760c58676834308740d0466785ba199a2abc51b0aad16061c985808553055c15446cb8d9623c2337cbd10da1047e33784f1023e2d92365c9cf0392265a356c6ad0f4a1ea41c787a28d8b08bc5c88a368bb7176c36586c490031fac0958129114102e605c801e8d5b1ab41ca839110511fd621684488f631ecc38d83370f611fae49589fd024e23723e3c41b06551c3e19b870e8f7f10b45548ac68da3098c16b46c9882206740d845db8d921b122d5c4c5090908be11782238f7e088c2d589088447088c110890e845f176c3688987045e241a3dfc225043e089c4a5406380c6041a3dbcb1303611e6e04e81fe87930c9c194853907910be6195832908ae0be223fc47f01421e322d6c5ad0fd91e3620d87878fe20caa090c12106591a2e20d832c8917007c20d868a8327122c0c943c982b60f22289c5130a320f72356c6ad105911f63b18a5f16250ad623e82b517ae1e8215ac2c3056a2002310c44f0c41106e03e841a8e7b14e461343c7813a0f1a2d6c73d066e1faa1c3ca63070d0ee629b83b8806f16b401b43b98a7614fc1dc4203813a080a152c2b9058a2002131c433054a098c1e346f780660fec37b4779899623fa237c121157d017602e846e8e271124339430b817e0c2c07f46fd875e01d237dc01501020272358c32b0db201fc17c4507942a28642838a12857b1e3415e87b68b2f1adc35843c182de0f0228ec0550a3911e62cb84788d83201c1668a428d5b0e4c411450b8a161ab436046f7954a1052053c19107ca303405346f3910a08c442546f18de2089c10888568de321d410688608abb0fbc2ae81948ddf058458c403b85f20bd401d830706551b7e5f882f48dbb1b7c36e46e585c21a3416b466982b619a2025c3fd009506e60dc86508d5f117c1e644bb89761abc0ea81cb138d12ee372899c84e712ec13946ed917a232c4ba46ad839e07544b346a5886210cc178450b8d5a26121d8c50b07621a944c246eb8efa10f43c046a185c20b7c3468b11178a28fc16b826f0ce5081e04e82068a170ec4350850a8dd310f42a388a88cfb19f447346e592da073c4c746e190fe140c44146df945e263c111899e8bb7176c4c046dd930627ec1168a10876323744c081d714010526580814907611b6e04d835c8db31fc419346d783a623f22c1cbdd145114be36b82f889df13bc2c1852e801f049c007458383b2305210bc8ab0b0507d610b81f48daf2a4420346d382ba1b4a21bc53f086d19ee1028bc107c5027e20c85130899027604f809d02c50e965e083a48927124c5d945258aa21492151c2a30cf5120629f853d09021fc236ac7f106591b4e0ac813e84e308a4138426187de0982328c1690ca111de2aa847681c7038c3bc466782ce199a22dc1d708b51b46115822d127516560b28594814f029c1b546cf88ea0aaa340c6811031039e073836a87730ee416b450f857a143a366cbcd0f7d0476617811d0f420e4440946cb916e07344b746c983a6071c46846c793f6260c0e988de8d8b272447581c913211b0e5f486c3119e071c45a46c3839a074c4b646638a92198a067c395019d1ad635a81d50d6a072c4e546b18d62217a295c3fb0a562d2a358c6b110d91b064df898103962802351c6a312c51ae60e581d711a51ade35b8855039e216a35bc1cb03aa21aa35acbf312e11ace11d8b7e8b0723bc2c181cd03a625ca297c8b50a5e23a2358c1c711211abe5f289d48d5b270c0e38a008d570d6418e46a988662aea277ca2109de2672353c83f10b2075c44146a583a62392350c1d503ae237234fc8b903a225c234dcbed0d3607445f5469b915e072c46444bf941e304c4c140df81be12fa075c4b101d51a6607d88488cff017c5ca45c38cfe1d4a0e2c05f0389155e28a83dc8a3b016c1974517883e2fd428e851707b913ee29f855689ef13dc27d85c286672e241994191880a064221bc53b086d19ce339840c8d2f1064226468d88661a3221bc437097513f627e8ba48d2b0f842264675802619d227fc38509fd165605485948d1f2c4c53287628d1b0a8455d468b86120caa296c16d0a591a063fe87f50d021faa01fc03f05f11a261af836c8d0f2c7c101468582b611241ec836c8d07261c4bb821d120d19e64c28679127103560a480d4897310ac27b83e487730ee425c83e48cff19fc39e46818156205a33fc7130eb21c1c55b87568c4b189442880f7112d02c640680b08cfb237c26188e2897712ec25b83e48cf707141ef82068cf308644f14677885a0f9233ac01901d519ce14f81628cd7145c28e82d68c231844300c0fb0c01) (ReplayFast.packedGroup 6 0x41426d84cb01f61e2a0f4c06b010a214a0f1c3eb08be291c22d41df841a000a0e6c0850c510716271838f0cc505060af815b028106de2f7855f006a0c8415382ee8367290c2f4823d036601d400b835515121d342408c048367030c5214189856a047450e41858a0e280c4fe85031401060e1a688b6827f2e2c0e2813e82ff005c56f4145864e10c4194410b82ba19ca07cc885043621ba076c02903922c7205ec22f0e7d02b61ad824c812b113c21e8acc80bb19d402e40318ab23062017c3b906cd00b63ab874f06e21d4a00fc1250e1d00362f2859f0abe169c2b783eb004a16842b082e70b4a174c1e584110682000c364800d07e60f4c1fa83f7003e01140238085010e020c0d8883511ea239c58980ef04ae0a0c0f781f109920a2404a8ac70cb60a3c46b401f801600b40f881f304ae0a240d48ac7135a0724462400d815a1b242f2859f0abe169c2b783eb004a16842b082e707960d0421c80030526105400f846108ba02f435d819700020034005802f006203b416c8289158e05140f8846508d611b430f85330bfe178c1b180f90392274c4d68ac30532103c21a87d902160c5c18682fa81f316d416c81dd051a305c07c8584828b0b640c281e904d212942cd85cd09d214ca076c1ed03e60b6c13484a508da2b82056c2b103a6071c0db88d6803f000c364801f015a083460b40ad87d6000c2f282930b4e16842b78561082a117405e8001015a06d44e280fb13ad02f620880850cf902b62f285a70ade167c1e583eb032e0004005802f03da078c2e48268803f1b2400f83eb0822000c0d98ac7051201ec2f282930b3e169c2d083cb0ade158420a845d03be16ec2dc85c70b6607740428a350002002c13481ec80f72bbc563842d0006082410682190362060c49d401f836e1b2a001c003015a007c0d84003800601ec4f64003800627cc43a80ad12fe009400f89b113ca2c342b3855f04ba0d544f8407b80060d6403d89f313ea0efc43a80bd01f6279205ec17b0ef501ee00189f306b227d41df8875080a007c4d880ad12fe03b4133856d0c060dec260841e800724a403d800310ea007c4d88033015a25fc4f78405028a236c18d89f907de02f20a2c01f136200cc056897f010a010c0eb81c903a627e44de89eb031610b45af851709f612ba001c875125202b44bf831506260c4446d89f913ea02141f781d7000502f659289e480870ba4015817f00a201ac2b985750af200442b485a7008501ee4f680ad12fe24a400f89b113ca21d4079822504ce19742b383ef0abe27e45b3831313dd007e43a801f125206b44fb80ad12fe1fbc4f2401f817a007c46d814500f602b44bf81d313d607244de81d713f210b4577818385420a7c16482df05c22dac38980dd0d11051643a89e5030602b44bf81ad13ee18fc2d3856f0289060e00f879711b502f643a80ad049a08240d689f7015a25fc2f285a70af2007c46d82c700f61a844de80ad12fe00a459d407b815a25fc0eb81c913f22b1c4de401f815a01ec126801f10ea06b44fb80ad12fe01ec05e81830bca16842b085a50ba6169c2b7859f0abe00941f5806d12520b9c4f68b1313ca095c07982808307082403681f4817b02b403d8a37024602b44bf807b13d602f40998641137a071c126855b0f6102f643a81ad13ee24a40c180f313c9007e03d81ad13ee02b4076801f125207d405e812310ea060e056897f0f22179205ec07b015a007c0fa89eb035a27dc4bf88750bca168c31b831b063211144fc89f5137a1424130401f80f627ac0d689f7015a25fc00f8075088a016c4de89ef038e1c3c43a80ad12fe071c1f5863f0b3e168c52586371686073200fc0b513ee06240568171026602f42448c33003e015410989f309b619dc4f284cb0e7d02d605a8b7080f702b44bf807b030604e422289bd0396073618d89f8830707344f28875035a27dc056897f12521a442d3856f1642060a0e6c9e5035a27dc056897f10ea07344948691044a03cc2d385a50ade174c59089ed1626095c14041cd815a25fc03882090bca167c2f7831506b20d544f789f513e22db418d837d009a0c0c4fc407b815a25fc0d689f710ea18fc2d3856f00f624a44f28251044a03cc590876b030727b42f58b1280f706b44fb819d10ea04e415880ad12fe18fc2cf8a4b0bde01d4222805b137a27bc5858b17030601ec54b41458cfe0002056ca43035e27dc43a80ad13f20b3c46d802107ce0734127835902890cf60428798828b236c4f581d913ea142409587790e1e26f40b98144839b073419e42cf859e073449442cf818611144de80ad13f20734494833d13d6073c4f581af13ee0d643e089f50a121f320e6c0ad13f2279443a802301e606bc0d589f713620fec019804715462cca056c0ad0636236a056c209059e26f43d981cd13d60cf443a89e501e606ac4d888130ada15fc18b89f5024e02b2409c08516891ece43a80850e4119fe07d89f2859f1ecc4f5842d0cfe2b1c167844c8f670ac40db4797810a21d23c8ca5b01591e3e13089188ef32c142bd82648d5b1ecc19b871a8bf717ec356837704fa1e5a33ec67d0ef223e2075c3a301d50a461488a8e8e1f1e44544870f0f1d1fe644f88a5039622720c9c3f103251ed63da87708f2b1e543fc414985920522257c4af083d1eee014819488671ef439083370f75)))) (q (q (q (ReplayFast.packedGroup 6 0x13c4508315125e108c18c8935126e017c483845f109606c40f78b1b12320754403892b053603b458a868f125903b61f3845f0c4e18ac2af82ff165e0c7c17b892c80bf24dc49c83e708be013c45081ab1486244414a862b0c6e0c5418c892f126a108c22085030a122942027c84b00be24e4027890703ae0022027c04f061d017e0278937010a0c4c4978051035e241c01081ad122200cc51a856b0aee03b4034891916be047c18b84a90ea224d41c88752809f013c48383eb082206c419c8939046624645638b5f06260c5c165847700be076a027c0850356244402782a91265013e0d58911010a00cc51a856b0aee0ce449c8a43004201940068a5106ae2d7449a8125009e01a448c804d15dd0ce6042802108be078c1f389070b7a06ac488430f835e24da17fc4230bea17c431b833905fe0e3c22042fb853604b20a1c173028507be21381cb03dd097e12f823b0de5097e42c842f108d04be544874c801302141f787bb0c52169c0048b2a821b04340da812e83771fcc0dd422d89ee2a72002c22d07e2119c5a9837d0c8e193c2fb85a9000a0cfa040c5390a7e097a01cc03901010bc6422883b03aa2102055c0ab0e3909be2d283d50ac508ee11282fa840309bc0b1403d807200f20c6cbc507c600640de41498a3e11d411d82cb040206340a4826d06822d740d8418d8a420bc423a823b059608140c687f1076e0064187831c868311d411d82cb040a006429083b705e206341a087f1061e148418e434188ea08ec16582010a2a146c1d1855685e30b2c23a823b15e22dc410240ef868203ba16dc3410ccd07961a08b5a83770d042cc4155868205520a4c51b0a2a0b5a08bc44b080a12ba07ec4d70a4902ae2a6870106ee05b4065827d094a079430b8969071a02ac3968af10e1e0e4439284f10f061c6c05480fd0b16161c24185c508ee2ebc59e40ab92d20e3412b8651071e1c3c392811703761c6c0a480ab0e3d07961a084a504fa032c2a6837702da16242e386550a8203f459e84d10e3602940f28483049e0b4c16882c70e5a1c3c38f87290e321944272861905b50a665c1841f05320f92151cb6f07c207cc267429988560bc206fcabb053210341ec83df01ba037a0d3c0bf153100f601e81a70545096e281825a828704541648142806b0c8401a430d82ce160201ac3f9006a17b210dc3ef14c206520edc92d036e24ba0e8c7f903a2075c481412d8d0604b40068219000504b610d81da81df03bc079812c860702a404f414f822a053a17dc22700190bbe33d80190df50b9e3de80670f3d08862ac84dd0b5d01f603e80b8843b076454641f389aa134c20e841909221a5a0e6c771028b1dcc19b8700827f01840a2409f843a251c0d681cd062a24fc0f9821d128e0734484809f12920c6411081cb123601642228bd10c2a1774195874d0a8a05d4267813e8443073418c8945013e25242118913109a00cc0f98909004a0fbc0ca8b1b0b3e168c2f7863714aa140c006835312822d5c19a8628839b228c42681f3013e252448484bd0b4e15e404f894903e624240eb8a7300120fbc0e641e383c6154c25e41f383e6087604f894908be24ac42683e7128618042658c030c5e15bc3028001010a228c18c8945077e0dea0f9c1af128d027e426809f0636228a04fc09f121208844a38a430356244c019892b0042021402285670ae229143188b4b0b560964006823f1249027e110818f00ca1a143fa809f06262d7c18b873d151206fe195874c813f08840c780650d0a027c173893c813f027c5af81f30a32101c10e405f885a094c577840f037e017c1f284b90d9d0b9e18981b7127d0886110894306ae2514426831b114602141df8a890ea508860d78909001a0fc442681ad122600cc18d88a3045e302210fc21f0442265c0eb8a2c8443074c0ec89a2843f22f448081d511e1082e10f820b0442241216dc2dd0c410b3e262800c857b13145a441c7857a07540e3891e857b24340e78902856b106c19442a98066130c51a8aa309090a9e1b88968827f0de409f42a1911a0c44443406f83b2108c0288a8d0af601ba14fc3bf072d078628283ed03c10a2e145844685070ea41414299978a1b92147c83b057a217a0dbc035036d02be1f680af16690016002819881ab03541a540af8b4a188c2d3802b0462119c05783ba83e7147c0f9410b82be042a12ec53504b90a360af82a885070b2c53342818072192a134c7f10d6100ee202803a823f0e7408f4267831a11fa131c4050dbd097629e8262806f00dc5ac412590021fac4708125126907d652181b083e711d43df41f1836a0ae41c540958a8e02520f7c45f163507b63bd8707066e1df20f4c457064e101420781b0801b214c4aa81e912ba24ec07d800d121e2554082876d03ae1bac45384a906321dec1df895883d3214c4aa8105062e07a44ac8bff077e1dec07d893a801b06bc00641e9801a214c20f8405129a00d418d8313114e06dc4a7407b86fa230a006c85303da25740068313129d00364ad81f1121e003431f85a70af207bc0f488a6801b256c0f8890f03da25740f788a70392074c490894b085a2edc03d800c83e3256c0f788a71276008452181ab041224544aa84cb01f62c342b685d3050d06de0288021010a06dc5ce41ed92b6117c0f641ef92b607b422f831b12b907b64aa895b1276) (ReplayFast.packedGroup 6 0x1fc03e8140849b046c08e423585860c0a119cadd010e1b6210cc27f0041018e0bb8062841f1ba441141f383e6083c10c8bf5083e125414c42198546094a0f9c2a3041e07cc0c0420f8a26147c0f9c25303e5081e18a832682cf01b404f413182ce1944543813083df0e3c1e041eb89de2e2c25d41df8dda075c3d141858c22177a096c4b10936139a001c12d0006089c0c241bb8e121c343808705012a1c0a0dcc10f037504c61ca81b900ce04c20c4c37115fe2abc153404983be0124376821112bd057e0c48276816320340588020803f076400f400b8016104a08fc08f04b2047a0abc1df13bd02360468bdc80170844005414987d20af2085c1490d65039e0ab810a813b057c04e401d803a039a075c0eb05ad07a65e5881483c70824362409d82ae02720edc2fb045d074e1cc826d0539061610882291209000e0068003041e04b208dc0170e9a0c1408d83450f19012602481df030a22f20e4cbc9049d069607a804e834720f434d80f303a101ae3f881e900d50676178828f03ae074c44841978452089c486417180e605c40bf40f781ee065c008c0f50021065e07980f683132ac425b8b60830b084445641518aa2054416b410d8b6e1764086408b8042220c0c781d517be21dc0c28189109600ac5f085a70c1a01641f7831900ea21fc09183bf072e2974281808b011e221414b886e8313063c5ef888303aa2df443b418596e621bc10c8b7d009d05d60ba82b680ef01dc3cd418195ba127a0aec327056a026c240414f845e09542d6414b888a0164099859d0c81045e36c832908e611d405140bd84aa190c26d80bc81fb0c1c36c400b8796291412c8b810016069206cc09f13ba089410789788123160c04686d7134102360ea86b8805b05dc1728253005a14e42ad803f15bd00b60d3802c807f30143a6402d805a008406c817705ca14d42ad83ad183a04143348a95020e2a0406d803f0bd22bd40d781ab1446279c50f8235136900fe3fd803f055a081c046807500b60d6c18c824d07120622046c98f0042279c10686c3015a1eba01fc445007e06c4267844d012100fe1b68bf5012100b60bb8a831786156c1d68a81183a00b426f803f011900b60168681066e2f2a06cc55b183a03642ad843281b303642df83370f3a0b1440c40d9903a0b143cf409189de10ca046c17705ca14e429a855b02ba05841568061065e1d3201fca8502ee0b9429a85370ec62af426f815d01b20aac550803e800f03ec2638259050a173c2ea83cb0ade001c5864087880a107a035c32b0dde09a2034c51f002e2a9c0ad82a480a7014c553815b002e0ea403481f30a2501a600b873d022e0cb2029c55b0e9901361ad809e808b12043e34035893203f2010c87d002300840088a0d035e260c012831506360c640d68a07141e282c4d9842307de00d40ca8b1b0436167c28185ef14220d4c5048b57066a2da201ac021063600445068315035e30ac0c5805917a200d4222804394fa1d3201ac25b03b500860088a0d035a26cc01a80211306237c02183130012283a021c8df0042260c0428033006a281c03580430af2013c2d38b2d07e20d6c50840358042260c46f8011141a12fc0e486c713822dec0d68a111366150c1f88033010a277c0cb4021802206bc50640118042283c22f8011136606ac4c181e311be0c54503842303de2c6c4e081d500b227ec0de829b0d1e28145978a4f1629008618d88df010a008400889b30356260c1f58045138201845038721006a1b1c50285430d1d011611988de8023014c008804d0636283a008c6c900a60ba4019818111be00840428051008a159c2b580110aee01a40438a0b06b20d34048804e810f049c095804f0eca27ea029ca070626281c5078053062a237a026c4230099014e01083e7067901361fd8033166618bc2b7804d180e237a026c411033a06c41fd8b3314860f9c22f862b0c6e110421c804d0046013c1ac82490eca0612026c411033a06c41fd814b166618bc52183e708be18ac31b84410ade068c313852b087200cc0c085bd008e021c06581b3009e0234026805300ea270418c86c11862201c0a78184811b17bc25382e900220c040f5808d15f2172a0a5c2e907ce0fec0c0814a8123024450440f981f2216217bca91073d07460e887f9121a072448f40f790de03dc439429d85ae0a741f142f5805607541158b28855308e45c8429582b62a9a0efc22703bd098e097831503b6005c27d825b864e0cac13180e30835076e2008ab5083d0496133835c823f29141e58b4715d503b61a984fe80bf1be4351404f809e228402f8315125d017e08f893106a600340768935009e228418d89390a06017c00b8933077e049418f8321125a101417a841f06ca2ffc1998818824b047c4988353001a03b449a804f11420c6c49c850300be24cc1df81250be617bc3058633072e048c0d784450f1e241a092c04f114203b449a805f023e24cc1df831b127224c41a9800d0a06108c180804d024a192417e81af120e01d412d8a7d1246099c40241258c120e5c0918074823f03b449a804f1142017c08f800d12660efc1be833b05fa0c6c49c8125080a107c0818bff0936076c1c183851746094a0edc4f910490496076893512660efc17e848d07922b5c407411f81da0cec241835c81db013c18c88a080bf013c450831b1272)) (q (ReplayFast.packedGroup 6 0x10c408811105120b641048a89102a05b402387f715ce032c13c81e70bc2055403b89e0808f010c40883ab0f3e043c54488150eaa05bc1d4881d0a920e3437186e70e9a1ef417382c508a622a42c0869d0b1a16442c9843f0876181c2be838106fe0bf419d84670fae01e416d8089018e024c1b0804701e20bac40585fd0bf20dbc58c836b01ae0f5c176881b0942067c22884c307fd011e06980c901a2202c3be87f706a217aa021ca890736046a01bc01b0361009640a879f0d3a2072011c0370969002605f8aaa800f001c00c8994800f001c1ab8991000e006c00083e706b6027c004898d131e216c22f83bf029a262423e885b004600044c7804312c1001e4cb83ed001226344c7885b004a0004023831906b2001c41c809f010e03d4260822f068d011e4cb8439131e26442948503077e00ce5448818804b265c21c845f004a0d644c885290a062072012c411017900260048355013d00264c7885b014a03d41a98997069a264400480251161002600480bc804b10e41c68503024e14a40a387a08013006c4cb898f06321f044c883bf0a0620642388780800f216c4588311131206dc4c54001818a223c003800900021ad42228059063220240de807f028500064478009000e000402c8445014e0c640a181bc8003001c4c983ef111e00940ca85a30c6e169c2b7859f0012272c2f7888f13fe0c5450d8b1714da0cd405180008013001c4c988ed011a0022003c0330bd228ac57a89e9111e06ac4db8a43041227fc0038a1e8067223c0d589b71486082401988ed010a27fc04f8b450ace047c4f4823f1456287c08284db14a500ce2ad888f13fe06cc04f80f304a600cc03984f503d900ce44781ab136e00cc18a8a1b13fe06cc04f80f30046111402389cb0ace17bc58b831f025d029e05380c5803228a2053c9930132029c03f88090889029e210888f004a086c1ac8a250a060d6c51540a381f6287a03fc08d00b216742228137026612240d8407d82ee037a035c29b031901a609b80a6808703d437b401d859a29aa005c3fb0015006600b801d09521d34189844b003208cc0f9855105a9006600e84a906260c5c3a6801700321b640348327056a2ed41a486da8033005c00e84a908961d3418983170086125c2768783148600640fa826708f9010e1f287f108160cac3358294803b0c5c5fa8b771752010c18d8313002e2a243a6824d0f1a2fdc1958343003a290c23780bb014608dc0fd806b02a627f2035c15315aa223404f80f3037500761898ba917ea1d345fb8b77002e1e340718317008609342198b5f063600742ed835b021601aa021c31b0626005c5d48317008601f4195401d86262ddc18b8019003a04943a6401d802e026c3c6874c803301fc1ac8019062603642d68a7d07420f141e187e9095603140ad8537003a0be206cc07f06260d5400b83590176011406d407f862e01ac128801902f616b2035c01900d61f1425485ac80d70d4c1ab817b002e0c4c5bb80a30e99006600b807f0006082400c80d90a3e0d5c1a9831315262ddc03580db82f61d3203fc35b00fe0d541898a8903622f6c347815d0e9901fe06d835b146e0c4c1ad83590a2e13ec03f869504b604ba03fc01700fd036e00d8002816f036400cc20b009e08ac10a8976802b062c0bc801501b614fc29c87e70209005600b8019002a02da06dc0170e9a041c06d848a83170d6408241818ece00820b5c0c30c4903ae009801901d5017e351805f0de9053e32181850efd028e0518786822f0ec4265809081fb30e44c240ab844a0834493407f8aa201fa053c14b007a06c201dc01b0ab2156c12980a70fce0b5427d83a7095a094c01d80fd0e99029e00d855b035e053a02ec97b0422267a00dc05d0aaa2a2400d818b051e120c2088511035e133c20f85130aae0f7455384f30382056408b80a7032207ac05541178042142c366405d80ba006c0c5828f0a22133c20f81810806101454482e1058e0bdc57e8767022e008202ec01b03160d4c043825306d205ac267805c82d700840c5808700360d4c1298369051e2a243b340a783160a3c2678401014e1d9a00dca8902d6006400d818b08021a2c3a641cd89e220820b5c18b010d017608b81af03e605ac0d6818b051e2a243b3826d02160b7c139805d0cea0ebc53b4117835e07cc0b5818b051e07341ab8075062a2b4c3b3826d16da0b841688117074a127a0e6c18b035e07cc0b5828f15121d9c614416b9512062c1478483082202ae3b787bd039a069416e844f01561f2c3da87270f86152c13f816b00f2128c06687b103ca13340c386590ca61ee40aa85b7052102ae22782dd0a9e0cdc395872304fe02ac35684a3030e079438f84e109ca13ac396872505a60e7429341a58e320cdc3d6418b8936069414b81af03e60a3c544818b08660a9415141a583160a5c0f981a50c4a06bc1da849b151210cc2d681cb044a1a6448e42a5854a22ec0368216854b01c434d80fb10790a8e25d807114ed0a6641e8a7701f61a6a0c5c41d09aa062c3528530852f0a5c1de828f03d90a5e1478a890ef506960cc81a500410a3e1ad8104848309045bf426d8976026427742698976201c27741c78b2e142c07981c7013d06660d781f30332093e54484328333216404586a682a306bc42c414194ea066203fc4fb09b20ff40a88aac80fb) (ReplayFast.packedGroup 6 0x21e2028c0191106011c440845f07ce007c002802710fe1d946058b5d009e290c4378885041211a404786e10c36191c32483cb0c6e2ce4220828908460382023c1510032009c0cc88850dc2007c0028883031e011c41f80d701b20a6c0e18199008e20fc02880190d5501460c78019004e2214370888304be035a023c18f0032009c0cc88850dc2220c00f800516fa0c54027825f10f200ac0458b0e803f009c43f8019110621a400f885917be0fbc023883f00a2013c18a887900d2066444283550dc201ec43d40698032007c5ef80691105014600c801f17be220c028819900d3220422f87bc80a3007c42c802b014a006444183ef10d2009c442825f0dc201a2023c01f10b200644418869084a009c0238199110a1b8436a4047803e216400c888310d21094440845f08b5007e4348005003e1d94027401f800a009c00c801f0dc2014200fc005003e011c028cb5d1109011e00c8883084a0fb4220845f035e220200fc005004e21fc31d86390c1a188c01083bf0f4a20fc5218b5d04c608dc4428881161221ba002c02710fe0064441800b0a1202bc44283ed000a03bc00f804f10d204a40e782650c7618340374005815e221400c888300a221e4013887f0016216417a81d5009e00141aa887a803f009c077804f003e016422285dd159e011c40340ef80a2009c00c81b3063902be00c888300a221e4013887f00160c741ad804f05ea21640578869088a066c40440af8032220c013887f0016014443c835b009e0bd442c819911020f9c284828b039e111c03d886f051221ec11f80a10f1101460058315107e0144057888081c70d6c44240af8032220c0ec802710fe117c1e7863b0c1a04ac284806f853e0082028c02710fe20fc0958019110607642848199004222141df83970c1e182c30685a90c72193434981e10ed2216200fc00b0032220c01380a5107e051c00f402786ae0d6418c804f0032220c442883f004e02bc188887905d2108c028806f0016302c437801911060fb40d581af10c622040d083fb16c502be02788850032220c42c834d10f602bc01040e1838621e206fc54d0311036e15c810c81b31bc407c40d787de29bc1378a7081a71e740338752819b03340dc40d1905a20ac107875a819f0b8414e40cb890e2bda064c169019d031e19b875880bb017401040c5951216b202ec15700b902f622788190ffa151c56640b98faa0cdc39840b3981e1d32055c2cf009d00d634f84cb14ed005e00b80348153005c0fb4063802e018a053c0170459011600b80448147005c08c402f802e00ba04fc0170171024e00b868a811b005c2454089802e0482042c0170f19020e00b843680ff005c3f84077802e0382034c1cb02820982029c2c9147a3092026c679015603f2021c34f071100d622a84570925003e0f68af70b5a09fc0c0400b806a013443b800100a6010c438800f10b60f9c0348893098a06ac005886480d3014c00088771116132c1e686310aca010c438800f10b606ac4328259148617a410481850509014e01a800108be0132021c00f10b62bd4021800f1486216a021c035001e216c11f810509b6053a01ac00f035e216a007c04d0086006c44980531082075c1f784390052063c01a809f0bce08c42d38a59001e0a82029c0430036098a01ac043031e00d443b4047822a05d43a6404390ee063c00080470032224422f8061110e108c22d884106321114446880900d2010a023c047009b0064448404790d6063c35b8425008e00041f5845f088618f42d48bab0099011e00083eb10d6109422f818f0d6e110c31a856111261abc261888a8087027c112802b17c2169c3028001111606141df84cb06f5003e0ce800f108100d642d843911160d64446803506b60d544498889098e140c233819304c6067201ac2270036224a012c6ed03be05f200ac7bd002a01dc3cf804715122054021881100fe30743be875505ce020c059802500a61ffc01a82b916ea206a041c077002a01fc3aa82e7183a1df43de804315121dd43cf80470fda0afc054816711d501fe3de801500862a2403b87750f3e011c40e82c5010601fc01687550fda1df4173823500da23aa041c7bd00ee1e7c40e82c5151220542a48043102219b4173875480ff005403f802d0ef901fe544881517420dcc096880a804b127423b401580ee1d5417387bd15122054021881100ee1e7c03f8177002a207461087ff03e21f5a00ac0250fda010c40880770f3e0ac4544881516aa164c332807f02ee1dd427186ff002a206a012c07f02ee0ac4021881100ee1e7c0878a8905a603040128101002a07a203fc2b10086204403b879f021e2a2440a877d010601945ba881b00fe0b4c0968ba7004901fe0418043102201dc3cf82b115122054032877d0eaa043c0b48775008e1fb403880a9106e213c03f804e81071df43aa82b10086204403b879f021e2a2440a81690eea011c17388e11066210c03fc08301dd01de03b8af1103901de00b87bd02e60c2c54488150efa05b40218811071e138c0b980470eaa01dc3f680c306ea0b4432b8ba10ffe07bc15d86130cc2176424181c880ef1df45448815008620441c782c10a5a206c2ac8077184a1ffa03bca89102a1df40218811071e0b04296881b09c605cc088807700fe2b143eb407f871e138c2a485d90cbe1434241803080ef))) (q (q (ReplayFast.packedGroup 6 0x130420f84cf0802100c017803b0ece19a4059403b818a017436e809b019d00e61ac817b086500de04384c1002e0424219403184920312012c0c10189004600c802503a208a434d40038032000c008803080530b1c06240278186031200fcbb10189005e5448af7002e2bc400f8023835e002200fc559184a0dd406288bb02e62bc40348019000e009c01b801f0272008c0188bc50d5206f4075840c804722ec00c8375018a2bc403480070ab2309401b801f027604e40b98ae5013601ac322838705de095c07484b301ca017c297831f0045009e0628019044202fc00f8b070099005e57b8017035e002400c8102802f2bdc0138029082200ec1d480168063012434d40178562005405c844f0736005a00fc047130a007c50c4029800e06c2013caf7000e06c400c84110036012c01d8015056202e4227811b002f00cc0348015023a0acc40783370ea1003e11b80c480131d34013838d049a009c1c6801700d2006445d8173170e002429c811303da024c04682f3030205ac0074027802e01a400c802701560eac0f68a13113603cc52180c312ad009e0348033002a02e404a8029001a009c05e402980d2005c00c802906ae136c01f402980d2005400c8a2711f616fc19b80d2802f0b840348033002a290c60082c70172005c05e8095004f0cdc3a34017871a0932009c1b503ba036c2d840079512005c0138007003206ac14c8063015d001e0d58029008211240038039002600c412e82030d0e0b8c1af403987b60f7c59f4013818a0d6c0f14007805206ac00380ad0061001e1048041162606ac00c8027035a00a404883b1002628ec10f84c51006067427780fb050e17442e986370b4a18b42f28b49082e001c459899907a20872009c013005214dc1728177004e06ac00c819d00720ec2009c02700822c442148029035603c412e809d0412112458981ad002e004c17185590aaa0db401e83f300860064048819d076213bc082811701f611e42fd82930e16060c1b3401384ba1b44009866e808306ac00c8027005206741d88a810073011427740298d420a6c347813f0d1a039c16f845905c200a43724031849602dc0624027804e00c418d81ab001a156c01c8807038e07b201cc0310209009e09a80270636006c00b800d05c20b7c54486a1091200e45a88083021609d4532816105f21d3201cc35703521b441ec83db0a2a03b2018c35b004f06ac013801101e1009e0d58017004e00e402a8031064a01d4008800305a204f406a835c806306ac0088003008200c409e80a106b90106013805500e900fe0588af6804f06ac008800305be0b84006813502c609ac20483c68007094400180c4802f06ac00c831500c2005c0d18105015d005e0d6803f00c22a240978011002e018400c812f0612004410b82df012e0104196401780321a7c00b8af706b6009a01fc01900c204bc008869f0d360c7c19184b5107a0fe42af862702920d6c012403185c20b4406281d3000500460088031051a01b40b98071170e14dc06281b3001a00fc1d7809f0912039401b8676807f00c4008800d007d011607d80ae807f01c40d9803f00da01cc03b403f818a0d6c33b4031816a004400680bf02ee1bf406e81ff00ea016c544803f003600c201fc0bf00ea05dc37e80dd151206cc0d887b717b214743a6401181862dc4544807500b60044123823900630d54022874c8023004401d8b848023030c03a805b00aa2a243c281b300220b940ac81bf0e9a01fc0fc87fa8023030c03a805b00aa2a2429c81be801b00fc16482c716e21e140028559014e028c22282af00622f542474005807e0b1c002807116da015c02a81770bae0b2454481b3088a1e14006808f0a7a1e54044874c801b01c40bb8b6d00ae015410981b30f0a1fec1544005820a00fc16382cb000a0b240628a890b8600cc00a80cb001a0cdc1d94005807e042c082805900ca00140278011015d019601f82cb058e2c8c04c84fd14ca03145ae8a93009a120c16482b100ca034406b843d015e09fc3d3875d0fc6209c40f816505ba01e41c980cc81af0b1c06282cb05920ac403287bd0e1e035c2a380d904fe0c343e440d1807e0b2c1638b230132031416480e301a2035c13f87ce81a313f40628a8901a1038e057827f105d0346057827f0f52034419b876080b300fc1638b5d05962ae41648785035200da01fc03f00b206cc052c3ab0285016601f8115184a14d415680990a6e014c45d80e301de01640c380e503fa0314591814b04460292077c03f022a309429a82ad01320f6402988bb01c605cc1b680ef0362090413140ef806e03c201fc55b01de14f401f807481e308bc12a80c481df11143c280a30559038e00c828281c3061c06240d98e4a1cb42ca872a81af05145448770818f170406240af951207b2055c171034d00c6018801b16a10296001820903b62c9a047c0a3055d022e027800d0156131c4a8407b8e2a10f438b4069806610f400a403380d200ca037c337002901a6063801480a306943de40478476065c4d1402b87ce14aa014c281091208043684027804a130c53b401f8462013a002c02b000a007c023805110b20064441888108be009c43f8b7d107e1a9c014855d01c500ae023805110b20064441888108be013c015806908b620fc18a887901160f9c59b40698032007c441842300c2) (ReplayFast.packedGroup 5 0x84003801104fa0034007807b006e014c00980010ebe0aec3a44013806e001c21e80270e89003e010827d000e003c009843d00561d0a009c0070e8a03845e7874b00960ae40c2400d808600342628037005201ec009875f08c61d22015c007001e2f3c162804c801f0084024800f008e00c2008c021002200e2005c4cb008900060008a21001626d4027802a80a702940258052809f00840c289b5009609644f3404d80960612018c08b01e603dc44a886704e22262013c04f0099004605880310c490026219806f00060154001879d004e031c004801080ab0154016877a80ab00dc3ce400d84d20034277404f8a6e2f3c0278277009601cc3694051808e041200ec2090039013e05480c4802300441da404d98020312025c23d0189012612280c4808f090c062404580222682021c011133501060088984807b00444b3403b802225b201cc011133900d600889a2802714ec008c18f005e06c4003824e8007004c00c81230e9a0a0c23d803500720ea42aa85290a460b4c27680c500062d841028b71002100e600c83a90a520b4c521403587521d3400c828308f6005c0918039062a006c24e8a43006a1a6a01cc31d16e2125c0424013800a01e4033874d002a00cc0348337058a1ba400987fd0ce2203a00ec00701ba057c07f4005800a00e400e8a890fc100e600e84a90fa9007600e84c1002e1eaa002c039000a2a243ea4039951206943ef87bd000b00142608016803b1cc419b87e30e62001400e83370fc900de16880c4803b00dc00e80c4806f00fc398803715e200ea01bc731006e00e4611803d066e1f742c78a850fb500f619b87d2807305dc0e6817e806f1cc419b8776803b00645d840058032007439c873b0e3210f401e8039006e0b4451082bb0e5e0294002805315ea13ba01bc739087a1c440b482c50a1e071401b872f0ce21cda01cc01d0e761c6401e8739087a031424382c100720324388403d86e20ddc39a8a85015d00e6062873b004209fc53c80ae803b00f401c8a7900720cdc00c877706ee00fc06282d10f7a001c010827d0fa200745e787d304d20aec0d7823f0c8500fe1bb8218807300e401dc3370f2500e601c80c5178600e4062803b007a0cdc35e86bf0eee1f4c1bb813080770b1c0c38005007600f619b87e2807700ec003833700ce0b1446087770fa2237412c861c80770ef40284039866e0e540b787e3156e121c3bb8a850fb6037c13d8a810fa100de19883370e6500be544802f020a07b45448019035e10cc3a680170982021c200813f040e0a62017c037005e02ec01c8081080100e6049812e805f06bc01b835506b20d6c0bd8039002e)) (q (ReplayFast.packedGroup 3 0x93c00b84c1000a000c0008009000e002c057802d184601f43a381b50ed200f2005c03f0ea500260198009049e006421e800c8013000c1278017000209fc057827b15021d02003c24f002e000c000827f04f602bc0bb8c23003a1d02001ca89002a0024127800300662bc40034009802a00041278017090e140421e80090046006401a80410036002a006c02300810026127843d0a0200640118038800f0cdc3ce4001951200bc00c801f086600243a98001002e0ddc1b880af0e9e05dc01281008003001421980090032005c2608001015e00b4014807d0eb2014401c803b087a06d43a44001803210cc0048753002e) (ReplayFast.packedGroup 0 0x151512)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok16241 : (runProg 6 (evenMask 217) (s16241,get4 s16241 0) p16241).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H1_R1_H4_R1_H1_R1_H3_R1_H2_R1.H2 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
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
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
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
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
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
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
  have Z738 := (m.upC 14 0 [6, 30] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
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
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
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
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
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
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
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
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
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
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2392 := (m.upC 45 1 [41, 37, 13] (by decide))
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
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2533 := (m.upC 48 1 [50, 16] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2536 := (m.upC 48 1 [52, 16] (by decide))
  have Z2538 := (m.upC 48 1 [56, 16] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2550 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2622 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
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
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2930 := (m.upC 56 0 [60, 48, 24] (by decide))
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
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2983 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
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
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3089 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3139 := (m.upC 60 0 [62, 52, 28] (by decide))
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
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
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
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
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
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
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
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3911 := (m.poolC true [21] [16, 32] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4357 := (m.poolC true [22, 55] [16] 0 0 (by decide))
  have Z4359 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4370 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4577 := (m.poolC true [35, 55] [16] 0 0 (by decide))
  have Z4578 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4579 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4586 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4702 := (m.poolC true [44, 59] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6085 := (m.poolC false [5, 45] [30] 0 0 (by decide))
  have Z6097 := (m.poolC false [5, 57] [30] 0 0 (by decide))
  have Z6153 := (m.poolC false [9, 45] [30] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [17, 29, 40] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [20, 43, 57] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [24, 27, 45] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h36 h40 h68 h84 h86 h88 h92 h96 h98 h102 h104 h106 h108
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u20 := (R u84 Z970 84)
  have u24 := (R u88 Z1182 88)
  have u87 := (R u96 (R u88 (R u84 Z1213 84) 88) 96)
  have u72 := (R u96 (R u88 (R u84 Z1225 84) 88) 96)
  have u120 := (R u96 (R u88 (R u84 Z1226 84) 88) 96)
  have u32 := (R u96 Z1606 96)
  have u100 := (R u106 (R u102 (R u98 Z1749 98) 102) 106)
  have u114 := (R u106 (R u102 (R u98 Z1755 98) 102) 106)
  have u66 := (R u106 (R u102 (R u98 Z1756 98) 102) 106)
  have u38 := (R u102 Z1924 102)
  have u42 := (R u106 Z2136 106)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u95 := (R u127 (R u96 (R u79 Z1589 79) 96) 127)
  have u97 := (R u113 (R u98 (R u65 Z1695 65) 98) 113)
  have good : Claims4 f s16241 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z5671 u36 36) u100 100),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1283,(R Z7641 u92 92),Z1283,Z1283⟩,(R u113 Z2621 113),Z3725⟩,⟨⟨(R (R Z349 u72 72) u87 87),(R (R Z6826 u68 68) u92 92),(R (R Z349 u72 72) u87 87),(R (R Z349 u72 72) u87 87)⟩,(R (R Z1415 u20 20) u32 32),Z2961,(R Z4018 u72 72)⟩,⟨⟨(R (R Z613 u68 68) u108 108),Z7036,(R (R Z613 u68 68) u108 108),(R (R Z613 u68 68) u108 108)⟩,(R Z1894 u38 38),Z3177,(R (R Z4735 u72 72) u86 86)⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R Z7227 u92 92),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,Z2319,Z3418,(R (R Z5020 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z5863 u120 120),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1300,(R Z7725 u108 108),Z1300,Z1300⟩,Z2700,Z3771⟩,⟨⟨(R u65 Z452 65),(R Z6889 u92 92),(R u65 Z452 65),(R u65 Z452 65)⟩,Z1482,Z3018,(R Z4178 u120 120)⟩,⟨⟨(R u79 Z660 79),Z7081,(R u79 Z660 79),(R u79 Z660 79)⟩,(R u40 Z1978 40),Z3222,(R (R (R (R Z4789 u36 36) u72 72) u86 86) u100 100)⟩,⟨⟨Z937,Z7290,Z937,Z937⟩,(R u106 (R u102 Z2385 102) 106),Z3489,(R (R Z5156 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z6720 u68 68),(R u65 Z130 65),(R u65 Z130 65)⟩,Z1324,(R Z2774 u38 38),Z3826⟩,⟨⟨(R u106 Z501 106),Z6921,(R u106 Z501 106),(R u106 Z501 106)⟩,Z1518,Z3071,Z4370⟩,⟨⟨Z719,Z7122,Z719,Z719⟩,(R u106 Z2110 106),(R u127 Z3260 127),(R (R (R Z4828 u36 36) u72 72) u100 100)⟩,⟨⟨(R (R Z1072 u86 86) u87 87),(R (R Z7429 u92 92) u108 108),(R (R Z1072 u86 86) u87 87),(R (R Z1072 u86 86) u87 87)⟩,Z2477,Z3553,(R (R (R Z5381 u36 36) u86 86) u100 100)⟩⟩,⟨⟨⟨(R u65 Z239 65),(R Z6763 u68 68),(R u65 Z239 65),(R u65 Z239 65)⟩,Z1355,(R u40 Z2876 40),Z3874⟩,⟨⟨(R u79 Z550 79),(R Z6978 u92 92),(R u79 Z550 79),(R u79 Z550 79)⟩,(R u96 (R u88 Z1647 88) 96),Z3124,(R (R Z4574 u36 36) u100 100)⟩,⟨⟨(R u79 Z751 79),Z7177,(R u79 Z751 79),(R u79 Z751 79)⟩,Z2193,Z3320,(R Z4903 u72 72)⟩,⟨⟨(R Z1153 u24 24),(R Z7574 u92 92),(R Z1153 u24 24),(R Z1153 u24 24)⟩,(R u113 Z2536 113),Z3595,(R Z5505 u87 87)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),(R (R Z5775 u36 36) u100 100),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1288,(R (R Z7673 u92 92) u108 108),Z1288,Z1288⟩,(R u113 Z2633 113),Z3745⟩,⟨⟨(R Z374 u24 24),(R Z6833 u68 68),(R Z374 u24 24),(R Z374 u24 24)⟩,Z1447,Z2983,Z4050⟩,⟨⟨(R (R (R Z617 u68 68) u92 92) u108 108),Z7042,(R (R (R Z617 u68 68) u92 92) u108 108),(R (R (R Z617 u68 68) u92 92) u108 108)⟩,(R u102 Z1901 102),Z3197,(R (R Z4748 u72 72) u120 120)⟩,⟨⟨(R u113 (R u65 Z853 65) 113),Z7239,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,Z2345,Z3434,Z5053⟩⟩,⟨⟨⟨(R u1 Z41 1),Z5868,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1304,Z7730,Z1304,Z1304⟩,(R u113 Z2727 113),Z3794⟩,⟨⟨Z471,Z6901,Z471,Z471⟩,(R Z1495 u95 95),(R u63 Z3036 63),(R Z4262 u86 86)⟩,⟨⟨Z690,Z7106,Z690,Z690⟩,(R Z2025 u104 104),Z3228,(R (R (R Z4796 u72 72) u86 86) u120 120)⟩,⟨⟨(R Z969 u87 87),Z7296,(R Z969 u87 87),(R Z969 u87 87)⟩,(R u106 (R u102 Z2391 102) 106),Z3496,Z5192⟩⟩,⟨⟨⟨(R (R Z166 u20 20) u36 36),(R Z6733 u68 68),(R (R Z166 u20 20) u36 36),(R (R Z166 u20 20) u36 36)⟩,Z1334,(R Z2779 u38 38),Z3845⟩,⟨⟨(R u15 Z517 15),(R Z6934 u92 92),(R u15 Z517 15),(R u15 Z517 15)⟩,(R u96 Z1529 96),Z3089,(R Z4410 u120 120)⟩,⟨⟨Z723,Z7126,Z723,Z723⟩,(R u106 Z2119 106),(R u63 Z3267 63),(R (R Z4846 u72 72) u120 120)⟩,⟨⟨Z1082,Z7440,Z1082,Z1082⟩,(R Z2504 u104 104),Z3577,(R Z5410 u86 86)⟩⟩,⟨⟨⟨(R Z269 u38 38),(R (R Z6781 u68 68) u92 92),(R Z269 u38 38),(R Z269 u38 38)⟩,Z1366,(R u49 Z2921 49),Z3880⟩,⟨⟨(R u79 Z557 79),(R Z6987 u108 108),(R u79 Z557 79),(R u79 Z557 79)⟩,(R u49 (R u1 Z1678 1) 49),(R u63 Z3139 63),(R (R Z4586 u36 36) u100 100)⟩,⟨⟨(R u15 Z762 15),Z7191,(R u15 Z762 15),(R u15 Z762 15)⟩,(R Z2237 u108 108),Z3352,Z4920⟩,⟨⟨Z1248,Z7585,Z1248,Z1248⟩,(R u49 Z2543 49),Z3642,(R (R Z5543 u36 36) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R (R Z5780 u36 36) u100 100) u120 120),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1292,(R (R Z7681 u92 92) u108 108),Z1292,Z1292⟩,Z2647,Z3756⟩,⟨⟨(R u1 Z415 1),(R Z6837 u68 68),(R u1 Z415 1),(R u1 Z415 1)⟩,Z1467,Z2992,(R Z4110 u120 120)⟩,⟨⟨(R u15 Z634 15),(R Z7056 u92 92),(R u15 Z634 15),(R u15 Z634 15)⟩,(R u102 (R u98 Z1955 98) 102),Z3203,(R (R Z4753 u72 72) u87 87)⟩,⟨⟨(R Z885 u20 20),Z7244,(R Z885 u20 20),(R Z885 u20 20)⟩,Z2352,Z3455,(R (R Z5085 u86 86) u120 120)⟩⟩,⟨⟨⟨(R u1 Z90 1),Z6043,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1308,(R Z7848 u108 108),Z1308,Z1308⟩,(R u113 Z2739 113),Z3800⟩,⟨⟨(R Z484 u42 42),Z6906,(R Z484 u42 42),(R Z484 u42 42)⟩,Z1500,(R u127 Z3050 127),(R Z4294 u86 86)⟩,⟨⟨Z695,(R Z7112 u92 92),Z695,Z695⟩,(R u40 Z2038 40),(R u63 Z3242 63),(R (R (R (R Z4803 u36 36) u72 72) u87 87) u100 100)⟩,⟨⟨(R (R u84 (R Z1020 u68 68) 84) u92 92),Z7331,(R (R u84 (R Z1020 u68 68) 84) u92 92),(R (R u84 (R Z1020 u68 68) 84) u92 92)⟩,(R u63 (R u15 Z2420 15) 63),Z3527,(R Z5336 u86 86)⟩⟩,⟨⟨⟨(R u1 Z201 1),(R Z6746 u68 68),(R u1 Z201 1),(R u1 Z201 1)⟩,(R Z1338 u92 92),(R u63 Z2824 63),Z3854⟩,⟨⟨(R u15 Z529 15),Z6942,(R u15 Z529 15),(R u15 Z529 15)⟩,(R u96 Z1538 96),Z3094,Z4462⟩,⟨⟨(R u15 Z737 15),(R Z7164 u108 108),(R u15 Z737 15),(R u15 Z737 15)⟩,(R u106 Z2169 106),(R u127 Z3291 127),(R (R (R Z4863 u36 36) u72 72) u100 100)⟩,⟨⟨Z1086,Z7459,Z1086,Z1086⟩,(R u49 Z2514 49),Z3583,(R (R Z5440 u87 87) u120 120)⟩⟩,⟨⟨⟨(R Z273 u38 38),(R Z6807 u68 68),(R Z273 u38 38),(R Z273 u38 38)⟩,(R (R Z1388 u92 92) u95 95),(R u113 Z2943 113),Z3886⟩,⟨⟨Z574,Z6991,Z574,Z574⟩,(R Z1789 u36 36),(R u127 Z3153 127),(R Z4698 u120 120)⟩,⟨⟨(R u79 Z785 79),Z7199,(R u79 Z785 79),(R u79 Z785 79)⟩,Z2248,Z3359,(R Z4948 u86 86)⟩,⟨⟨Z1259,Z7622,Z1259,Z1259⟩,(R u49 Z2550 49),Z3665,Z5582⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z5785 u36 36) u100 100),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1296,(R Z7687 u92 92),Z1296,Z1296⟩,(R (R Z2672 u20 20) u36 36),Z3762⟩,⟨⟨(R u65 Z437 65),(R (R Z6877 u68 68) u108 108),(R u65 Z437 65),(R u65 Z437 65)⟩,Z1471,(R u106 Z3003 106),Z4138⟩,⟨⟨(R u79 Z656 79),(R Z7070 u92 92),(R u79 Z656 79),(R u79 Z656 79)⟩,(R u102 (R u98 Z1968 98) 102),Z3214,(R (R (R Z4784 u72 72) u86 86) u87 87)⟩,⟨⟨Z889,Z7263,Z889,Z889⟩,(R u102 Z2376 102),Z3462,(R (R Z5128 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z6713 u68 68),(R u65 Z126 65),(R u65 Z126 65)⟩,Z1320,Z2753,Z3814⟩,⟨⟨(R u106 Z492 106),Z6914,(R u106 Z492 106),(R u106 Z492 106)⟩,Z1508,(R u127 Z3061 127),(R Z4310 u86 86)⟩,⟨⟨Z714,(R Z7116 u92 92),Z714,Z714⟩,(R u40 (R (R Z2051 u36 36) u38 38) 40),(R u127 Z3250 127),(R (R (R Z4810 u72 72) u87 87) u120 120)⟩,⟨⟨Z1046,(R Z7411 u92 92),Z1046,Z1046⟩,(R u127 (R u79 Z2446 79) 127),Z3538,(R Z5359 u86 86)⟩⟩,⟨⟨⟨(R u65 Z226 65),(R (R Z6752 u68 68) u92 92),(R u65 Z226 65),(R u65 Z226 65)⟩,Z1343,(R (R Z2855 u87 87) u120 120),Z3863⟩,⟨⟨(R u79 Z539 79),(R Z6959 u92 92),(R u79 Z539 79),(R u79 Z539 79)⟩,(R u63 (R u15 Z1569 15) 63),(R (R Z3120 u92 92) u108 108),Z4498⟩,⟨⟨(R u79 Z743 79),Z7169,(R u79 Z743 79),(R u79 Z743 79)⟩,(R u106 (R u98 Z2180 98) 106),(R u127 (R u96 Z3297 96) 127),(R (R (R Z4867 u36 36) u72 72) u100 100)⟩,⟨⟨Z1096,Z7486,Z1096,Z1096⟩,(R u113 Z2530 113),Z3589,(R Z5494 u87 87)⟩⟩,⟨⟨⟨(R u15 Z308 15),(R (R Z6821 u68 68) u92 92),(R u15 Z308 15),(R u15 Z308 15)⟩,Z1397,(R u113 Z2953 113),(R Z3994 u72 72)⟩,⟨⟨Z582,(R Z7030 u108 108),Z582,Z582⟩,(R (R Z1815 u97 97) u100 100),(R u127 Z3164 127),Z4718⟩,⟨⟨(R u79 Z791 79),Z7216,(R u79 Z791 79),(R u79 Z791 79)⟩,(R (R Z2264 u36 36) u42 42),Z3378,(R (R Z5015 u36 36) u100 100)⟩,⟨⟨Z1265,Z7632,Z1265,Z1265⟩,(R u49 Z2597 49),Z3703,Z5643⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z5762 u36 36) u100 100),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1285,(R Z7642 u92 92),Z1285,Z1285⟩,(R u113 Z2622 113),Z3729⟩,⟨⟨(R u40 Z360 40),(R (R Z6827 u68 68) u92 92),(R u40 Z360 40),(R u40 Z360 40)⟩,(R (R Z1416 u20 20) u32 32),Z2965,(R Z4034 u72 72)⟩,⟨⟨(R (R Z614 u92 92) u108 108),Z7038,(R (R Z614 u92 92) u108 108),(R (R Z614 u92 92) u108 108)⟩,(R Z1896 u38 38),Z3194,(R (R Z4736 u72 72) u87 87)⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R (R Z7233 u92 92) u108 108),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,Z2342,Z3420,Z5047⟩⟩,⟨⟨⟨(R u1 Z37 1),Z5864,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1301,(R Z7726 u108 108),Z1301,Z1301⟩,(R u49 Z2706 49),Z3774⟩,⟨⟨Z455,Z6890,Z455,Z455⟩,Z1490,(R u63 Z3024 63),Z4182⟩,⟨⟨Z671,(R Z7095 u92 92),Z671,Z671⟩,Z2016,Z3224,(R (R Z4793 u72 72) u86 86)⟩,⟨⟨(R Z940 u20 20),Z7292,(R Z940 u20 20),(R Z940 u20 20)⟩,(R u106 Z2386 106),Z3491,Z5185⟩⟩,⟨⟨⟨(R Z162 u20 20),(R Z6727 u68 68),(R Z162 u20 20),(R Z162 u20 20)⟩,Z1331,(R Z2776 u38 38),Z3827⟩,⟨⟨(R u106 Z504 106),Z6930,(R u106 Z504 106),(R u106 Z504 106)⟩,Z1519,Z3085,Z4374⟩,⟨⟨Z720,(R Z7123 u108 108),Z720,Z720⟩,(R u106 Z2113 106),(R u127 (R Z3263 u95 95) 127),(R (R Z4835 u72 72) u120 120)⟩,⟨⟨(R Z1074 u86 86),(R Z7432 u92 92),(R Z1074 u86 86),(R Z1074 u86 86)⟩,(R (R Z2501 u104 104) u108 108),Z3563,(R Z5404 u86 86)⟩⟩,⟨⟨⟨Z244,(R (R Z6767 u68 68) u92 92),Z244,Z244⟩,Z1361,(R Z2881 u24 24),Z3875⟩,⟨⟨(R u79 Z551 79),(R Z6979 u92 92),(R u79 Z551 79),(R u79 Z551 79)⟩,(R u96 (R u88 Z1652 88) 96),(R u63 Z3127 63),(R (R (R Z4577 u36 36) u100 100) u120 120)⟩,⟨⟨(R (R u79 Z757 79) u95 95),Z7186,(R (R u79 Z757 79) u95 95),(R (R u79 Z757 79) u95 95)⟩,Z2214,Z3324,Z4916⟩,⟨⟨(R Z1154 u24 24),(R Z7576 u92 92),(R Z1154 u24 24),(R Z1154 u24 24)⟩,(R u113 Z2538 113),Z3596,(R (R Z5506 u87 87) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R (R (R Z5776 u36 36) u100 100) u120 120),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1289,(R (R Z7678 u92 92) u108 108),Z1289,Z1289⟩,(R u113 Z2634 113),Z3746⟩,⟨⟨Z406,(R (R Z6834 u68 68) u108 108),Z406,Z406⟩,Z1452,Z2987,(R Z4058 u86 86)⟩,⟨⟨Z618,(R Z7048 u108 108),Z618,Z618⟩,(R u102 Z1906 102),Z3199,(R Z4749 u72 72)⟩,⟨⟨(R u113 (R u65 Z856 65) 113),Z7240,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,Z2347,Z3437,(R Z5054 u120 120)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z5869 u120 120),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1305,Z7731,Z1305,Z1305⟩,(R u113 Z2731 113),Z3795⟩,⟨⟨(R Z481 u42 42),Z6902,(R Z481 u42 42),(R Z481 u42 42)⟩,(R Z1496 u95 95),(R u63 Z3037 63),(R Z4266 u86 86)⟩,⟨⟨Z691,(R Z7107 u92 92),Z691,Z691⟩,(R Z2027 u104 104),Z3229,(R (R Z4797 u72 72) u86 86)⟩,⟨⟨(R u88 (R u84 Z997 84) 88),Z7305,(R u88 (R u84 Z997 84) 88),(R u88 (R u84 Z997 84) 88)⟩,(R u106 (R u102 Z2392 102) 106),Z3498,(R (R (R (R Z5317 u36 36) u86 86) u87 87) u100 100)⟩⟩,⟨⟨⟨(R (R Z167 u20 20) u36 36),(R (R Z6736 u68 68) u92 92),(R (R Z167 u20 20) u36 36),(R (R Z167 u20 20) u36 36)⟩,(R Z1335 u92 92),(R u102 Z2787 102),Z3847⟩,⟨⟨(R u15 Z518 15),Z6935,(R u15 Z518 15),(R u15 Z518 15)⟩,(R u96 Z1530 96),Z3091,Z4418⟩,⟨⟨(R u15 Z731 15),Z7127,(R u15 Z731 15),(R u15 Z731 15)⟩,(R Z2135 u97 97),(R u63 Z3269 63),(R Z4848 u72 72)⟩,⟨⟨Z1083,Z7441,Z1083,Z1083⟩,(R (R Z2505 u104 104) u108 108),Z3578,(R Z5413 u86 86)⟩⟩,⟨⟨⟨(R Z270 u38 38),(R Z6782 u68 68),(R Z270 u38 38),(R Z270 u38 38)⟩,Z1381,(R u49 Z2927 49),Z3881⟩,⟨⟨Z562,Z6988,Z562,Z562⟩,(R u49 (R u1 Z1679 1) 49),(R u63 Z3140 63),Z4634⟩,⟨⟨(R u15 Z763 15),Z7193,(R u15 Z763 15),(R u15 Z763 15)⟩,(R Z2238 u108 108),Z3353,(R Z4938 u86 86)⟩,⟨⟨Z1251,Z7587,Z1251,Z1251⟩,(R u49 Z2545 49),Z3649,(R (R Z5547 u36 36) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z5782 u36 36) u100 100),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1293,(R Z7683 u92 92),Z1293,Z1293⟩,(R Z2668 u36 36),Z3758⟩,⟨⟨(R u1 Z421 1),(R Z6838 u68 68),(R u1 Z421 1),(R u1 Z421 1)⟩,Z1468,(R u106 Z2994 106),Z4118⟩,⟨⟨(R u79 Z645 79),Z7057,(R u79 Z645 79),(R u79 Z645 79)⟩,(R u102 (R u98 Z1956 98) 102),Z3208,(R (R (R Z4758 u36 36) u72 72) u100 100)⟩,⟨⟨(R Z886 u20 20),Z7245,(R Z886 u20 20),(R Z886 u20 20)⟩,Z2358,Z3456,(R (R Z5099 u87 87) u120 120)⟩⟩,⟨⟨⟨(R u1 Z91 1),Z6085,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1310,Z7852,Z1310,Z1310⟩,(R u113 Z2744 113),Z3810⟩,⟨⟨(R Z485 u42 42),Z6908,(R Z485 u42 42),(R Z485 u42 42)⟩,Z1505,(R u127 Z3051 127),(R Z4298 u86 86)⟩,⟨⟨Z702,(R (R Z7113 u92 92) u108 108),Z702,Z702⟩,(R u40 Z2039 40),(R u63 Z3247 63),(R (R Z4805 u72 72) u87 87)⟩,⟨⟨Z1023,(R (R Z7338 u92 92) u108 108),Z1023,Z1023⟩,(R u63 (R u15 Z2421 15) 63),Z3528,(R (R Z5337 u86 86) u120 120)⟩⟩,⟨⟨⟨(R u1 Z213 1),(R Z6747 u68 68),(R u1 Z213 1),(R u1 Z213 1)⟩,Z1339,(R u63 Z2826 63),Z3858⟩,⟨⟨(R u15 Z530 15),Z6943,(R u15 Z530 15),(R u15 Z530 15)⟩,(R u96 Z1539 96),Z3099,Z4466⟩,⟨⟨(R u15 Z738 15),(R Z7165 u108 108),(R u15 Z738 15),(R u15 Z738 15)⟩,(R u106 (R u98 Z2170 98) 106),(R u127 Z3293 127),(R (R (R Z4864 u36 36) u72 72) u100 100)⟩,⟨⟨Z1093,Z7460,Z1093,Z1093⟩,(R u49 Z2515 49),Z3585,(R (R Z5451 u87 87) u120 120)⟩⟩,⟨⟨⟨(R u102 Z282 102),(R (R Z6813 u68 68) u108 108),(R u102 Z282 102),(R u102 Z282 102)⟩,(R (R Z1389 u92 92) u95 95),(R u113 Z2946 113),(R Z3911 u86 86)⟩,⟨⟨Z579,Z7007,Z579,Z579⟩,Z1809,(R u127 Z3154 127),Z4702⟩,⟨⟨(R u96 (R u79 Z787 79) 96),Z7200,(R u96 (R u79 Z787 79) 96),(R u96 (R u79 Z787 79) 96)⟩,Z2249,Z3372,(R (R Z4949 u86 86) u120 120)⟩,⟨⟨Z1260,(R Z7626 u108 108),Z1260,Z1260⟩,Z2594,Z3666,(R Z5584 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R (R Z5786 u36 36) u100 100) u120 120),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1297,Z7709,Z1297,Z1297⟩,(R (R Z2673 u20 20) u36 36),Z3763⟩,⟨⟨(R u65 Z440 65),(R Z6879 u68 68),(R u65 Z440 65),(R u65 Z440 65)⟩,Z1478,(R u106 Z3007 106),Z4142⟩,⟨⟨(R u79 Z657 79),Z7071,(R u79 Z657 79),(R u79 Z657 79)⟩,(R u102 (R u98 Z1969 98) 102),Z3216,(R (R Z4785 u72 72) u86 86)⟩,⟨⟨(R (R (R Z915 u66 66) u86 86) u114 114),(R Z7284 u108 108),(R (R (R Z915 u66 66) u86 86) u114 114),(R (R (R Z915 u66 66) u86 86) u114 114)⟩,(R u106 (R u102 Z2379 102) 106),Z3465,(R (R Z5152 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z6714 u68 68),(R u65 Z127 65),(R u65 Z127 65)⟩,Z1321,Z2762,Z3816⟩,⟨⟨(R u106 Z495 106),Z6915,(R u106 Z495 106),(R u106 Z495 106)⟩,Z1509,(R u127 Z3062 127),(R (R (R Z4330 u36 36) u87 87) u100 100)⟩,⟨⟨Z716,(R Z7117 u92 92),Z716,Z716⟩,Z2083,(R u127 Z3253 127),(R (R Z4811 u72 72) u87 87)⟩,⟨⟨Z1048,Z7412,Z1048,Z1048⟩,(R u127 (R u79 Z2447 79) 127),Z3539,(R (R (R Z5378 u36 36) u86 86) u100 100)⟩⟩,⟨⟨⟨(R u65 Z227 65),(R Z6753 u68 68),(R u65 Z227 65),(R u65 Z227 65)⟩,Z1344,Z2860,Z3866⟩,⟨⟨(R u79 Z543 79),Z6970,(R u79 Z543 79),(R u79 Z543 79)⟩,(R u63 (R u15 Z1572 15) 63),(R (R Z3121 u92 92) u108 108),(R Z4502 u120 120)⟩,⟨⟨(R u79 Z744 79),Z7171,(R u79 Z744 79),(R u79 Z744 79)⟩,(R u106 (R u98 Z2182 98) 106),(R u127 (R u96 Z3300 96) 127),(R Z4899 u72 72)⟩,⟨⟨(R Z1098 u24 24),Z7488,(R Z1098 u24 24),(R Z1098 u24 24)⟩,(R u113 Z2531 113),Z3591,(R (R Z5496 u87 87) u120 120)⟩⟩,⟨⟨⟨(R u15 Z320 15),(R (R Z6823 u68 68) u92 92),(R u15 Z320 15),(R u15 Z320 15)⟩,Z1398,(R u113 Z2955 113),(R Z3998 u72 72)⟩,⟨⟨Z585,Z7032,Z585,Z585⟩,(R Z1817 u97 97),(R u127 Z3165 127),(R Z4722 u120 120)⟩,⟨⟨(R u96 (R u79 Z794 79) 96),(R Z7222 u108 108),(R u96 (R u79 Z794 79) 96),(R u96 (R u79 Z794 79) 96)⟩,(R (R Z2268 u36 36) u42 42),Z3380,(R (R Z5017 u36 36) u100 100)⟩,⟨⟨Z1267,(R (R Z7638 u92 92) u108 108),Z1267,Z1267⟩,(R u49 Z2598 49),Z3704,Z5649⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z5764 u36 36) u100 100),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1286,(R (R Z7655 u92 92) u108 108),Z1286,Z1286⟩,(R u113 Z2623 113),Z3730⟩,⟨⟨(R u40 Z366 40),(R (R Z6828 u68 68) u92 92),(R u40 Z366 40),(R u40 Z366 40)⟩,(R Z1418 u20 20),Z2972,(R (R Z4038 u72 72) u120 120)⟩,⟨⟨(R (R (R Z615 u68 68) u92 92) u108 108),Z7040,(R (R (R Z615 u68 68) u92 92) u108 108),(R (R (R Z615 u68 68) u92 92) u108 108)⟩,(R u102 Z1899 102),Z3195,(R Z4739 u72 72)⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R Z7236 u92 92),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,Z2343,Z3430,Z5050⟩⟩,⟨⟨⟨(R u1 Z38 1),Z5865,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1302,Z7727,Z1302,Z1302⟩,(R u49 Z2707 49),Z3791⟩,⟨⟨Z459,Z6899,Z459,Z459⟩,Z1491,(R u63 Z3025 63),Z4186⟩,⟨⟨Z688,Z7096,Z688,Z688⟩,Z2022,Z3226,(R (R Z4794 u72 72) u86 86)⟩,⟨⟨(R Z941 u20 20),Z7294,(R Z941 u20 20),(R Z941 u20 20)⟩,(R u106 Z2387 106),Z3493,Z5188⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),(R Z6729 u68 68),(R (R Z164 u20 20) u36 36),(R (R Z164 u20 20) u36 36)⟩,Z1332,(R Z2777 u38 38),Z3830⟩,⟨⟨(R Z506 u66 66),Z6931,(R Z506 u66 66),(R Z506 u66 66)⟩,Z1520,Z3086,Z4402⟩,⟨⟨Z721,Z7124,Z721,Z721⟩,(R u106 Z2115 106),(R u63 Z3265 63),(R Z4837 u72 72)⟩,⟨⟨(R Z1075 u87 87),(R Z7433 u92 92),(R Z1075 u87 87),(R Z1075 u87 87)⟩,(R (R Z2502 u104 104) u108 108),Z3572,(R Z5406 u86 86)⟩⟩,⟨⟨⟨Z247,(R Z6768 u68 68),Z247,Z247⟩,Z1363,Z2912,Z3878⟩,⟨⟨(R u79 Z555 79),(R Z6980 u92 92),(R u79 Z555 79),(R u79 Z555 79)⟩,(R u96 (R (R Z1655 u92 92) u95 95) 96),(R u63 Z3128 63),(R (R (R Z4578 u36 36) u100 100) u120 120)⟩,⟨⟨(R u15 Z759 15),Z7189,(R u15 Z759 15),(R u15 Z759 15)⟩,Z2229,Z3328,Z4917⟩,⟨⟨Z1235,(R Z7577 u92 92),Z1235,Z1235⟩,(R (R u113 (R Z2540 u97 97) 113) u114 114),Z3613,(R (R Z5507 u87 87) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R (R Z5777 u36 36) u100 100),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z1290,(R (R Z7679 u92 92) u108 108),Z1290,Z1290⟩,(R u113 Z2635 113),Z3747⟩,⟨⟨(R u1 Z411 1),(R Z6835 u68 68),(R u1 Z411 1),(R u1 Z411 1)⟩,Z1464,(R Z2989 u42 42),Z4070⟩,⟨⟨(R u15 Z621 15),Z7051,(R u15 Z621 15),(R u15 Z621 15)⟩,Z1911,Z3200,(R Z4750 u72 72)⟩,⟨⟨(R u113 (R u65 Z857 65) 113),Z7242,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,Z2348,Z3451,(R (R (R Z5078 u36 36) u86 86) u100 100)⟩⟩,⟨⟨⟨Z88,Z5871,Z88,Z88⟩,⟨Z1306,Z7732,Z1306,Z1306⟩,(R u113 Z2733 113),Z3797⟩,⟨⟨(R Z482 u42 42),Z6904,(R Z482 u42 42),(R Z482 u42 42)⟩,(R Z1497 u95 95),(R u127 Z3045 127),(R (R (R Z4274 u36 36) u86 86) u100 100)⟩,⟨⟨Z692,(R Z7109 u92 92),Z692,Z692⟩,(R Z2028 u104 104),(R u63 Z3237 63),(R (R Z4798 u72 72) u86 86)⟩,⟨⟨(R u88 (R u84 Z1003 84) 88),Z7306,(R u88 (R u84 Z1003 84) 88),(R u88 (R u84 Z1003 84) 88)⟩,(R u63 (R u15 Z2411 15) 63),Z3505,(R (R Z5323 u86 86) u87 87)⟩⟩,⟨⟨⟨Z194,(R Z6737 u68 68),Z194,Z194⟩,(R Z1336 u92 92),(R (R (R Z2801 u86 86) u114 114) u120 120),Z3848⟩,⟨⟨(R u15 Z519 15),Z6937,(R u15 Z519 15),(R u15 Z519 15)⟩,Z1532,Z3092,Z4422⟩,⟨⟨(R u15 Z732 15),Z7144,(R u15 Z732 15),(R u15 Z732 15)⟩,(R u106 (R u98 Z2167 98) 106),(R u63 Z3270 63),(R (R (R Z4860 u36 36) u72 72) u100 100)⟩,⟨⟨Z1084,Z7442,Z1084,Z1084⟩,(R u49 Z2509 49),Z3579,(R (R Z5416 u86 86) u120 120)⟩⟩,⟨⟨⟨(R Z271 u38 38),(R Z6791 u68 68),(R Z271 u38 38),(R Z271 u38 38)⟩,Z1382,(R u49 Z2930 49),Z3883⟩,⟨⟨Z565,Z6989,Z565,Z565⟩,Z1765,(R u127 Z3151 127),(R Z4638 u120 120)⟩,⟨⟨(R u15 Z765 15),(R Z7197 u108 108),(R u15 Z765 15),(R u15 Z765 15)⟩,(R Z2240 u108 108),Z3355,(R (R (R Z4942 u36 36) u86 86) u100 100)⟩,⟨⟨Z1256,Z7604,Z1256,Z1256⟩,(R u49 Z2546 49),Z3651,(R (R (R Z5548 u36 36) u100 100) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R (R Z5783 u36 36) u100 100) u120 120),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1294,(R Z7684 u92 92),Z1294,Z1294⟩,(R (R Z2670 u20 20) u36 36),Z3759⟩,⟨⟨(R u1 Z423 1),(R (R Z6875 u68 68) u108 108),(R u1 Z423 1),(R u1 Z423 1)⟩,Z1469,Z2995,(R Z4126 u86 86)⟩,⟨⟨(R u79 Z647 79),Z7067,(R u79 Z647 79),(R u79 Z647 79)⟩,(R u102 (R u98 Z1957 98) 102),Z3210,(R (R Z4765 u72 72) u120 120)⟩,⟨⟨(R Z887 u20 20),Z7246,(R Z887 u20 20),(R Z887 u20 20)⟩,Z2364,Z3458,(R (R Z5105 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u1 Z92 1),Z6097,(R u1 Z92 1),(R u1 Z92 1)⟩,Z1311,(R u113 Z2745 113),Z3811⟩,⟨⟨Z486,(R Z6912 u108 108),Z486,Z486⟩,Z1506,(R u127 Z3056 127),(R (R Z4302 u86 86) u120 120)⟩,⟨⟨Z705,(R Z7114 u92 92),Z705,Z705⟩,(R u40 Z2040 40),(R u127 Z3248 127),(R (R Z4807 u72 72) u87 87)⟩,⟨⟨Z1025,(R Z7348 u108 108),Z1025,Z1025⟩,(R u127 (R u79 Z2437 79) 127),Z3534,(R Z5348 u86 86)⟩⟩,⟨⟨⟨(R u65 Z221 65),(R Z6749 u68 68),(R u65 Z221 65),(R u65 Z221 65)⟩,(R Z1340 u92 92),(R u127 Z2846 127),Z3860⟩,⟨⟨(R u15 Z531 15),Z6944,(R u15 Z531 15),(R u15 Z531 15)⟩,(R u96 Z1542 96),Z3108,(R (R Z4474 u36 36) u100 100)⟩,⟨⟨(R u15 Z741 15),(R Z7166 u108 108),(R u15 Z741 15),(R u15 Z741 15)⟩,(R u106 (R u98 Z2171 98) 106),(R u127 (R u96 Z3294 96) 127),(R (R (R (R Z4865 u36 36) u72 72) u100 100) u120 120)⟩,⟨⟨Z1094,(R Z7481 u108 108),Z1094,Z1094⟩,(R u49 Z2518 49),Z3586,(R (R (R Z5469 u36 36) u87 87) u100 100)⟩⟩,⟨⟨⟨(R (R (R Z294 u66 66) u72 72) u86 86),(R Z6817 u68 68),(R (R (R Z294 u66 66) u72 72) u86 86),(R (R (R Z294 u66 66) u72 72) u86 86)⟩,(R (R Z1390 u92 92) u95 95),(R u113 Z2947 113),(R Z3978 u72 72)⟩,⟨⟨Z580,Z7008,Z580,Z580⟩,(R (R Z1812 u97 97) u100 100),(R u127 Z3162 127),Z4706⟩,⟨⟨(R u79 Z788 79),Z7201,(R u79 Z788 79),(R u79 Z788 79)⟩,Z2252,Z3373,(R Z4950 u86 86)⟩,⟨⟨Z1262,Z7629,Z1262,Z1262⟩,(R u49 Z2595 49),Z3691,(R (R Z5613 u36 36) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R (R Z5787 u36 36) u100 100) u120 120),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1298,(R Z7723 u108 108),Z1298,Z1298⟩,(R u84 Z2682 84),Z3764⟩,⟨⟨(R u65 Z446 65),Z6884,(R u65 Z446 65),(R u65 Z446 65)⟩,Z1480,(R u106 Z3010 106),Z4170⟩,⟨⟨(R u79 Z658 79),(R Z7077 u108 108),(R u79 Z658 79),(R u79 Z658 79)⟩,(R (R u102 Z1974 102) u104 104),Z3218,(R (R Z4786 u72 72) u86 86)⟩,⟨⟨Z917,(R Z7285 u108 108),Z917,Z917⟩,(R u102 Z2382 102),Z3467,(R (R Z5153 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z6716 u68 68),(R u65 Z128 65),(R u65 Z128 65)⟩,Z1322,Z2768,Z3817⟩,⟨⟨Z497,Z6916,Z497,Z497⟩,Z1510,(R u127 Z3063 127),(R (R Z4357 u87 87) u120 120)⟩,⟨⟨Z717,Z7119,Z717,Z717⟩,(R Z2107 u42 42),(R u127 Z3254 127),(R (R (R Z4816 u36 36) u72 72) u100 100)⟩,⟨⟨(R (R Z1070 u86 86) u87 87),Z7422,(R (R Z1070 u86 86) u87 87),(R (R Z1070 u86 86) u87 87)⟩,Z2454,Z3540,(R (R (R (R Z5379 u36 36) u86 86) u100 100) u120 120)⟩⟩,⟨⟨⟨(R u65 Z232 65),(R (R Z6759 u68 68) u108 108),(R u65 Z232 65),(R u65 Z232 65)⟩,Z1349,(R u40 Z2865 40),Z3868⟩,⟨⟨(R u79 Z544 79),(R Z6971 u92 92),(R u79 Z544 79),(R u79 Z544 79)⟩,(R u63 (R u15 Z1573 15) 63),(R (R Z3122 u92 92) u108 108),Z4506⟩,⟨⟨(R u79 Z747 79),Z7172,(R u79 Z747 79),(R u79 Z747 79)⟩,(R (R u106 Z2185 106) u108 108),Z3317,(R (R Z4901 u72 72) u120 120)⟩,⟨⟨(R Z1100 u24 24),(R Z7567 u92 92),(R Z1100 u24 24),(R Z1100 u24 24)⟩,(R u113 Z2533 113),Z3593,(R (R Z5500 u87 87) u120 120)⟩⟩,⟨⟨⟨(R u79 Z341 79),(R (R (R Z6824 u68 68) u92 92) u108 108),(R u79 Z341 79),(R u79 Z341 79)⟩,Z1404,(R u113 Z2956 113),(R Z4002 u72 72)⟩,⟨⟨Z588,Z7034,Z588,Z588⟩,Z1871,(R u127 Z3166 127),(R Z4726 u120 120)⟩,⟨⟨Z811,Z7225,Z811,Z811⟩,Z2300,Z3395,(R (R (R Z5018 u36 36) u100 100) u120 120)⟩,⟨⟨Z1273,(R Z7639 u92 92),Z1273,Z1273⟩,(R u49 Z2610 49),Z3706,(R (R Z5668 u36 36) u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R (R Z5765 u36 36) u100 100) u120 120),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1287,(R (R Z7662 u92 92) u108 108),Z1287,Z1287⟩,(R u113 Z2632 113),Z3733⟩,⟨⟨(R u40 Z371 40),(R Z6831 u68 68),(R u40 Z371 40),(R u40 Z371 40)⟩,(R (R Z1420 u20 20) u32 32),Z2978,(R Z4046 u72 72)⟩,⟨⟨(R (R (R Z616 u68 68) u92 92) u108 108),(R Z7041 u92 92),(R (R (R Z616 u68 68) u92 92) u108 108),(R (R (R Z616 u68 68) u92 92) u108 108)⟩,(R u102 Z1900 102),Z3196,(R (R (R Z4741 u36 36) u72 72) u100 100)⟩,⟨⟨(R u113 (R u65 Z847 65) 113),(R Z7237 u92 92),(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,Z2344,Z3432,(R Z5051 u120 120)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z5866 u120 120),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1303,Z7728,Z1303,Z1303⟩,(R u49 Z2719 49),Z3793⟩,⟨⟨Z462,Z6900,Z462,Z462⟩,(R Z1494 u95 95),(R u63 Z3031 63),(R Z4258 u86 86)⟩,⟨⟨Z689,Z7105,Z689,Z689⟩,(R Z2024 u104 104),Z3227,(R (R Z4795 u72 72) u86 86)⟩,⟨⟨(R u84 Z951 84),(R Z7295 u92 92),(R u84 Z951 84),(R u84 Z951 84)⟩,(R u102 Z2388 102),Z3495,(R Z5190 u120 120)⟩⟩,⟨⟨⟨(R (R Z165 u20 20) u36 36),(R Z6731 u68 68),(R (R Z165 u20 20) u36 36),(R (R Z165 u20 20) u36 36)⟩,Z1333,(R Z2778 u38 38),Z3842⟩,⟨⟨Z512,Z6933,Z512,Z512⟩,(R u96 Z1527 96),Z3087,Z4406⟩,⟨⟨Z722,Z7125,Z722,Z722⟩,(R u106 Z2116 106),(R u63 Z3266 63),(R (R (R Z4839 u36 36) u72 72) u100 100)⟩,⟨⟨Z1081,(R Z7439 u108 108),Z1081,Z1081⟩,(R Z2503 u108 108),Z3575,(R Z5408 u86 86)⟩⟩,⟨⟨⟨Z261,(R (R Z6774 u68 68) u108 108),Z261,Z261⟩,Z1364,(R u49 Z2920 49),Z3879⟩,⟨⟨(R u79 Z556 79),(R Z6981 u92 92),(R u79 Z556 79),(R u79 Z556 79)⟩,(R u49 (R u1 Z1675 1) 49),(R u63 Z3137 63),(R (R (R Z4579 u36 36) u100 100) u120 120)⟩,⟨⟨(R u15 Z760 15),(R Z7190 u92 92),(R u15 Z760 15),(R u15 Z760 15)⟩,(R Z2236 u108 108),Z3351,Z4919⟩,⟨⟨Z1236,(R Z7583 u108 108),Z1236,Z1236⟩,(R u49 Z2542 49),Z3620,(R (R Z5522 u36 36) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R Z5779 u36 36) u100 100),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1291,(R (R Z7680 u92 92) u108 108),Z1291,Z1291⟩,(R u113 Z2636 113),Z3749⟩,⟨⟨(R u1 Z414 1),(R Z6836 u68 68),(R u1 Z414 1),(R u1 Z414 1)⟩,Z1465,(R Z2990 u42 42),Z4074⟩,⟨⟨(R u15 Z622 15),Z7052,(R u15 Z622 15),(R u15 Z622 15)⟩,(R Z1923 u97 97),Z3201,(R (R Z4752 u72 72) u86 86)⟩,⟨⟨Z864,(R Z7243 u108 108),Z864,Z864⟩,Z2351,Z3452,(R Z5084 u86 86)⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z5872 u120 120),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1307,(R Z7846 u108 108),Z1307,Z1307⟩,(R u113 Z2738 113),Z3799⟩,⟨⟨(R Z483 u42 42),(R Z6905 u92 92),(R Z483 u42 42),(R Z483 u42 42)⟩,(R Z1499 u95 95),(R u127 Z3049 127),(R Z4290 u86 86)⟩,⟨⟨Z694,(R Z7110 u92 92),Z694,Z694⟩,Z2029,(R u63 Z3238 63),(R (R Z4801 u72 72) u87 87)⟩,⟨⟨(R u88 (R u84 Z1009 84) 88),(R Z7320 u92 92),(R u88 (R u84 Z1009 84) 88),(R u88 (R u84 Z1009 84) 88)⟩,(R u63 (R u15 Z2417 15) 63),Z3517,(R (R (R Z5330 u36 36) u86 86) u100 100)⟩⟩,⟨⟨⟨(R u1 Z200 1),(R Z6744 u68 68),(R u1 Z200 1),(R u1 Z200 1)⟩,(R Z1337 u92 92),(R u63 Z2815 63),Z3849⟩,⟨⟨(R u15 Z524 15),(R Z6941 u108 108),(R u15 Z524 15),(R u15 Z524 15)⟩,Z1533,Z3093,(R Z4458 u120 120)⟩,⟨⟨(R u15 Z734 15),Z7151,(R u15 Z734 15),(R u15 Z734 15)⟩,(R u106 Z2168 106),(R u63 Z3272 63),(R (R (R Z4862 u36 36) u72 72) u100 100)⟩,⟨⟨Z1085,Z7443,Z1085,Z1085⟩,(R u49 Z2510 49),Z3581,(R Z5417 u86 86)⟩⟩,⟨⟨⟨(R Z272 u38 38),(R (R Z6806 u68 68) u92 92),(R Z272 u38 38),(R Z272 u38 38)⟩,Z1387,(R u113 Z2940 113),Z3885⟩,⟨⟨Z573,Z6990,Z573,Z573⟩,(R Z1788 u36 36),(R u127 Z3152 127),Z4694⟩,⟨⟨(R u15 Z767 15),Z7198,(R u15 Z767 15),(R u15 Z767 15)⟩,Z2241,Z3357,(R Z4946 u86 86)⟩,⟨⟨Z1257,Z7611,Z1257,Z1257⟩,(R u49 Z2548 49),Z3661,(R (R Z5550 u36 36) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z5784 u36 36) u100 100),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1295,(R Z7685 u92 92),Z1295,Z1295⟩,(R (R Z2671 u20 20) u36 36),Z3760⟩,⟨⟨(R u65 Z434 65),(R (R Z6876 u68 68) u108 108),(R u65 Z434 65),(R u65 Z434 65)⟩,Z1470,(R u106 Z2997 106),Z4134⟩,⟨⟨(R u79 Z648 79),Z7069,(R u79 Z648 79),(R u79 Z648 79)⟩,(R u102 (R u98 Z1967 98) 102),Z3212,(R Z4767 u72 72)⟩,⟨⟨(R Z888 u20 20),Z7247,(R Z888 u20 20),(R Z888 u20 20)⟩,(R (R Z2374 u38 38) u42 42),Z3460,Z5123⟩⟩,⟨⟨⟨(R u1 Z104 1),Z6153,(R u1 Z104 1),(R u1 Z104 1)⟩,Z1319,Z2750,Z3813⟩,⟨⟨(R u106 Z489 106),Z6913,(R u106 Z489 106),(R u106 Z489 106)⟩,Z1507,(R u127 Z3057 127),(R Z4306 u86 86)⟩,⟨⟨Z708,(R Z7115 u92 92),Z708,Z708⟩,(R u40 Z2050 40),(R u127 Z3249 127),(R (R Z4808 u72 72) u87 87)⟩,⟨⟨Z1038,Z7350,Z1038,Z1038⟩,(R u127 (R u79 Z2443 79) 127),Z3536,(R (R (R Z5353 u36 36) u86 86) u100 100)⟩⟩,⟨⟨⟨(R u65 Z225 65),(R Z6751 u68 68),(R u65 Z225 65),(R u65 Z225 65)⟩,Z1341,(R u127 Z2849 127),Z3861⟩,⟨⟨Z536,Z6945,Z536,Z536⟩,(R Z1551 u86 86),(R Z3119 u92 92),Z4494⟩,⟨⟨(R u79 Z742 79),Z7168,(R u79 Z742 79),(R u79 Z742 79)⟩,(R u106 (R u98 Z2179 98) 106),(R u127 Z3296 127),(R (R (R Z4866 u36 36) u72 72) u100 100)⟩,⟨⟨Z1095,(R Z7482 u108 108),Z1095,Z1095⟩,(R u49 Z2524 49),Z3587,(R (R (R (R Z5470 u36 36) u87 87) u100 100) u120 120)⟩⟩,⟨⟨⟨Z300,(R (R Z6818 u68 68) u92 92),Z300,Z300⟩,(R (R Z1392 u92 92) u95 95),(R u113 Z2952 113),(R (R Z3986 u72 72) u86 86)⟩,⟨⟨Z581,(R Z7029 u108 108),Z581,Z581⟩,(R (R Z1814 u97 97) u100 100),(R u127 Z3163 127),(R Z4710 u120 120)⟩,⟨⟨(R u96 (R u79 Z790 79) 96),(R Z7215 u92 92),(R u96 (R u79 Z790 79) 96),(R u96 (R u79 Z790 79) 96)⟩,Z2261,Z3375,(R (R Z4963 u87 87) u120 120)⟩,⟨⟨Z1264,Z7631,Z1264,Z1264⟩,(R u49 Z2596 49),Z3697,(R (R (R Z5614 u36 36) u100 100) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),(R Z5860 u120 120),(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,⟨Z1299,(R Z7724 u108 108),Z1299,Z1299⟩,(R (R (R Z2694 u100 100) u114 114) u120 120),Z3765⟩,⟨⟨(R u65 Z449 65),Z6886,(R u65 Z449 65),(R u65 Z449 65)⟩,Z1481,(R Z3013 u114 114),Z4174⟩,⟨⟨(R u79 Z659 79),Z7080,(R u79 Z659 79),(R u79 Z659 79)⟩,Z1977,Z3221,(R (R Z4787 u72 72) u86 86)⟩,⟨⟨Z935,(R Z7286 u108 108),Z935,Z935⟩,(R u102 Z2383 102),Z3488,(R (R (R Z5154 u36 36) u100 100) u120 120)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z6719 u68 68) u92 92),(R u65 Z129 65),(R u65 Z129 65)⟩,Z1323,Z2771,Z3823⟩,⟨⟨(R u106 Z498 106),Z6917,(R u106 Z498 106),(R u106 Z498 106)⟩,Z1517,Z3068,(R (R Z4359 u87 87) u120 120)⟩,⟨⟨Z718,Z7120,Z718,Z718⟩,(R Z2108 u42 42),(R u127 Z3257 127),(R Z4824 u72 72)⟩,⟨⟨(R (R Z1071 u86 86) u87 87),(R Z7423 u92 92),(R (R Z1071 u86 86) u87 87),(R (R Z1071 u86 86) u87 87)⟩,(R u40 Z2465 40),Z3542,(R (R (R Z5380 u36 36) u86 86) u100 100)⟩⟩,⟨⟨⟨(R u65 Z237 65),(R Z6762 u68 68),(R u65 Z237 65),(R u65 Z237 65)⟩,Z1350,(R u40 Z2871 40),Z3873⟩,⟨⟨(R u79 Z545 79),(R (R Z6977 u92 92) u108 108),(R u79 Z545 79),(R u79 Z545 79)⟩,(R u96 (R u88 Z1646 88) 96),(R (R Z3123 u92 92) u108 108),Z4510⟩,⟨⟨(R u79 Z748 79),Z7173,(R u79 Z748 79),(R u79 Z748 79)⟩,Z2191,Z3318,(R (R Z4902 u72 72) u120 120)⟩,⟨⟨(R Z1151 u24 24),(R (R Z7573 u92 92) u108 108),(R Z1151 u24 24),(R Z1151 u24 24)⟩,(R u113 Z2534 113),Z3594,(R (R Z5503 u87 87) u120 120)⟩⟩,⟨⟨⟨(R u79 Z344 79),(R (R Z6825 u68 68) u92 92),(R u79 Z344 79),(R u79 Z344 79)⟩,Z1410,(R u113 Z2958 113),(R (R (R Z4010 u36 36) u72 72) u100 100)⟩,⟨⟨(R (R Z612 u68 68) u92 92),Z7035,(R (R Z612 u68 68) u92 92),(R (R Z612 u68 68) u92 92)⟩,(R Z1892 u38 38),Z3175,Z4730⟩,⟨⟨(R u49 (R u1 Z821 1) 49),Z7226,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,Z2318,Z3417,(R (R Z5019 u36 36) u100 100)⟩,⟨⟨Z1282,(R Z7640 u92 92),Z1282,Z1282⟩,Z2619,Z3719,(R (R (R Z5669 u36 36) u100 100) u120 120)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p16241 ok16241)
