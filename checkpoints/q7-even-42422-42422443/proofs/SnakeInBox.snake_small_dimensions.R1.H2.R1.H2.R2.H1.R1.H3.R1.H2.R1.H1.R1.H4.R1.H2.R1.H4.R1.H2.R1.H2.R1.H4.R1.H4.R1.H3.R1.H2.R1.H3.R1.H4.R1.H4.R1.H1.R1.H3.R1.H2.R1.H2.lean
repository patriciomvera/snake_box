import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H3_R1_H2_R1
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
private def s29403 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3408215) (lf 57349) (lf 57349)) (node (lf 1826959) (lf 860264503768612872) (lf 1826959) (lf 1826959)) (node (lf 12249124496039062568972) (lf 1062970465587028060) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 68727060930637) (lf 8560172046994641551398) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 1188963496839159812) (lf 119857706909712) (lf 1188963496839159812) (lf 1188963496839159812)) (node (lf 61026049810471) (lf 1062954524816015372) (lf 61026049810471) (lf 61026049810471)) (node (lf 135804250415315) (lf 8117459179931387346952) (lf 135804250415315) (lf 135804250415315)) (node (lf 8121147497) (lf 8707773031077955321912) (lf 8121147497) (lf 8121147497))) (node (node (lf 12013707411) (lf 1135019264605519888) (lf 12013707411) (lf 12013707411)) (node (lf 2039993) (lf 891817740720455718) (lf 2039993) (lf 2039993)) (node (lf 139103053766861) (lf 8707754992490189996044) (lf 139103053766861) (lf 139103053766861)) (node (lf 2023647) (lf 8707854105766852788298) (lf 2023647) (lf 2023647))) (node (node (lf 7969822190145161560200) (lf 1117015860944044078) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 12027664488512300269574) (lf 945863680263340100) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 7315693605) (lf 8707854076080038838292) (lf 7315693605) (lf 7315693605)) (lf 3227941))) (node (node (node (lf 1204359) (lf 3539297) (lf 1204359) (lf 1204359)) (node (lf 352291) (lf 891817738707189768) (lf 352291) (lf 352291)) (node (lf 15906611405) (lf 6124985639985762959368) (lf 15906611405) (lf 15906611405)) (node (lf 7584210991) (lf 7453367404769078444074) (lf 7584210991) (lf 7584210991))) (node (node (lf 9597722763) (lf 113254932529187) (lf 9597722763) (lf 9597722763)) (node (lf 16308986035) (lf 1004411578487455764) (lf 16308986035) (lf 16308986035)) (node (lf 14564384921) (lf 7231790286609372577804) (lf 14564384921) (lf 14564384921)) (node (lf 8389615675) (lf 972888582803505212) (lf 8389615675) (lf 8389615675))) (node (node (lf 10537312403) (lf 136349643374616) (lf 10537312403) (lf 10537312403)) (node (lf 138001394393259) (lf 891817740988891178) (lf 138001394393259) (lf 138001394393259)) (node (lf 778319) (lf 882786895388770324) (lf 778319) (lf 778319)) (lf 3162371)) (node (node (lf 14698111115) (lf 113262180548666) (lf 14698111115) (lf 14698111115)) (node (lf 1908935) (lf 909835982755938374) (lf 1908935) (lf 1908935)) (node (lf 16040927463) (lf 118759201587236) (lf 16040927463) (lf 16040927463)) (lf 3440943))) (node (node (node (lf 4630618117) (lf 3285391) (lf 4630618117) (lf 4630618117)) (node (lf 12282290311) (lf 1062972116733624328) (lf 12282290311) (lf 12282290311)) (node (lf 131405532717255) (lf 990866690986508296) (lf 131405532717255) (lf 131405532717255)) (node (lf 942163) (lf 7453367409167124955186) (lf 942163) (lf 942163))) (node (node (lf 9887797112474035109892) (lf 14362632278) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 65424767508531) (lf 122606686879780) (lf 65424767508531) (lf 65424767508531)) (node (lf 121510733373595) (lf 7305658327697637818380) (lf 121510733373595) (lf 121510733373595)) (node (lf 68727732019293) (lf 8560181070686570725444) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 12282175639) (lf 8043699236229295472668) (lf 12282175639) (lf 12282175639)) (node (lf 16980091067) (lf 118760075051058) (lf 16980091067) (lf 16980091067)) (node (lf 17248821465) (lf 7748461254658811691028) (lf 17248821465) (lf 17248821465)) (lf 3260681)) (node (node (lf 121506840682645) (lf 136353267253326) (lf 121506840682645) (lf 121506840682645)) (node (lf 58829979639883) (lf 1004418179181199434) (lf 58829979639883) (lf 58829979639883)) (node (lf 1621361844068098148) (lf 1062952873400696868) (lf 1621361844068098148) (lf 1621361844068098148)) (lf 3522875))) (node (node (node (lf 4765048839) (lf 3539325) (lf 4765048839) (lf 4765048839)) (node (lf 10994736881380117200906) (lf 882810539720867852) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 1089988771729391762) (lf 8117396129536604045320) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 8121147447) (lf 7453331383668640809016) (lf 8121147447) (lf 8121147447))) (node (node (lf 9346855575561) (lf 136347495825475) (lf 9346855575561) (lf 9346855575561)) (node (lf 9076653869361651925142) (lf 14496292900) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 68725718605901) (lf 7231970430594467725324) (lf 68725718605901) (lf 68725718605901)) (node (lf 1153060608667254972) (lf 972888583474593862) (lf 1153060608667254972) (lf 1153060608667254972))) (node (node (lf 84122774184073) (lf 927843783054671918) (lf 84122774184073) (lf 84122774184073)) (node (lf 581699) (lf 1062954527768805432) (lf 581699) (lf 581699)) (node (lf 1925351) (lf 8117450179329202356244) (lf 1925351) (lf 1925351)) (lf 3424537)) (node (node (lf 221199) (lf 981896876469731404) (lf 221199) (lf 221199)) (node (lf 8634004080183119200394) (lf 1044957723190165586) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 7181262891) (lf 1062960569982205988) (lf 7181262891) (lf 7181262891)) (lf 3342663)))) (node (node (node (node (lf 90119) (lf 3539287) (lf 90119) (lf 90119)) (node (lf 2214830097) (lf 666607518017028104) (lf 2214830097) (lf 2214830097)) (node (lf 14832738507) (lf 630578717038575624) (lf 14832738507) (lf 14832738507)) (node (lf 13429788191944845590604) (lf 8117459196424061763622) (lf 13429788191944845590604) (lf 13429788191944845590604))) (node (node (lf 10268778629) (lf 10939990040) (lf 10268778629) (lf 10268778629)) (node (lf 11142328850567594819598) (lf 860278798225293332) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 135804116164807) (lf 972892977360420872) (lf 135804116164807) (lf 135804116164807)) (node (lf 13872528070710259417144) (lf 1062968271664152632) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 12013756563) (lf 1135030259721961488) (lf 12013756563) (lf 12013756563)) (node (lf 33539064487979) (lf 945860936248999974) (lf 33539064487979) (lf 33539064487979)) (node (lf 123709890863261) (lf 8707773006888699510796) (lf 123709890863261) (lf 123709890863261)) (node (lf 9445859000902036996286) (lf 1062968273408983122) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 3959660571) (lf 112162400469046) (lf 3959660571) (lf 3959660571)) (node (lf 14430101703) (lf 122610043617348) (lf 14430101703) (lf 14430101703)) (node (lf 15906709733) (lf 909818389160312868) (lf 15906709733) (lf 15906709733)) (lf 3162407))) (node (node (node (lf 1335435) (lf 3309923) (lf 1335435) (lf 1335435)) (node (lf 1466531) (lf 945860934235734024) (lf 1466531) (lf 1466531)) (node (lf 121509793800333) (lf 7231790284410349322248) (lf 121509793800333) (lf 121509793800333)) (node (lf 16040943823) (lf 8707746001783609655338) (lf 16040943823) (lf 16040943823))) (node (node (lf 11476787339) (lf 12214255651) (lf 11476787339) (lf 11476787339)) (node (lf 12685090995) (lf 945860935041040404) (lf 12685090995) (lf 12685090995)) (node (lf 16711884953) (lf 8559955859918876213260) (lf 16711884953) (lf 16711884953)) (node (lf 16980599027) (lf 8117513251714218213436) (lf 16980599027) (lf 16980599027))) (node (node (lf 10537312389) (lf 927827290380156956) (lf 10537312389) (lf 10537312389)) (node (lf 9224227824150620029098) (lf 1004418177033715754) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1827023) (lf 1044916484390027284) (lf 1827023) (lf 1827023)) (lf 3227907)) (node (node (lf 33537051025421) (lf 138550948364346) (lf 33537051025421) (lf 33537051025421)) (node (lf 1777861) (lf 1004418178912763974) (lf 1777861) (lf 1777861)) (node (lf 16040911047) (lf 891813885987192868) (lf 16040911047) (lf 16040911047)) (lf 3162419))) (node (node (node (lf 9463472261) (lf 3482023) (lf 9463472261) (lf 9463472261)) (node (lf 1515687) (lf 105012755988492) (lf 1515687) (lf 1515687)) (node (lf 1843407) (lf 7231889363602151653384) (lf 1843407) (lf 1843407)) (node (lf 7718199347) (lf 8707746006181656166450) (lf 7718199347) (lf 7718199347))) (node (node (lf 13758472325) (lf 15033720928) (lf 13758472325) (lf 13758472325)) (node (lf 30239992635415) (lf 105015708942372) (lf 30239992635415) (lf 30239992635415)) (node (lf 8191345281055680184474) (lf 972870987395973132) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 8389500989) (lf 8560199085085080240196) (lf 8389500989) (lf 8389500989))) (node (node (lf 12282159239) (lf 927827292662120476) (lf 12282159239) (lf 12282159239)) (node (lf 1548445) (lf 1062972119552196658) (lf 1548445) (lf 1548445)) (node (lf 876645) (lf 7231970434992514236436) (lf 876645) (lf 876645)) (lf 3244301)) (node (node (lf 121506572181645) (lf 138552827412566) (lf 121506572181645) (lf 121506572181645)) (node (lf 99740291179273090748661770) (lf 990902981514461258) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 16712016101) (lf 118760409694244) (lf 16712016101) (lf 16712016101)) (lf 3326269))) (node (node (node (lf 11208351879) (lf 3441023) (lf 11208351879) (lf 11208351879)) (node (lf 1053944578863022218) (lf 1004411577950584844) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 761939) (lf 972880882732335112) (lf 761939) (lf 761939)) (node (lf 7986667575) (lf 8707709980683172020280) (lf 7986667575) (lf 7986667575))) (node (node (lf 1224996691971784716) (lf 7516569616) (lf 1224996691971784716) (lf 1224996691971784716)) (node (lf 66524279136281) (lf 122610311200804) (lf 66524279136281) (lf 66524279136281)) (node (lf 8389402717) (lf 8560136003903971360780) (lf 8389402717) (lf 8389402717)) (node (lf 974959) (lf 8707809067571555745862) (lf 974959) (lf 974959))) (node (node (lf 88520954912905) (lf 14362001454) (lf 88520954912905) (lf 88520954912905)) (node (lf 1630403) (lf 891817742196850748) (lf 1630403) (lf 1630403)) (node (lf 1925315) (lf 972886381095862292) (lf 1925315) (lf 1925315)) (lf 3391773)) (node (node (lf 1319063) (lf 9298167931624653324364) (lf 1319063) (lf 1319063)) (node (lf 51132458688581) (lf 120960776134748) (lf 51132458688581) (lf 51132458688581)) (node (lf 15906726059) (lf 127557845188644) (lf 15906726059) (lf 15906726059)) (lf 3293515)))) (node (node (node (node (lf 548883) (lf 3490139) (lf 548883) (lf 548883)) (node (lf 6509830161) (lf 860278797419986952) (lf 6509830161) (lf 6509830161)) (node (lf 130305886871749) (lf 7231754255613330292744) (lf 130305886871749) (lf 130305886871749)) (node (lf 16980484325) (lf 1044953871946678310) (lf 16980484325) (lf 16980484325))) (node (node (lf 1138699) (lf 13087506460) (lf 1138699) (lf 1138699)) (node (lf 11289668611578869858322) (lf 860285395295158292) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 8191327264458147414166) (lf 1044953869933412360) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 1153058410315186392) (lf 7453367414664683094076) (lf 1153058410315186392) (lf 1153058410315186392))) (node (node (lf 15944596496403) (lf 1116976278525034520) (lf 15944596496403) (lf 15944596496403)) (node (lf 67624059232283) (lf 990896932522786854) (lf 67624059232283) (lf 67624059232283)) (node (lf 1008927827197264028) (lf 1044953870201847820) (lf 1008927827197264028) (lf 1008927827197264028)) (node (lf 8658067553) (lf 1062970472834891868) (lf 8658067553) (lf 8658067553))) (node (node (lf 6107389979) (lf 12214730806) (lf 6107389979) (lf 6107389979)) (node (lf 14430036103) (lf 1044942878508122180) (lf 14430036103) (lf 14430036103)) (node (lf 1892455) (lf 882798990016725028) (lf 1892455) (lf 1892455)) (lf 3309863))) (node (node (node (lf 7158066364012550996100) (lf 3260777) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1315106069256880132) (lf 118756383383560) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 43435743043599) (lf 8707529810309797806088) (lf 43435743043599) (lf 43435743043599)) (node (lf 70926084186217) (lf 8560199070791429079082) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 13624500363) (lf 13087752250) (lf 13624500363) (lf 13624500363)) (node (lf 103366442500244) (lf 122610043224084) (lf 103366442500244) (lf 103366442500244)) (node (lf 67626206978123) (lf 882782497342259212) (lf 67626206978123) (lf 67626206978123)) (node (lf 16846315739) (lf 1062968271932588092) (lf 16846315739) (lf 16846315739))) (node (node (lf 1677910023) (lf 819740901605031964) (lf 1677910023) (lf 1677910023)) (node (lf 1548349) (lf 1062954526829281322) (lf 1548349) (lf 1548349)) (node (lf 12987084341976450695200) (lf 7748380189865518874644) (lf 12987084341976450695200) (lf 12987084341976450695200)) (lf 3318163)) (node (node (lf 51131384569869) (lf 117661435084876) (lf 51131384569869) (lf 51131384569869)) (node (lf 1908953) (lf 990900782491205702) (lf 1908953) (lf 1908953)) (node (lf 15503777959) (lf 990893079265738788) (lf 15503777959) (lf 15503777959)) (lf 3424567))) (node (node (node (lf 13221601413) (lf 3342709) (lf 13221601413) (lf 13221601413)) (node (lf 1515657) (lf 1004393985764278284) (lf 1515657) (lf 1515657)) (node (lf 6107619411) (lf 7231925392399170682888) (lf 6107619411) (lf 6107619411)) (node (lf 16846315699) (lf 972888582132416562) (lf 16846315699) (lf 16846315699))) (node (node (lf 1140973575) (lf 16643981347) (lf 1140973575) (lf 1140973575)) (node (lf 93696104730988573316399126) (lf 122608700391460) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 1810525) (lf 6936804511016068513804) (lf 1810525) (lf 1810525)) (node (lf 139105067180253) (lf 8560235113882099269700) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 1253401) (lf 9298167905236374257692) (lf 1253401) (lf 1253401)) (node (lf 1564735) (lf 1004413779926663224) (lf 1564735) (lf 1564735)) (node (lf 942187) (lf 972880883537641492) (lf 942187) (lf 942187)) (lf 3408145)) (node (node (lf 8117288054694580748428) (lf 15033303136) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 129207314784459) (lf 1062972121162809418) (lf 129207314784459) (lf 129207314784459)) (node (lf 1925227) (lf 909835981346619428) (lf 1925227) (lf 1925227)) (lf 3195205))) (node (node (node (lf 13356032135) (lf 1597475) (lf 13356032135) (lf 13356032135)) (node (lf 12684976269) (lf 945860934504169484) (lf 12684976269) (lf 12684976269)) (node (lf 761925) (lf 7453367386077380771848) (lf 761925) (lf 761925)) (node (lf 16712130743) (lf 972885284000137272) (lf 16712130743) (lf 16712130743))) (node (node (lf 3422724115) (lf 12482723856) (lf 3422724115) (lf 3422724115)) (node (lf 171531867463704) (lf 860280998456541222) (lf 171531867463704) (lf 171531867463704)) (node (lf 68725987057693) (lf 7748515293456293724172) (lf 68725987057693) (lf 68725987057693)) (node (lf 2105583) (lf 8707854103567829532742) (lf 2105583) (lf 2105583))) (node (node (lf 119307280490633) (lf 16643981358) (lf 119307280490633) (lf 119307280490633)) (node (lf 11953940561512599404548) (lf 1062952873400983612) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 8929278100447367282850) (lf 8560199058696801173524) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3522845)) (node (node (lf 1269911) (lf 9298167939321234718810) (lf 1269911) (lf 1269911)) (node (lf 51132458688525) (lf 127557845188703) (lf 51132458688525) (lf 51132458688525)) (node (lf 16846250155) (lf 1062977062656868388) (lf 16846250155) (lf 16846250155)) (lf 3359055)))) (node (node (node (node (lf 1204357) (lf 3440993) (lf 1204357) (lf 1204357)) (node (lf 123156108116120) (lf 860288693024784392) (lf 123156108116120) (lf 123156108116120)) (node (lf 130305886871693) (lf 8117197971152999383048) (lf 130305886871693) (lf 130305886871693)) (node (lf 1957999) (lf 972875387455815722) (lf 1957999) (lf 1957999))) (node (node (lf 5033271307) (lf 376867) (lf 5033271307) (lf 5033271307)) (node (lf 12550856883) (lf 882786897200971796) (lf 12550856883) (lf 12550856883)) (node (lf 15101272279) (lf 8707908112678497615880) (lf 15101272279) (lf 15101272279)) (node (lf 9445854497302006923448) (lf 8560172059089269456956) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 1946361877) (lf 113259898847256) (lf 1946361877) (lf 1946361877)) (node (lf 94905178124558541550665754) (lf 860285396771553322) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1135030266232406172) (lf 8707908114877520871436) (lf 1135030266232406172) (lf 1135030266232406172)) (lf 17249050873)) (node (node (lf 14698127515) (lf 9150503894947532996662) (lf 14698127515) (lf 14698127515)) (node (lf 8486466157489704943750) (lf 1062957277017636932) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 7047274535) (lf 990885382684229668) (lf 7047274535) (lf 7047274535)) (lf 3309867))) (node (node (node (lf 2483101701) (lf 3244397) (lf 2483101701) (lf 2483101701)) (node (lf 56628540203047) (lf 1044940126038065160) (lf 56628540203047) (lf 56628540203047)) (node (lf 16040714443) (lf 891787497707962376) (lf 16040714443) (lf 16040714443)) (node (lf 1657395039200723048) (lf 1062968270724628522) (lf 1657395039200723048) (lf 1657395039200723048))) (node (node (lf 42332338626571) (lf 13690830915) (lf 42332338626571) (lf 42332338626571)) (node (lf 12617973908) (lf 1062954525352886292) (lf 12617973908) (lf 12617973908)) (node (lf 121510733439179) (lf 118756651335692) (lf 121510733439179) (lf 121510733439179)) (node (lf 16846119099) (lf 7453376426261984362564) (lf 16846119099) (lf 16846119099))) (node (node (lf 5838659603) (lf 123155772080156) (lf 5838659603) (lf 5838659603)) (node (lf 1423205656064114716) (lf 891817741525762098) (lf 1423205656064114716) (lf 1423205656064114716)) (node (lf 141302345474265) (lf 972870987932844052) (lf 141302345474265) (lf 141302345474265)) (lf 3383707)) (node (node (lf 86322065875085) (lf 136353133035596) (lf 86322065875085) (lf 86322065875085)) (node (lf 1044953874094915720) (lf 1044943972181205062) (lf 1044953874094915720) (lf 1044953874094915720)) (node (lf 66528037642341) (lf 891816085010481188) (lf 66528037642341) (lf 66528037642341)) (lf 3277113))) (node (node (node (lf 1006706695) (lf 3187075) (lf 1006706695) (lf 1006706695)) (node (lf 1400875) (lf 801717705861644300) (lf 1400875) (lf 1400875)) (node (lf 120410953375891) (lf 6936804508817045258248) (lf 120410953375891) (lf 120410953375891)) (node (lf 1024121) (lf 1044953872751984690) (lf 1024121) (lf 1024121))) (node (node (lf 5301985295) (lf 16912769148) (lf 5301985295) (lf 5301985295)) (node (lf 135801968418983) (lf 122609103093796) (lf 135801968418983) (lf 135801968418983)) (node (lf 53332555816989) (lf 972878683977482252) (lf 53332555816989) (lf 53332555816989)) (node (lf 1153060609606910140) (lf 1062968272469459012) (lf 1153060609606910140) (lf 1153060609606910140))) (node (node (lf 31337759285257) (lf 927841584031383598) (lf 31337759285257) (lf 31337759285257)) (node (lf 1564859) (lf 118760075100216) (lf 1564859) (lf 1564859)) (node (lf 1925349) (lf 7305793440084505690132) (lf 1925349) (lf 1925349)) (lf 3522833)) (node (node (lf 8117414157133615890572) (lf 16912449648) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 120410416439435) (lf 990907379560972370) (lf 120410416439435) (lf 120410416439435)) (node (lf 7315742763) (lf 1062958370958917668) (lf 7315742763) (lf 7315742763)) (lf 3162439))) (node (node (node (lf 13745036271621) (lf 1335312) (lf 13745036271621) (lf 13745036271621)) (node (lf 1941693) (lf 118756651819020) (lf 1941693) (lf 1941693)) (node (lf 1531274456344330260) (lf 8560172030501967134728) (lf 1531274456344330260) (lf 1531274456344330260)) (node (lf 16577781943) (lf 972886383511781432) (lf 16577781943) (lf 16577781943))) (node (node (lf 5570256915) (lf 917520) (lf 5570256915) (lf 5570256915)) (node (lf 12416639129) (lf 860290894061338662) (lf 12416639129) (lf 12416639129)) (node (lf 68725718491165) (lf 8707745985290935238668) (lf 68725718491165) (lf 68725718491165)) (node (lf 2056431) (lf 990910678834053194) (lf 2056431) (lf 2056431))) (node (node (lf 7969714099905612644488) (lf 963883575726948398) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 1026932878448541828) (lf 909834889686761540) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 7047258181) (lf 8560235087493820203028) (lf 7047258181) (lf 7047258181)) (lf 3490079)) (node (node (lf 1237135) (lf 12818571300) (lf 1237135) (lf 1237135)) (node (lf 59928551661581) (lf 129756868477023) (lf 59928551661581) (lf 59928551661581)) (node (lf 68727060930667) (lf 7305793449980110340134) (lf 68727060930667) (lf 68727060930667)) (lf 3375445))))) (node (node (node (node (node (lf 90117) (lf 3424599) (lf 90117) (lf 90117)) (node (lf 8191210140627507527822) (lf 630578720997998600) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 12249124504285601153036) (lf 1062977068226936936) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 13429788193594314408036) (lf 8707745999584586399782) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 10268778631) (lf 10939662352) (lf 10268778631) (lf 10268778631)) (node (lf 11142112669538808283150) (lf 1062926485121916940) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 119311441748119) (lf 972888579313844232) (lf 119311441748119) (lf 119311441748119)) (node (lf 66528440295481) (lf 972892980581646392) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 14161191059) (lf 113257214492688) (lf 14161191059) (lf 14161191059)) (node (lf 16711622809) (lf 1004411579695415334) (lf 16711622809) (lf 16711622809)) (node (lf 121510733389981) (lf 972888579582279692) (lf 121510733389981) (lf 121510733389981)) (node (lf 2023615) (lf 8707908148962381332554) (lf 2023615) (lf 2023615))) (node (node (lf 1269787) (lf 136347495825454) (lf 1269787) (lf 1269787)) (node (lf 12027736546106338197510) (lf 1004418178778546244) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 827461) (lf 8707908119275567382548) (lf 827461) (lf 827461)) (lf 3260709))) (node (node (node (lf 1335431) (lf 3162467) (lf 1335431) (lf 1335431)) (node (lf 417827) (lf 1004411577682149384) (lf 417827) (lf 417827)) (node (lf 14832738445) (lf 6272559592575707807752) (lf 14832738445) (lf 14832738445)) (node (lf 7449960527) (lf 972885283060613162) (lf 7449960527) (lf 7449960527))) (node (node (lf 10403029131) (lf 113254932701230) (lf 10403029131) (lf 10403029131)) (node (lf 16308920467) (lf 909832138022010900) (lf 16308920467) (lf 16308920467)) (node (lf 136903762043033) (lf 7453151215494289850380) (lf 136903762043033) (lf 136903762043033)) (node (lf 8255332443) (lf 8117477222917199183932) (lf 8255332443) (lf 8255332443))) (node (node (lf 86321931657349) (lf 138548666662936) (lf 86321931657349) (lf 86321931657349)) (node (lf 102816351084699) (lf 1004411579963850794) (lf 102816351084699) (lf 102816351084699)) (node (lf 1843423) (lf 891794094777729044) (lf 1843423) (lf 1843423)) (lf 3187075)) (node (node (lf 14698373275) (lf 123157785346106) (lf 14698373275) (lf 14698373275)) (node (lf 1630345) (lf 1004413780866187334) (lf 1630345) (lf 1630345)) (node (lf 16577798375) (lf 990889780730806308) (lf 16577798375) (lf 16577798375)) (lf 3457327))) (node (node (node (lf 2483200005) (lf 3375473) (lf 2483200005) (lf 2483200005)) (node (lf 15503646887) (lf 860268902083624972) (lf 15503646887) (lf 15503646887)) (node (lf 8781650092016033906830) (lf 7231871349203642138632) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 942131) (lf 972885283597484082) (lf 942131) (lf 942131))) (node (node (lf 10537246859) (lf 14362894422) (lf 10537246859) (lf 10537246859)) (node (lf 31339772698647) (lf 105014769303588) (lf 31339772698647) (lf 31339772698647)) (node (lf 138003407855819) (lf 972868788372684812) (lf 138003407855819) (lf 138003407855819)) (node (lf 8658067565) (lf 8707755023276515573828) (lf 8658067565) (lf 8658067565))) (node (node (lf 14429659287) (lf 8265060165114212745244) (lf 14429659287) (lf 14429659287)) (node (lf 12685107357) (lf 990896933328093234) (lf 12685107357) (lf 12685107357)) (node (lf 15101272225) (lf 972878684514353172) (lf 15101272225) (lf 15101272225)) (lf 3293449)) (node (node (lf 121506840682637) (lf 138552290541646) (lf 121506840682637) (lf 121506840682637)) (node (lf 50033081278475) (lf 118760813355082) (lf 50033081278475) (lf 50033081278475)) (node (lf 16712016103) (lf 891820483057057828) (lf 16712016103) (lf 16712016103)) (lf 3178813))) (node (node (node (lf 9597689991) (lf 3359103) (lf 9597689991) (lf 9597689991)) (node (lf 12550758539) (lf 882782499154460684) (lf 12550758539) (lf 12550758539)) (node (lf 1089990970752647314) (lf 8707691939896383438856) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 7986896983) (lf 7748479288848530505784) (lf 7986896983) (lf 7986896983))) (node (node (lf 18143082815497) (lf 10200743952) (lf 18143082815497) (lf 18143082815497)) (node (lf 9076653869361651826838) (lf 14967046180) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 51133398229021) (lf 7453331359479384997900) (lf 51133398229021) (lf 51133398229021)) (node (lf 1056879) (lf 8707773038774536716358) (lf 1056879) (lf 1056879))) (node (node (lf 101715094462613) (lf 1135009369000722478) (lf 101715094462613) (lf 101715094462613)) (node (lf 614467) (lf 1062950674377728056) (lf 614467) (lf 614467)) (node (lf 1990887) (lf 8560172037099036901396) (lf 1990887) (lf 1990887)) (lf 3473689)) (node (node (lf 188431) (lf 9298140910026889052236) (lf 188431) (lf 188431)) (node (lf 8634058123378647646346) (lf 1062964973599031378) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 16040960235) (lf 118761349333028) (lf 16040960235) (lf 16040960235)) (lf 3162443)))) (node (node (node (node (lf 155655) (lf 3359067) (lf 155655) (lf 155655)) (node (lf 6509830173) (lf 1004384089891045384) (lf 6509830173) (lf 6509830173)) (node (lf 15906480331) (lf 6567671468958578475016) (lf 15906480331) (lf 15906480331)) (node (lf 13429788193594314358860) (lf 8707755006783841157158) (lf 13429788193594314358860) (lf 13429788193594314358860))) (node (node (lf 10268778629) (lf 10201096216) (lf 10268778629) (lf 10268778629)) (node (lf 1466419) (lf 1004393986301149204) (lf 1466419) (lf 1466419)) (node (lf 118211661586583) (lf 8117513223126915891208) (lf 118211661586583) (lf 118211661586583)) (node (lf 141303956185305) (lf 8707854095871248138296) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 14161240211) (lf 136347495825424) (lf 14161240211) (lf 14161240211)) (node (lf 67624059232307) (lf 1004418176765280294) (lf 67624059232307) (lf 67624059232307)) (node (lf 139103322218653) (lf 972892977628856332) (lf 139103322218653) (lf 139103322218653)) (node (lf 2105473) (lf 8560280157574954451026) (lf 2105473) (lf 2105473))) (node (node (lf 6107144219) (lf 113261912113206) (lf 6107144219) (lf 6107144219)) (node (lf 15503843527) (lf 990899682979577924) (lf 15503843527) (lf 15503843527)) (node (lf 15638241477) (lf 118758396182564) (lf 15638241477) (lf 15638241477)) (lf 3211559))) (node (node (node (lf 1597579) (lf 3342691) (lf 1597579) (lf 1597579)) (node (lf 160531180961796) (lf 945830694914506760) (lf 160531180961796) (lf 160531180961796)) (node (lf 130305886822541) (lf 7748299118475156291592) (lf 130305886822541) (lf 130305886822541)) (node (lf 16040911055) (lf 7453376411968333201450) (lf 16040911055) (lf 16040911055))) (node (node (lf 13624270987) (lf 12215148598) (lf 13624270987) (lf 13624270987)) (node (lf 12416606357) (lf 945837291984273428) (lf 12416606357) (lf 12416606357)) (node (lf 1117015867454570648) (lf 8707529812508821061644) (lf 1117015867454570648) (lf 1117015867454570648)) (node (lf 16980599019) (lf 8560235109484052758588) (lf 16980599019) (lf 16980599019))) (node (node (lf 702645114753925252) (lf 1008892084880785436) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 9224227824150620029082) (lf 118760074985514) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1843297) (lf 1062930883167944724) (lf 1843297) (lf 1843297)) (lf 3260675)) (node (node (lf 33537319477261) (lf 8265123232001670463546) (lf 33537319477261) (lf 33537319477261)) (node (lf 1908933) (lf 118760544919622) (lf 1908933) (lf 1908933)) (node (lf 16040911015) (lf 909828284765110308) (lf 16040911015) (lf 16040911015)) (lf 3227955))) (node (node (node (lf 10000343173) (lf 3506545) (lf 10000343173) (lf 10000343173)) (node (lf 1368201) (lf 76972189581324) (lf 1368201) (lf 1368201)) (node (lf 1843405) (lf 7453250292487068925960) (lf 1843405) (lf 1843405)) (node (lf 16577880275) (lf 7453376416366379712562) (lf 16577880275) (lf 16577880275))) (node (node (lf 13758603405) (lf 15033983072) (lf 13758603405) (lf 13758603405)) (node (lf 65424633258023) (lf 105015977410596) (lf 65424633258023) (lf 65424633258023)) (node (lf 9224371956933029675162) (lf 7231925394598193938444) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 8389369917) (lf 8707773037675025088580) (lf 8389369917) (lf 8389369917))) (node (node (lf 14429642887) (lf 8265123215508996046876) (lf 14429642887) (lf 14429642887)) (node (lf 2072765) (lf 882810542673657912) (lf 2072765) (lf 2072765)) (node (lf 942181) (lf 7305757411287486660628) (lf 942181) (lf 942181)) (lf 3293453)) (node (node (lf 121508719730837) (lf 123159932829786) (lf 121508719730837) (lf 121508719730837)) (node (lf 99740291233316286277107722) (lf 1044946177043005514) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 16712016101) (lf 990899676335603748) (lf 16712016101) (lf 16712016101)) (lf 3350935))) (node (node (node (lf 13355835527) (lf 3473791) (lf 13355835527) (lf 13355835527)) (node (lf 1548459) (lf 909804095509356556) (lf 1548459) (lf 1548459)) (node (lf 680005) (lf 8117414143935113560072) (lf 680005) (lf 680005)) (node (lf 16712130803) (lf 7305793459875714990136) (lf 16712130803) (lf 16712130803))) (node (node (lf 1224996691971784712) (lf 136347495284752) (lf 1224996691971784712) (lf 1224996691971784712)) (node (lf 171527639580696) (lf 127556167467044) (lf 171527639580696) (lf 171527639580696)) (node (lf 6510321693) (lf 8707709956493916209164) (lf 6510321693) (lf 6510321693)) (node (lf 115457138689183988937637950) (lf 990910678565617734) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 101715631349909) (lf 14630469678) (lf 101715631349909) (lf 101715631349909)) (node (lf 1663171) (lf 1004413780195098684) (lf 1663171) (lf 1663171)) (node (lf 1925283) (lf 8117459186528457113620) (lf 1925283) (lf 1925283)) (lf 3440925)) (node (node (lf 1319055) (lf 1117004865827897420) (lf 1319055) (lf 1319055)) (node (lf 59928551710789) (lf 120960775348316) (lf 59928551710789) (lf 59928551710789)) (node (lf 16040943819) (lf 129756868476964) (lf 16040943819) (lf 16040943819)) (lf 3342667)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3318163) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 10805813401) (lf 1004393985495842824) (lf 10805813401) (lf 10805813401)) (node (lf 112713566560397) (lf 7453115184498247565320) (lf 112713566560397) (lf 112713566560397)) (node (lf 15906676941) (lf 1062968270456193062) (lf 15906676941) (lf 15906676941))) (node (node (lf 1006739467) (lf 918823944650850332) (lf 1006739467) (lf 1006739467)) (node (lf 11289920815357227327522) (lf 1004400583371014164) (lf 11289920815357227327522) (lf 11289920815357227327522)) (node (lf 9076798002144061571222) (lf 1062968268442927112) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 1153058410315186360) (lf 7748515319844572790844) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 1677893651) (lf 100065759117336) (lf 1677893651) (lf 1677893651)) (node (lf 32439015923739) (lf 1044940128051331110) (lf 32439015923739) (lf 32439015923739)) (node (lf 1135030266232520860) (lf 1062968268711362572) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 8658034801) (lf 1062977069904658536) (lf 8658034801) (lf 8658034801))) (node (node (lf 10537361555) (lf 136351656640566) (lf 10537361555) (lf 10537361555)) (node (lf 127008023109831) (lf 1044942872669577284) (lf 127008023109831) (lf 127008023109831)) (node (lf 7449944167) (lf 909820588183601188) (lf 7449944167) (lf 7449944167)) (lf 3326247))) (node (node (node (lf 1089541) (lf 3309929) (lf 1089541) (lf 1089541)) (node (lf 1315106069256880132) (lf 122610043125768) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 12322920488879339945998) (lf 828737101985251336) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 13577380161132323242088) (lf 972892979642122282) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 7453250302387237781643) (lf 1135009369000796218) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 12617973938) (lf 1004423673115541524) (lf 12617973938) (lf 12617973938)) (node (lf 51133398212635) (lf 891789696731217932) (lf 51133398212635) (lf 51133398212635)) (node (lf 16846315707) (lf 8560280145480326545468) (lf 16846315707) (lf 16846315707))) (node (node (lf 3691192343) (lf 9297978754052024352796) (lf 3691192343) (lf 3691192343)) (node (lf 68723570860061) (lf 1062972119015325738) (lf 68723570860061) (lf 68723570860061)) (node (lf 12987084341976450695200) (lf 972868788909555732) (lf 12987084341976450695200) (lf 12987084341976450695200)) (lf 3326211)) (node (node (lf 85837127537679366701088780) (lf 119860458373196) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 1777801) (lf 990900776048754758) (lf 1777801) (lf 1777801)) (node (lf 9076870068535266164902) (lf 1044936275599491108) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3473719))) (node (node (node (lf 13221666949) (lf 3252619) (lf 13221666949) (lf 13221666949)) (node (lf 1908921) (lf 860280996711710732) (lf 1908921) (lf 1908921)) (node (lf 7718232147) (lf 7453286321284087955464) (lf 7718232147) (lf 7718232147)) (node (lf 16309182643) (lf 8560199075189475590194) (lf 16309182643) (lf 16309182643))) (node (node (lf 3154255887) (lf 16644333688) (lf 3154255887) (lf 3154255887)) (node (lf 101717107957911) (lf 108864469516324) (lf 101717107957911) (lf 101717107957911)) (node (lf 6510321755) (lf 7231952416195958210572) (lf 6510321755) (lf 6510321755)) (node (lf 141304224653533) (lf 8707809066472044118084) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 13745439023113) (lf 1116978477548830748) (lf 13745439023113) (lf 13745439023113)) (node (lf 516155) (lf 945860937456959544) (lf 516155) (lf 516155)) (node (lf 942115) (lf 8117414150532183326740) (lf 942115) (lf 942115)) (lf 3440913)) (node (node (lf 8117414157133615939732) (lf 136354475212896) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 120410282221707) (lf 118761350226002) (lf 120410282221707) (lf 120410282221707)) (node (lf 7449976939) (lf 945864778902454308) (lf 7449976939) (lf 7449976939)) (lf 3227973))) (node (node (node (lf 7305658333200028598407) (lf 1335363) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 15906349227) (lf 945832893937762316) (lf 15906349227) (lf 15906349227)) (node (lf 6241689621) (lf 7748515291257270468616) (lf 6241689621) (lf 6241689621)) (node (lf 16577880279) (lf 8117450199120411656248) (lf 16577880279) (lf 16577880279))) (node (node (lf 5570207763) (lf 13690830864) (lf 5570207763) (lf 5570207763)) (node (lf 1515703) (lf 860285396503117862) (lf 1515703) (lf 1515703)) (node (lf 8389369933) (lf 972885281047347212) (lf 8389369933) (lf 8389369933)) (node (lf 2105567) (lf 8707908146763358076998) (lf 2105567) (lf 2105567))) (node (node (lf 119309428007061) (lf 16912449582) (lf 119309428007061) (lf 119309428007061)) (node (lf 15369609413) (lf 891820491177246788) (lf 15369609413) (lf 15369609413)) (node (lf 1876069) (lf 8707773011286746021908) (lf 1876069) (lf 1876069)) (lf 3359007)) (node (node (lf 1269903) (lf 1117015860944175200) (lf 1269903) (lf 1269903)) (node (lf 59928551710733) (lf 127558315868264) (lf 59928551710733) (lf 59928551710733)) (node (lf 15772246187) (lf 7231889380094826070054) (lf 15772246187) (lf 15772246187)) (lf 3457359)))) (node (node (node (node (lf 1335429) (lf 3473761) (lf 1335429) (lf 1335429)) (node (lf 1335331) (lf 882810539452432392) (lf 1335331) (lf 1335331)) (node (lf 14832738501) (lf 8559919828922833928200) (lf 14832738501) (lf 14832738501)) (node (lf 7584211051) (lf 972878685990748202) (lf 7584211051) (lf 7584211051))) (node (node (lf 2885902347) (lf 1335342) (lf 2885902347) (lf 2885902347)) (node (lf 12282388627) (lf 1004410478975811604) (lf 12282388627) (lf 12282388627)) (node (lf 136904298930391) (lf 666609713080860684) (lf 136904298930391) (lf 136904298930391)) (node (lf 1153058409375531192) (lf 8707746011679214305340) (lf 1153058409375531192) (lf 1153058409375531192))) (node (node (lf 10182728842672787832836) (lf 119856968712216) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 94905178124558541550600218) (lf 882810541734133802) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 794719) (lf 747678904554389524) (lf 794719) (lf 794719)) (lf 17249050849)) (node (node (lf 12550627475) (lf 963870383332311094) (lf 12550627475) (lf 12550627475)) (node (lf 1630405) (lf 1062957271447494724) (lf 1630405) (lf 1630405)) (node (lf 7449927719) (lf 828760191729549348) (lf 7449927719) (lf 7449927719)) (lf 3326251))) (node (node (node (lf 4630585349) (lf 3260781) (lf 4630585349) (lf 4630585349)) (node (lf 10846928735012479320070) (lf 1044909887320743944) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 13893197967) (lf 909801896485879816) (lf 13893197967) (lf 13893197967)) (node (lf 1657395039200706664) (lf 8117414167024857743410) (lf 1657395039200706664) (lf 1657395039200706664))) (node (node (lf 15944059559941) (lf 13691805772) (lf 15944059559941) (lf 15944059559941)) (node (lf 1499191) (lf 1062930883168428052) (lf 1499191) (lf 1499191)) (node (lf 138003542139091) (lf 990868890009763852) (lf 138003542139091) (lf 138003542139091)) (node (lf 9298289549712696230074) (lf 7748524331441874059332) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 5838921751) (lf 10469900316) (lf 5838921751) (lf 5838921751)) (node (lf 173731159187484) (lf 1004411580500721714) (lf 173731159187484) (lf 173731159187484)) (node (lf 123709890961569) (lf 972875385979420692) (lf 123709890961569) (lf 123709890961569)) (lf 3178761)) (node (node (lf 121506572230805) (lf 138552156323916) (lf 121506572230805) (lf 121506572230805)) (node (lf 1663051) (lf 1062958376529264710) (lf 1663051) (lf 1663051)) (node (lf 1621357445551800420) (lf 118759872757796) (lf 1621357445551800420) (lf 1621357445551800420)) (lf 3359035))) (node (node (node (lf 2617319431) (lf 3219847) (lf 2617319431) (lf 2617319431)) (node (lf 58827831894059) (lf 860288693293219852) (lf 58827831894059) (lf 58827831894059)) (node (lf 133605092909203) (lf 7231952413996934955016) (lf 133605092909203) (lf 133605092909203)) (node (lf 991333) (lf 1062968271261499442) (lf 991333) (lf 991333))) (node (node (lf 13892706443) (lf 16912449603) (lf 13892706443) (lf 13892706443)) (node (lf 135801968418967) (lf 115461539381284) (lf 135801968418967) (lf 135801968418967)) (node (lf 6241869901) (lf 8117396131735627300876) (lf 6241869901) (lf 6241869901)) (node (lf 1153060609606779068) (lf 8560280149878373056580) (lf 1153060609606779068) (lf 1153060609606779068))) (node (node (lf 31338296188937) (lf 963870381587218478) (lf 31338296188937) (lf 31338296188937)) (node (lf 1564855) (lf 122610043519032) (lf 1564855) (lf 1564855)) (node (lf 1990885) (lf 7453367392674450538516) (lf 1990885) (lf 1990885)) (lf 3277077)) (node (node (lf 270363) (lf 138555109113976) (lf 270363) (lf 270363)) (node (lf 129207314768011) (lf 1004423677276291154) (lf 129207314768011) (lf 129207314768011)) (node (lf 7449960491) (lf 945866977925742628) (lf 7449960491) (lf 7449960491)) (lf 3211591))) (node (node (node (lf 1188959098322862084) (lf 548880) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 1941645) (lf 122610043158540) (lf 1941645) (lf 1941645)) (node (lf 1761367) (lf 8707745983091911983112) (lf 1761367) (lf 1761367)) (node (lf 16577650871) (lf 8707755016679445807160) (lf 16577650871) (lf 16577650871))) (node (node (lf 5570453523) (lf 16643981328) (lf 5570453523) (lf 5570453523)) (node (lf 16711622839) (lf 882810541465698342) (lf 16711622839) (lf 16711622839)) (node (lf 123709890977997) (lf 7453376395475658784780) (lf 123709890977997) (lf 123709890977997)) (node (lf 2056415) (lf 1044953874362597450) (lf 2056415) (lf 2056415))) (node (node (lf 7969822190145161576596) (lf 981897974504865838) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 1630279) (lf 909834883244310596) (lf 1630279) (lf 1630279)) (node (lf 7047258149) (lf 990910675210174484) (lf 7047258149) (lf 7047258149)) (lf 3522847)) (node (node (lf 1564823) (lf 105014501302310) (lf 1564823) (lf 1564823)) (node (lf 59929625468941) (lf 129757339123820) (lf 59929625468941) (lf 59929625468941)) (node (lf 62129722712141) (lf 7748515307749944885286) (lf 62129722712141) (lf 62129722712141)) (lf 3424597))))) (node (node (node (node (node (lf 155653) (lf 3473751) (lf 155653) (lf 155653)) (node (lf 1318945) (lf 1004379691844468744) (lf 1318945) (lf 1318945)) (node (lf 12249124504285601103884) (lf 1062977062656868447) (lf 12249124504285601103884) (lf 12249124504285601103884)) (node (lf 13429734148749317144652) (lf 7453376409769309945894) (lf 13429734148749317144652) (lf 13429734148749317144652))) (node (node (lf 10268778631) (lf 138546787147792) (lf 10268778631) (lf 10268778631)) (node (lf 11142328850567594852390) (lf 105013292859412) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 135804250415303) (lf 8560199052099731406856) (lf 135804250415303) (lf 135804250415303)) (node (lf 8658034793) (lf 990910677626093624) (lf 8658034793) (lf 8658034793))) (node (node (lf 12013723795) (lf 1008926169741606928) (lf 12013723795) (lf 12013723795)) (node (lf 16711622809) (lf 909832139229970470) (lf 16711622809) (lf 16711622809)) (node (lf 139103053766813) (lf 8117477196528920117260) (lf 139103053766813) (lf 139103053766813)) (node (lf 1958111) (lf 990910679370924114) (lf 1958111) (lf 1958111))) (node (node (lf 1946378259) (lf 102266795671606) (lf 1946378259) (lf 1946378259)) (node (lf 12027736550504384708614) (lf 118760410701892) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 827429) (lf 882796790993436708) (lf 827429) (lf 827429)) (lf 3309861))) (node (node (node (lf 1597575) (lf 3195235) (lf 1597575) (lf 1597575)) (node (lf 1368227) (lf 909832137216704520) (lf 1368227) (lf 1368227)) (node (lf 15906480269) (lf 6567707497755597504520) (lf 15906480269) (lf 15906480269)) (node (lf 7449927727) (lf 8117450191423830261802) (lf 7449927727) (lf 7449927727))) (node (node (lf 11476770955) (lf 7516569635) (lf 11476770955) (lf 11476770955)) (node (lf 133603213598867) (lf 909808494965243924) (lf 133603213598867) (lf 133603213598867)) (node (lf 16711950553) (lf 972858892767887372) (lf 16711950553) (lf 16711950553)) (node (lf 8255332411) (lf 8707773033276978577468) (lf 8255332411) (lf 8255332411))) (node (node (lf 10537345173) (lf 10469359644) (lf 10537345173) (lf 10537345173)) (node (lf 138001260109995) (lf 909832139498405930) (lf 138001260109995) (lf 138001260109995)) (node (lf 1827035) (lf 945837291111481364) (lf 1827035) (lf 1827035)) (lf 3195139)) (node (node (lf 8043618171440365453450) (lf 12483166266) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 15638143175) (lf 945864786217418822) (lf 15638143175) (lf 15638143175)) (node (lf 15638257863) (lf 846777889042399268) (lf 15638257863) (lf 15638257863)) (lf 3506479))) (node (node (node (lf 4630683653) (lf 3408241) (lf 4630683653) (lf 4630683653)) (node (lf 15503515783) (lf 666609717040283660) (lf 15503515783) (lf 15503515783)) (node (lf 1695949) (lf 7305658325498614562824) (lf 1695949) (lf 1695949)) (node (lf 7986896947) (lf 8117450195821876772914) (lf 7986896947) (lf 7986896947))) (node (node (lf 13758472331) (lf 14631067738) (lf 13758472331) (lf 13758472331)) (node (lf 65424767508519) (lf 122606955348004) (lf 65424767508519) (lf 65424767508519)) (node (lf 138003407855771) (lf 8117315066942334484492) (lf 138003407855771) (lf 138003407855771)) (node (lf 8658067517) (lf 972888583340376132) (lf 8658067517) (lf 8658067517))) (node (node (lf 12282159251) (lf 9150503880653881835548) (lf 12282159251) (lf 12282159251)) (node (lf 16980091067) (lf 1044940128856637490) (lf 16980091067) (lf 16980091067)) (node (lf 9445746397716005191840) (lf 8117396136133673811988) (lf 9445746397716005191840) (lf 9445746397716005191840)) (lf 3326217)) (node (node (lf 121508719763613) (lf 123159664394326) (lf 121508719763613) (lf 121508719763613)) (node (lf 99740291233317385855918146) (lf 118760812568650) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 16712016103) (lf 909834881834975268) (lf 16712016103) (lf 16712016103)) (lf 3277117))) (node (node (node (lf 10134560903) (lf 3383707) (lf 10134560903) (lf 10134560903)) (node (lf 15772115115) (lf 1004410478438940684) (lf 15772115115) (lf 15772115115)) (node (lf 8929206034056095482002) (lf 7231970428395444469768) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 7986896951) (lf 972880885953560632) (lf 7986896951) (lf 7986896951))) (node (node (lf 10035172900632860393480) (lf 10469212176) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 9076653868811560468630) (lf 120959097602084) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 68725718605853) (lf 972880883000770572) (lf 68725718605853) (lf 68725718605853)) (node (lf 1007735) (lf 972892981521170502) (lf 1007735) (lf 1007735))) (node (node (lf 119307280507029) (lf 13690830894) (lf 119307280507029) (lf 119307280507029)) (node (lf 680003) (lf 1062972119954849848) (lf 680003) (lf 680003)) (node (lf 1892547) (lf 8707745989688981749780) (lf 1892547) (lf 1892547)) (lf 3490073)) (node (node (lf 86441664369572614215221262) (lf 1008918474234003532) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 8634058124478159274122) (lf 1062964968028889170) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16846266603) (lf 990907372917112868) (lf 16846266603) (lf 16846266603)) (lf 3195211)))) (node (node (node (node (lf 548871) (lf 3391835) (lf 548871) (lf 548871)) (node (lf 2214797329) (lf 105012487553032) (lf 2214797329) (lf 2214797329)) (node (lf 13758980237) (lf 6789032397843495747592) (lf 13758980237) (lf 13758980237)) (node (lf 16980484331) (lf 972892979373686822) (lf 16980484331) (lf 16980484331))) (node (node (lf 1122437) (lf 13087473688) (lf 1122437) (lf 1122437)) (node (lf 32439284424723) (lf 860280997248581652) (lf 32439284424723) (lf 32439284424723)) (node (lf 135804116164759) (lf 8707809033486695284744) (lf 135804116164759) (lf 135804116164759)) (node (lf 141303956054201) (lf 8707908139066776682552) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 14161436819) (lf 85772107743256) (lf 14161436819) (lf 14161436819)) (node (lf 33539064422427) (lf 118760074952742) (lf 33539064422427) (lf 33539064422427)) (node (lf 139103053652125) (lf 8117513225325939146764) (lf 139103053652125) (lf 139103053652125)) (node (lf 8658067577) (lf 8707908153360427843666) (lf 8658067577) (lf 8658067577))) (node (node (lf 3959644179) (lf 119858981978166) (lf 3959644179) (lf 3959644179)) (node (lf 13893165191) (lf 990899676537126980) (lf 13893165191) (lf 13893165191)) (node (lf 15906676933) (lf 1062940778772611108) (lf 15906676933) (lf 15906676933)) (lf 3227943))) (node (node (node (lf 1335443) (lf 3178857) (lf 1335443) (lf 1335443)) (node (lf 160535408844834) (lf 1004418174752014344) (lf 160535408844834) (lf 160535408844834)) (node (lf 8707854107422429315212) (lf 972858892499451912) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 131407344877774) (lf 972886382572257322) (lf 131407344877774) (lf 131407344877774))) (node (node (lf 11476885643) (lf 13087719478) (lf 11476885643) (lf 11476885643)) (node (lf 12685041813) (lf 1004418175557320724) (lf 12685041813) (lf 12685041813)) (node (lf 1794139) (lf 747674506507878412) (lf 1794139) (lf 1794139)) (node (lf 16980599003) (lf 990910677894529084) (lf 16980599003) (lf 16980599003))) (node (node (lf 1237015) (lf 85769423536156) (lf 1237015) (lf 1237015)) (node (lf 9224227824150619963546) (lf 1004423674591936554) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1585337444088922204) (lf 6936723450620822208532) (lf 1585337444088922204) (lf 1585337444088922204)) (lf 3285391)) (node (node (lf 33537050976269) (lf 1116994970223247418) (lf 33537050976269) (lf 33537050976269)) (node (lf 1613961) (lf 118760544133190) (lf 1613961) (lf 1613961)) (node (lf 16577781959) (lf 945857082320945188) (lf 16577781959) (lf 16577781959)) (lf 3277107))) (node (node (node (lf 13221568645) (lf 3539313) (lf 13221568645) (lf 13221568645)) (node (lf 1908903) (lf 122604942032908) (lf 1908903) (lf 1908903)) (node (lf 15034073292) (lf 972870987127537672) (lf 15034073292) (lf 15034073292)) (node (lf 16577880243) (lf 972886383109128242) (lf 16577880243) (lf 16577880243))) (node (node (lf 918820095354028164) (lf 1335408) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 93696104730989123407855638) (lf 107764957872164) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 9224371956933029609626) (lf 972875385442549772) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 68726792364093) (lf 972892981386952772) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 14429905047) (lf 9298140883638609985564) (lf 14429905047) (lf 14429905047)) (node (lf 16980091037) (lf 1004410481391730744) (lf 16980091037) (lf 16980091037)) (node (lf 876647) (lf 7453331363877431509012) (lf 876647) (lf 876647)) (lf 3326221)) (node (node (lf 121508719730829) (lf 14630649946) (lf 121508719730829) (lf 121508719730829)) (node (lf 99740291233317385788735498) (lf 1062960575552520266) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1908965) (lf 1044942872669356068) (lf 1908965) (lf 1908965)) (lf 3547567))) (node (node (node (lf 11208417415) (lf 3506559) (lf 11208417415) (lf 11208417415)) (node (lf 1400973) (lf 909832137485139980) (lf 1400973) (lf 1400973)) (node (lf 5570600981) (lf 8707709954294892953608) (lf 5570600981) (lf 5570600981)) (node (lf 16712130791) (lf 7453367412465659838520) (lf 16712130791) (lf 16712130791))) (node (node (lf 1224996691971768328) (lf 12214255632) (lf 1224996691971768328) (lf 1224996691971768328)) (node (lf 171531867463734) (lf 129755190755364) (lf 171531867463734) (lf 171531867463734)) (node (lf 68725987057741) (lf 7305793435686459179020) (lf 68725987057741) (lf 68725987057741)) (node (lf 2105595) (lf 1044953874094161990) (lf 2105595) (lf 2105595))) (node (node (lf 119307817394325) (lf 15033172014) (lf 119307817394325) (lf 119307817394325)) (node (lf 1728707) (lf 945860937725395004) (lf 1728707) (lf 1728707)) (node (lf 1990851) (lf 8707754996888236507156) (lf 1990851) (lf 1990851)) (lf 3473693)) (node (node (lf 1564833) (lf 1135019264605814860) (lf 1564833) (lf 1564833)) (node (lf 42336231399437) (lf 122610312216668) (lf 42336231399437) (lf 42336231399437)) (node (lf 16040943787) (lf 1044956066809085988) (lf 16040943787) (lf 16040943787)) (lf 3375437)))) (node (node (node (node (lf 1106053) (lf 3375457) (lf 1106053) (lf 1106053)) (node (lf 15100813469) (lf 860280996443275272) (lf 15100813469) (lf 15100813469)) (node (lf 130306960629963) (lf 7748263089678137262088) (lf 130306960629963) (lf 130306960629963)) (node (lf 16980484301) (lf 8707854085975643488294) (lf 16980484301) (lf 16980484301))) (node (node (lf 1812045835) (lf 85769423708188) (lf 1812045835) (lf 1812045835)) (node (lf 11289920813158002606098) (lf 1004403881905946644) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 9076798002144061472918) (lf 8560280116893024223240) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 1153058410315055288) (lf 972885284268572732) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 1946329107) (lf 102264782405656) (lf 1946329107) (lf 1946329107)) (node (lf 67623924949035) (lf 1062954526560845862) (lf 67623924949035) (lf 67623924949035)) (node (lf 9298167940976811278492) (lf 8560280119092047478796) (lf 9298167940976811278492) (lf 9298167940976811278492)) (node (lf 8658034785) (lf 8707908158857985982556) (lf 8658034785) (lf 8658034785))) (node (node (lf 10537361547) (lf 138550679928886) (lf 10537361547) (lf 10537361547)) (node (lf 118211393151111) (lf 1044957722250641476) (lf 118211393151111) (lf 118211393151111)) (node (lf 7986815079) (lf 945849385739436068) (lf 7986815079) (lf 7986815079)) (lf 3162411))) (node (node (node (lf 872488965) (lf 3342697) (lf 872488965) (lf 872488965)) (node (lf 1368103) (lf 990896930509520904) (lf 1368103) (lf 1368103)) (node (lf 12322920488879339913230) (lf 846751500763168776) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 1657386792662171752) (lf 990910676686569514) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 1155085) (lf 13690830883) (lf 1155085) (lf 1155085)) (node (lf 12349489300) (lf 1044940126843371540) (lf 12349489300) (lf 12349489300)) (node (lf 104576584825608357357961242) (lf 909804095509135372) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 16846250203) (lf 8707854098070271393852) (lf 16846250203) (lf 16846250203))) (node (node (lf 5838675991) (lf 112160655638556) (lf 5838675991) (lf 5838675991)) (node (lf 173726931304476) (lf 882810542271004722) (lf 173726931304476) (lf 173726931304476)) (node (lf 1585337444088922144) (lf 6936741465019331723284) (lf 1585337444088922144) (lf 1585337444088922144)) (lf 3350935)) (node (node (lf 85837127663781805736280084) (lf 123158993305676) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 1908873) (lf 1004423676470984774) (lf 1908873) (lf 1908873)) (node (lf 1908841) (lf 1062950674377408548) (lf 1908841) (lf 1908841)) (lf 3506487))) (node (node (node (lf 882786900221427845) (lf 3424633) (lf 882786900221427845) (lf 882786900221427845)) (node (lf 1908873) (lf 765688908842614796) (lf 1908873) (lf 1908873)) (node (lf 63227757748243) (lf 972875385174114312) (lf 63227757748243) (lf 63227757748243)) (node (lf 1126035163082014898) (lf 972892980178993202) (lf 1126035163082014898) (lf 1126035163082014898))) (node (node (lf 5301739535) (lf 16643981379) (lf 5301739535) (lf 5301739535)) (node (lf 135802102669491) (lf 122608834625572) (lf 135802102669491) (lf 135802102669491)) (node (lf 53332555817037) (lf 7453313345080875483148) (lf 53332555817037) (lf 53332555817037)) (node (lf 139104127525053) (lf 990910678431400004) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 31337759301641) (lf 9298275991627431346204) (lf 31337759301641) (lf 31337759301641)) (node (lf 516151) (lf 1004418177973239864) (lf 516151) (lf 516151)) (node (lf 106994141370981130044981282) (lf 8560136008302017871892) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3457297)) (node (node (lf 8117414157133615939724) (lf 138553498501216) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 129206375243915) (lf 118761349439570) (lf 129206375243915) (lf 129206375243915)) (node (lf 8255283307) (lf 118760543928356) (lf 8255283307) (lf 8255283307)) (lf 3293509))) (node (node (node (lf 1122313) (lf 89620666875920) (lf 1122313) (lf 1122313)) (node (lf 15906201741) (lf 118756651556876) (lf 15906201741) (lf 15906201741)) (node (lf 761877) (lf 972885280778911752) (lf 761877) (lf 761877)) (node (lf 16577880247) (lf 8560172056890246201400) (lf 16577880247) (lf 16577880247))) (node (node (lf 3422740499) (lf 13825064976) (lf 3422740499) (lf 3422740499)) (node (lf 12416639129) (lf 1004400584578973734) (lf 12416639129) (lf 12416639129)) (node (lf 6241755165) (lf 8117450174931155845132) (lf 6241755165) (lf 6241755165)) (node (lf 2105535) (lf 972892981789605962) (lf 2105535) (lf 2105535))) (node (node (lf 119309428072601) (lf 1008918473160097838) (lf 119309428072601) (lf 119309428072601)) (node (lf 13758931077) (lf 891820484734795844) (lf 13758931077) (lf 13758931077)) (node (lf 7315726437) (lf 972892978165727252) (lf 7315726437) (lf 7315726437)) (lf 3440927)) (node (node (lf 1564827) (lf 9298276029010826690656) (lf 1564827) (lf 1564827)) (node (lf 59929625468997) (lf 129756868476991) (lf 59929625468997) (lf 59929625468997)) (node (lf 9224444023324234301610) (lf 7231925408891845099558) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3490127)))) (node (node (node (node (lf 1597573) (lf 3490145) (lf 1597573) (lf 1597573)) (node (lf 303139) (lf 882780300131205128) (lf 303139) (lf 303139)) (node (lf 15906480325) (lf 8707493781512778776584) (lf 15906480325) (lf 15906480325)) (node (lf 7584211047) (lf 7231970447087142141994) (lf 7584211047) (lf 7584211047))) (node (node (lf 5033385995) (lf 548910) (lf 5033385995) (lf 5033385995)) (node (lf 16308953267) (lf 891817739512496148) (lf 16308953267) (lf 16308953267)) (node (lf 123709622509721) (lf 6789068428839538032652) (lf 123709622509721) (lf 123709622509721)) (node (lf 2056315) (lf 972886383780216892) (lf 2056315) (lf 2056315))) (node (node (lf 86321931657363) (lf 123155503644696) (lf 86321931657363) (lf 86321931657363)) (node (lf 94905178124557991190806554) (lf 882798991828877354) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 778331) (lf 828743699055018004) (lf 778331) (lf 778331)) (lf 17249018081)) (node (node (lf 14698111123) (lf 9298122883533751631926) (lf 14698111123) (lf 14698111123)) (node (lf 14564253893) (lf 1062972120760156228) (lf 14564253893) (lf 14564253893)) (node (lf 7986798631) (lf 882803388063301668) (lf 7986798631) (lf 7986798631)) (lf 3359023))) (node (node (node (lf 1409392645) (lf 3309933) (lf 1409392645) (lf 1409392645)) (node (lf 10847144907794593103878) (lf 1062954524547579912) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 16040714439) (lf 945830694041714696) (lf 16040714439) (lf 16040714439)) (node (lf 1990771) (lf 8707709977384637136946) (lf 1990771) (lf 1990771))) (node (node (lf 42333143965709) (lf 13825761358) (lf 42333143965709) (lf 42333143965709)) (node (lf 31339772796967) (lf 1062972117538930708) (lf 31339772796967) (lf 31339772796967)) (node (lf 121510733439131) (lf 1062926485121433612) (lf 121510733439131) (lf 121510733439131)) (node (lf 2072701) (lf 972886384317087812) (lf 2072701) (lf 2072701))) (node (node (lf 10268893331) (lf 136349911810076) (lf 10268893331) (lf 10268893331)) (node (lf 1548475) (lf 909832140035276850) (lf 1548475) (lf 1548475)) (node (lf 17248821469) (lf 7231952420594004721684) (lf 17248821469) (lf 17248821469)) (lf 3211529)) (node (node (lf 121506572230797) (lf 123159127523406) (lf 121506572230797) (lf 121506572230797)) (node (lf 50033081294923) (lf 1062958370959122502) (lf 50033081294923) (lf 50033081294923)) (node (lf 1621361843598311524) (lf 990895278289027108) (lf 1621361843598311524) (lf 1621361843598311524)) (lf 3391803))) (node (node (node (lf 4764803079) (lf 3391869) (lf 4764803079) (lf 4764803079)) (node (lf 10994520702000933650442) (lf 1004403881369075724) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 1089990970954113218) (lf 7748461248061741924360) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 1675407239156744292) (lf 8560280139982768406578) (lf 1675407239156744292) (lf 1675407239156744292))) (node (node (lf 13892706439) (lf 16913031292) (lf 13892706439) (lf 13892706439)) (node (lf 7010591510958326464662) (lf 122609640030244) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 8389369947) (lf 8560117989505461846028) (lf 8389369947) (lf 8389369947)) (node (lf 9445872513899808129212) (lf 8707854102468317904964) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 10330320810210796666888) (lf 12482723886) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 1597507) (lf 990896933730746424) (lf 1597507) (lf 1597507)) (node (lf 1876163) (lf 7748515297854340235284) (lf 1876163) (lf 1876163)) (lf 3293461)) (node (node (lf 270351) (lf 8043708269816829296716) (lf 270351) (lf 270351)) (node (lf 8634058124478226456770) (lf 1044950575089516626) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 8255266891) (lf 118760812396580) (lf 8255266891) (lf 8255266891)) (lf 3227975))) (node (node (node (lf 1188963496369373188) (lf 1597456) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 129754989936780) (lf 990896930777956364) (lf 129754989936780) (lf 129754989936780)) (node (lf 12618104422856248672278) (lf 7453376393276635529224) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 9150697582724241866934) (lf 972888582535069752) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 10134659219) (lf 16912449552) (lf 10134659219) (lf 10134659219)) (node (lf 136901614297241) (lf 882796792805621798) (lf 136901614297241) (lf 136901614297241)) (node (lf 139103322218715) (lf 972886380558991372) (lf 139103322218715) (lf 139103322218715)) (node (lf 2056383) (lf 1062968272872112202) (lf 2056383) (lf 2056383))) (node (node (lf 7969822186296669536392) (lf 1008919572671741998) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 56630687948871) (lf 1004413780731969604) (lf 56630687948871) (lf 56630687948871)) (node (lf 893029) (lf 1044953870738718740) (lf 893029) (lf 893029)) (lf 3178789)) (node (node (lf 1826967) (lf 107764958093380) (lf 1826967) (lf 1826967)) (node (lf 12249124504285601153092) (lf 1044956072647655516) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 68727060930661) (lf 972885282792177702) (lf 68727060930661) (lf 68727060930661)) (lf 3539285))))) (node (node (node (node (node (lf 548869) (lf 3490135) (lf 548869) (lf 548869)) (node (lf 2214830105) (lf 860268901815189512) (lf 2214830105) (lf 2214830105)) (node (lf 13758980293) (lf 5460866824533992112136) (lf 13758980293) (lf 13758980293)) (node (lf 13429788193594314408012) (lf 972886382303821862) (lf 13429788193594314408012) (lf 13429788193594314408012))) (node (node (lf 1122439) (lf 10200834072) (lf 1122439) (lf 1122439)) (node (lf 11142328850567594852366) (lf 122605478903828) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 119311441649815) (lf 8707773004689676255240) (lf 119311441649815) (lf 119311441649815)) (node (lf 8121032761) (lf 1044953873154637880) (lf 8121032761) (lf 8121032761))) (node (node (lf 14161207443) (lf 1135026961187029008) (lf 14161207443) (lf 14161207443)) (node (lf 1531963) (lf 1004413778718703654) (lf 1531963) (lf 1531963)) (node (lf 139103322218701) (lf 8560199054298754662412) (lf 139103322218701) (lf 139103322218701)) (node (lf 1958079) (lf 1044953874899468370) (lf 1958079) (lf 1958079))) (node (node (lf 1946378251) (lf 9150422830154240180278) (lf 1946378251) (lf 1946378251)) (node (lf 98531217821735768159698950) (lf 118760409915460) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 6778560549) (lf 891803990382395428) (lf 6778560549) (lf 6778560549)) (lf 3326245))) (node (node (node (lf 1204363) (lf 3228003) (lf 1204363) (lf 1204363)) (node (lf 1400995) (lf 1004413776705437704) (lf 1400995) (lf 1400995)) (node (lf 130306960629957) (lf 6936642379230459625480) (lf 130306960629957) (lf 130306960629957)) (node (lf 7449731119) (lf 8560172049193664806954) (lf 7449731119) (lf 7449731119))) (node (node (lf 13624254603) (lf 7516741678) (lf 13624254603) (lf 13624254603)) (node (lf 8929061901273685835922) (lf 1004413777510744084) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 15101272217) (lf 8117234002149041668108) (lf 15101272217) (lf 15101272217)) (node (lf 8255135803) (lf 972892980850081852) (lf 8255135803) (lf 8255135803))) (node (node (lf 10268876933) (lf 918820090991198236) (lf 10268876933) (lf 10268876933)) (node (lf 7010609527555859234970) (lf 1004413778987139114) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 1827031) (lf 118757188206612) (lf 1827031) (lf 1827031)) (lf 3219847)) (node (node (lf 1286173) (lf 136351925076026) (lf 1286173) (lf 1286173)) (node (lf 14564253833) (lf 945864779774967878) (lf 14564253833) (lf 14564253833)) (node (lf 15638257831) (lf 882806686598234148) (lf 15638257831) (lf 15638257831)) (lf 3522863))) (node (node (node (lf 4630814725) (lf 3457393) (lf 4630814725) (lf 4630814725)) (node (lf 1035927981061849222) (lf 1004384090159480844) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 15101190349) (lf 972868788104249352) (lf 15101190349) (lf 15101190349)) (node (lf 8255332403) (lf 8560172053591711318066) (lf 8255332403) (lf 8255332403))) (node (node (lf 10537246853) (lf 14631329882) (lf 10537246853) (lf 10537246853)) (node (lf 65424767508503) (lf 105015306240036) (lf 65424767508503) (lf 65424767508503)) (node (lf 9224371956933029675210) (lf 7231889365801174908940) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 8389501021) (lf 8117477227315245695044) (lf 8389501021) (lf 8389501021))) (node (node (lf 14429642899) (lf 9298077833243826683932) (lf 14429642899) (lf 14429642899)) (node (lf 139100906021021) (lf 1062954527366152242) (lf 139100906021021) (lf 139100906021021)) (node (lf 843877) (lf 8707691946493453205524) (lf 843877) (lf 843877)) (lf 3178765)) (node (node (lf 103914386137229) (lf 14362214486) (lf 103914386137229) (lf 103914386137229)) (node (lf 99739700883462732043010058) (lf 122610043666506) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 1908967) (lf 945863679390810148) (lf 1908967) (lf 1908967)) (lf 3309885))) (node (node (node (lf 11208302727) (lf 3408255) (lf 11208302727) (lf 11208302727)) (node (lf 15771984011) (lf 891817738975625228) (lf 15771984011) (lf 15771984011)) (node (lf 6241804357) (lf 7305757404690416893960) (lf 6241804357) (lf 6241804357)) (node (lf 7986798647) (lf 8117414170323392626744) (lf 7986798647) (lf 7986798647))) (node (node (lf 1224988445433233416) (lf 376848) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 1515577) (lf 120952655151140) (lf 1515577) (lf 1515577)) (node (lf 6510321741) (lf 8117414146134136815628) (lf 6510321741) (lf 6510321741)) (node (lf 1007727) (lf 8117513257211776352326) (lf 1007727) (lf 1007727))) (node (node (lf 119309428007063) (lf 13825065006) (lf 119309428007063) (lf 119309428007063)) (node (lf 1614019) (lf 882810542942093372) (lf 1614019) (lf 1614019)) (node (lf 1990891) (lf 7748524305053594992660) (lf 1990891) (lf 1990891)) (lf 3375389)) (node (node (lf 1319067) (lf 9150593979034708475980) (lf 1319067) (lf 1319067)) (node (lf 1679437) (lf 1062972121699680338) (lf 1679437) (lf 1679437)) (node (lf 15906726091) (lf 120960775323684) (lf 15906726091) (lf 15906726091)) (lf 3244363)))) (node (node (node (node (lf 155659) (lf 3440987) (lf 155659) (lf 155659)) (node (lf 6509830169) (lf 122604673597448) (lf 6509830169) (lf 6509830169)) (node (lf 121509793849541) (lf 6936606350433440595976) (lf 121509793849541) (lf 121509793849541)) (node (lf 15906726093) (lf 990910676418134054) (lf 15906726093) (lf 15906726093))) (node (node (lf 1253513) (lf 10940022812) (lf 1253513) (lf 1253513)) (node (lf 63225878437907) (lf 1004396185324437524) (lf 63225878437907) (lf 63225878437907)) (node (lf 9076798002144061571270) (lf 990910674404868104) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 136904835801273) (lf 7305793462074738245692) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 1220629) (lf 10200924184) (lf 1220629) (lf 1220629)) (node (lf 67624059232299) (lf 122610043371558) (lf 67624059232299) (lf 67624059232299)) (node (lf 1135030266232520908) (lf 990910674673303564) (lf 1135030266232520908) (lf 1135030266232520908)) (node (lf 8658067569) (lf 1044956074325377116) (lf 8658067569) (lf 8658067569))) (node (node (lf 3959644171) (lf 123157516910646) (lf 3959644171) (lf 3959644171)) (node (lf 15503909063) (lf 1004423676336767044) (lf 15503909063) (lf 15503909063)) (node (lf 129757943210180) (lf 828755793682972708) (lf 129757943210180) (lf 129757943210180)) (lf 3260711))) (node (node (node (lf 1597587) (lf 3211625) (lf 1597587) (lf 1597587)) (node (lf 1315106069256880132) (lf 118760074706952) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 1695823) (lf 8117233999950018412552) (lf 1695823) (lf 1695823)) (node (lf 62129856946281) (lf 8117459198623085019178) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 13624369291) (lf 12483584058) (lf 13624369291) (lf 13624369291)) (node (lf 12685090965) (lf 118760074805268) (lf 12685090965) (lf 12685090965)) (node (lf 51133398278219) (lf 828739301008506892) (lf 51133398278219) (lf 51133398278219)) (node (lf 16980598971) (lf 1044953873423073340) (lf 16980598971) (lf 16980598971))) (node (node (lf 1677910035) (lf 100066027552796) (lf 1677910035) (lf 1677910035)) (node (lf 9224227823600260169882) (lf 1044940128319766570) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1585320401457348640) (lf 7231871355800711905300) (lf 1585320401457348640) (lf 1585320401457348640)) (lf 3293443)) (node (node (lf 51129237020685) (lf 113263388508236) (lf 51129237020685) (lf 51129237020685)) (node (lf 15638143173) (lf 122610043633734) (lf 15638143173) (lf 15638143173)) (node (lf 16577781927) (lf 118759604289572) (lf 16577781927) (lf 16577781927)) (lf 3326259))) (node (node (node (lf 10000375941) (lf 3277173) (lf 10000375941) (lf 10000375941)) (node (lf 12416508041) (lf 860278797688422412) (lf 12416508041) (lf 12416508041)) (node (lf 1728595) (lf 8707628889501600137224) (lf 1728595) (lf 1728595)) (node (lf 16846315731) (lf 8117459203021131530290) (lf 16846315731) (lf 16846315731))) (node (node (lf 1171471) (lf 1597552) (lf 1171471) (lf 1171471)) (node (lf 93696104730989123407757334) (lf 107758515421220) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 9224371956382669815962) (lf 8117369110137863028748) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 114852675792889672121417788) (lf 8117513256112264724548) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 7896026202252887867526) (lf 9150593952646429409308) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 16980091037) (lf 891817741928415288) (lf 16980091037) (lf 16980091037)) (node (lf 942183) (lf 7748479269057321205780) (lf 942183) (lf 942183)) (lf 3375377)) (node (node (lf 6936696433977169445004) (lf 138553095848026) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 120410416455883) (lf 1062960569982378058) (lf 120410416455883) (lf 120410416455883)) (node (lf 2040041) (lf 1062957271447273508) (lf 2040041) (lf 2040041)) (lf 3178821))) (node (node (node (lf 13355901063) (lf 3539327) (lf 13355901063) (lf 13355901063)) (node (lf 1941675) (lf 909804096918732812) (lf 1941675) (lf 1941675)) (node (lf 679957) (lf 7305793433487435923464) (lf 679957) (lf 679957)) (node (lf 16712130775) (lf 7748515317645549535288) (lf 16712130775) (lf 16712130775))) (node (node (lf 1204243) (lf 1135007169977434128) (lf 1204243) (lf 1204243)) (node (lf 1405189058262908952) (lf 129757338239012) (lf 1405189058262908952) (lf 1405189058262908952)) (node (lf 53332555702301) (lf 7453367388276404027404) (lf 53332555702301) (lf 53332555702301)) (node (lf 2105591) (lf 1062968272603676742) (lf 2105591) (lf 2105591))) (node (node (lf 101715094446217) (lf 917550) (lf 101715094446217) (lf 101715094446217)) (node (lf 1613893) (lf 118760075132988) (lf 1613893) (lf 1613893)) (node (lf 1990819) (lf 972888580119150612) (lf 1990819) (lf 1990819)) (lf 3490077)) (node (node (lf 1826977) (lf 9298276018015710412876) (lf 1826977) (lf 1826977)) (node (lf 59929625469003) (lf 127557845901416) (lf 59929625469003) (lf 59929625469003)) (node (lf 16846250187) (lf 1062970465587003428) (lf 16846250187) (lf 16846250187)) (lf 3391821)))) (node (node (node (node (lf 1138821) (lf 3408225) (lf 1138821) (lf 1138821)) (node (lf 15100813465) (lf 860285394489851912) (lf 15100813465) (lf 15100813465)) (node (lf 121509793849485) (lf 972854494452875272) (lf 121509793849485) (lf 121509793849485)) (node (lf 1135037413930598604) (lf 8707908129171172032550) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 2885787659) (lf 1134992876326379548) (lf 2885787659) (lf 2885787659)) (node (lf 11289920815357025861650) (lf 882810540257738772) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 9076798001593970114710) (lf 8707854069482969071624) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1121531562716496056) (lf 8117450201319434911804) (lf 1121531562716496056) (lf 1121531562716496056))) (node (node (lf 15944596496389) (lf 112160387203096) (lf 15944596496389) (lf 15944596496389)) (node (lf 67623924949019) (lf 1062972118746890278) (lf 67623924949019) (lf 67623924949019)) (node (lf 1135028616763637916) (lf 8707854071681992327180) (lf 1135028616763637916) (lf 1135028616763637916)) (lf 8657969249)) (node (node (lf 12550643867) (lf 7896125297933001785398) (lf 12550643867) (lf 12550643867)) (node (lf 127008023044231) (lf 1062957271447273535) (lf 127008023044231) (lf 127008023044231)) (node (lf 7047274567) (lf 118758664650788) (lf 7047274567) (lf 7047274567)) (lf 3244331))) (node (node (node (lf 1409359877) (lf 3178861) (lf 1409359877) (lf 1409359877)) (node (lf 30239724199943) (lf 990866691188293640) (lf 30239724199943) (lf 30239724199943)) (node (lf 13893198023) (lf 882780298319003656) (lf 13893198023) (lf 13893198023)) (node (lf 1657395039200723052) (lf 1044953872215113770) (lf 1657395039200723052) (lf 1657395039200723052))) (node (node (lf 15944059559947) (lf 13691543628) (lf 15944059559947) (lf 15944059559947)) (node (lf 12617924756) (lf 1044957719029415956) (lf 12617924756) (lf 12617924756)) (node (lf 104576584825608357357895706) (lf 945832893064970252) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 16846250171) (lf 8707908141265799938108) (lf 16846250171) (lf 16846250171))) (node (node (lf 3691175955) (lf 113260167282716) (lf 3691175955) (lf 3691175955)) (node (lf 173731159187514) (lf 1004410480989077554) (lf 173731159187514) (lf 173731159187514)) (node (lf 15101305049) (lf 7231889370199221420052) (lf 15101305049) (lf 15101305049)) (lf 3482023)) (node (node (lf 85837127663781805736280076) (lf 13691125836) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 15638143113) (lf 1044943978019749958) (lf 15638143113) (lf 15638143113)) (node (lf 66528037642343) (lf 882808885621522468) (lf 66528037642343) (lf 66528037642343)) (lf 3522871))) (node (node (node (lf 1105927) (lf 3449251) (lf 1105927) (lf 1105927)) (node (lf 127555698213000) (lf 860285394758287372) (lf 127555698213000) (lf 127555698213000)) (node (lf 133605361377491) (lf 8707664918298619166728) (lf 133605361377491) (lf 133605361377491)) (node (lf 991347) (lf 990910677223440434) (lf 991347) (lf 991347))) (node (node (lf 3154239499) (lf 16644595832) (lf 3154239499) (lf 3154239499)) (node (lf 100617327796375) (lf 111063492804644) (lf 100617327796375) (lf 100617327796375)) (node (lf 68725987057755) (lf 7748461250260765179916) (lf 68725987057755) (lf 68725987057755)) (node (lf 1153060609606910172) (lf 1044953873959944260) (lf 1153060609606910172) (lf 1153060609606910172))) (node (node (lf 18143619751945) (lf 12214255662) (lf 18143619751945) (lf 18143619751945)) (node (lf 516143) (lf 118759604346936) (lf 516143) (lf 516143)) (node (lf 1892581) (lf 8707709960891962720276) (lf 1892581) (lf 1892581)) (lf 3490065)) (node (node (lf 8117414155484147122316) (lf 16643981424) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 129207314800843) (lf 122610043732050) (lf 129207314800843) (lf 129207314800843)) (node (lf 7315742795) (lf 990900775847247908) (lf 7315742795) (lf 7315742795)) (lf 3342661))) (node (node (node (lf 13745036271623) (lf 102265520603152) (lf 13745036271623) (lf 13745036271623)) (node (lf 1548429) (lf 118760074739724) (lf 1548429) (lf 1548429)) (node (lf 565269) (lf 8117450172732132589576) (lf 565269) (lf 565269)) (node (lf 16577781975) (lf 8707746009480191049784) (lf 16577781975) (lf 16577781975))) (node (node (lf 3422773267) (lf 15033171984) (lf 3422773267) (lf 3422773267)) (node (lf 16711622839) (lf 860288695038050342) (lf 16711622839) (lf 16711622839)) (node (lf 8389369885) (lf 8560172032700990390284) (lf 8389369885) (lf 8389369885)) (node (lf 2056439) (lf 8117513259410799607882) (lf 2056439) (lf 2056439))) (node (node (lf 6789122479188201341064) (lf 1135019264605519918) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 15369543813) (lf 1004411581708681284) (lf 15369543813) (lf 15369543813)) (node (lf 860261) (lf 8117513229723985657876) (lf 860261) (lf 860261)) (lf 3473695)) (node (node (lf 1826971) (lf 1135043453861691504) (lf 1826971) (lf 1826971)) (node (lf 51132458639373) (lf 129756869156972) (lf 51132458639373) (lf 51132458639373)) (node (lf 1941613) (lf 8117414160427787976742) (lf 1941613) (lf 1941613)) (lf 3539279)))) (node (node (node (node (lf 1138823) (lf 3514795) (lf 1138823) (lf 1138823)) (node (lf 319523) (lf 1004410478170505224) (lf 319523) (lf 319523)) (node (lf 13758931085) (lf 666607514057605128) (lf 13758931085) (lf 13758931085)) (node (lf 7584211023) (lf 7305793452179133595690) (lf 7584211023) (lf 7584211023))) (node (node (lf 5033517067) (lf 1597486) (lf 5033517067) (lf 5033517067)) (node (lf 12550824083) (lf 891794096455729172) (lf 12550824083) (lf 12550824083)) (node (lf 16711885015) (lf 6936642381429482881036) (lf 16711885015) (lf 16711885015)) (node (lf 8389615707) (lf 8117459208518689669180) (lf 8389615707) (lf 8389615707))) (node (node (lf 10268876947) (lf 10201464856) (lf 10268876947) (lf 10268876947)) (node (lf 103916399648923) (lf 1004410480452206634) (lf 103916399648923) (lf 103916399648923)) (node (lf 778327) (lf 846758097832935444) (lf 778327) (lf 778327)) (lf 141304157634784)) (node (node (lf 12550627467) (lf 112162668904506) (lf 12550627467) (lf 12550627467)) (node (lf 1777863) (lf 909835989198389318) (lf 1777863) (lf 1777863)) (node (lf 6912794663) (lf 909824986230177828) (lf 6912794663) (lf 6912794663)) (lf 3408175))) (node (node (node (lf 2483134469) (lf 3342701) (lf 2483134469) (lf 2483134469)) (node (lf 10847144912192639614982) (lf 1062924286098661384) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 13893165199) (lf 118756382900232) (lf 13893165199) (lf 13893165199)) (node (lf 1007731) (lf 7305793456577180106802) (lf 1007731) (lf 1007731))) (node (node (lf 9887797105876965343236) (lf 13826023502) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 31339772796951) (lf 105014500835364) (lf 31339772796951) (lf 31339772796951)) (node (lf 138003542139083) (lf 7231871351402665394188) (lf 138003542139083) (lf 138003542139083)) (node (lf 8389615725) (lf 8117459212916736180292) (lf 8389615725) (lf 8389615725))) (node (node (lf 10268893319) (lf 138548935098396) (lf 10268893319) (lf 10268893319)) (node (lf 12685107357) (lf 945860937054306354) (lf 12685107357) (lf 12685107357)) (node (lf 15101304993) (lf 7453313349478921994260) (lf 15101304993) (lf 15101304993)) (lf 3227913)) (node (node (lf 88521223348365) (lf 13825343566) (lf 88521223348365) (lf 88521223348365)) (node (lf 58829174317131) (lf 1062972120894373958) (lf 58829174317131) (lf 58829174317131)) (node (lf 1621361844068098150) (lf 1044938474622779428) (lf 1621361844068098150) (lf 1621361844068098150)) (lf 3506491))) (node (node (node (lf 2617434119) (lf 3416479) (lf 2617434119) (lf 2617434119)) (node (lf 10994736874783047434250) (lf 846753702135431180) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 981902380672499858) (lf 972878683709046792) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 8121147479) (lf 7231970454783723536440) (lf 8121147479) (lf 8121147479))) (node (node (lf 113259295359110) (lf 1135019264605519907) (lf 113259295359110) (lf 113259295359110)) (node (lf 9076653869361651925158) (lf 14497079332) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 6241869853) (lf 8707691942095406694412) (lf 6241869853) (lf 6241869853)) (node (lf 1139548160517701820) (lf 8707908145663846449220) (lf 1139548160517701820) (lf 1139548160517701820))) (node (node (lf 10330428900450345598996) (lf 918836583665713198) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 565315) (lf 1044940129259290680) (lf 565315) (lf 565315)) (node (lf 1876131) (lf 972885281584218132) (lf 1876131) (lf 1876131)) (lf 3375385)) (node (node (lf 221207) (lf 8265123241897275113548) (lf 221207) (lf 221207)) (node (lf 8043708269824413548682) (lf 1044950569250971730) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 8255266859) (lf 990902974870536228) (lf 8255266859) (lf 8255266859)) (lf 3293511))) (node (node (node (lf 1188963496839159814) (lf 112161125400592) (lf 1188963496839159814) (lf 1188963496839159814)) (node (lf 25841409253391) (lf 1044940126306500620) (lf 25841409253391) (lf 25841409253391)) (node (lf 119311441748167) (lf 972886380290555912) (lf 119311441748167) (lf 119311441748167)) (node (lf 2039929) (lf 8117477220718175928376) (lf 2039929) (lf 2039929))) (node (node (lf 10403094675) (lf 927853678659469328) (lf 10403094675) (lf 10403094675)) (node (lf 1515673) (lf 1004410480183771174) (lf 1515673) (lf 1515673)) (node (lf 123709890977949) (lf 8117459182130410602508) (lf 123709890977949) (lf 123709890977949)) (node (lf 2023663) (lf 8560280153176907939914) (lf 2023663) (lf 2023663))) (node (node (lf 7969822190145161576584) (lf 1117005965339246638) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 12027736550504854511682) (lf 945863686705791044) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 7315693637) (lf 1062968269248233492) (lf 7315693637) (lf 7315693637)) (lf 3195173)) (node (node (lf 1564815) (lf 14497079391) (lf 1564815) (lf 1564815)) (node (lf 12249052438445024641036) (lf 1062970471157170268) (lf 12249052438445024641036) (lf 12249052438445024641036)) (node (lf 62129722662989) (lf 8117450189224807006246) (lf 62129722662989) (lf 62129722662989)) (lf 3359063))))))
set_option maxRecDepth 524288 in
private def p29403 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xca2193c359064d091e11282469e5f089c797446586da119222fc36d08bd125e2938496892b149c24a44938a4e124a16ec35b05b90b861ad82e0854f08a41534269844e09a21ccc36907310f861b583e087c70dac1f1446386da118a247c527091d124629384908a8b148c2a244cf8a4a133a265c5250995132629284c8899b14942664f2986d63ca2806c36920210bf617e900c9fbf0db47ef4f638a4e3d8a7b4c35b1ed1407e0af901d90321d8642b8760a03711dc6d34807903e201a3d8c8570f61406603482028b4f16bc2d386928f5b16343d65017842e129c0bf501583423d32809c06700e20ee2808c0710b620e62807c2290d5e1aa4153500d86b619c40a082e09e3b067c78e500ba01611bc2358d5ea01735d423b8ecca0131ab428286da88c30db42304dfb9bfa11dc6994d31a01234c423b8dfaa01311bc2358d2ea00f06240da500588ee11bc76850038e2a13ac800cff5041620840da87718f9a1dc27ffc1910d4e114425a4ffd8d5e0ca27fdcf9d036514d628d85349ff30d6c0a082dc9fef206442ac85710a93fd628d820b09d614c24e6c9c708a22732230c65308c13fce0ca80c3039d3fc62938677071e12524f3c217094e05ea230c10d08c125164f3894f09ce25124f3c4eb09ea279a7f7c3b9086e0e627f6c36b0be615c27f5c523094e085c38d85449ecb01447b2432b86b20caa7f4c1e703e205da7f3c4a7042e15123cdc7cb0f350de620783789fcb07bc0fe81769fc7040c2314fe18a4e148c2554fdf8a4a149c22e4fdd8b5e16ac384429584460a527edc21302ed3f661b6810308c13f5e357832a9fab0db42304fd38b2e01742de8fd180fa20cc3a1c8130e853d6631c879d9eb21e727e7c0d305111cd62ce86450596155411f873510550cb61ac832c9f9b0d64357832c9f97065c0ea4fc98af216f268bc221012e0982677cf2d077127964f28cef19ea0fac68b4cef93ca33bc1f48cf899df0fbc4f2cd091a0a0fd467749e193c227b426b89e49f8f050c2494fc587e20fb476e4fc383ce07c40bc4fc18442027c13047d590261f52645c1e703e205fa3aec8130eb9209e645846b18ed1e5e1fa83f718391d5610887170a3618841ab80d3060e205440d886510921dcc3ce88630eaa211c7df828901d203ac31b863904b2166402d8097006a17642ba82610f321e5c40988530e5e209c3c680130aaa08fc09b866503ca1bac0c1869d06593efe310835701a60a1a7dec70f0d3e180427086cf0c6e217442f88448a67146c38b85328dc3032c06186e100d200c27ddc57d1f7300e478f4f7f8afa3dfa7dbc5810bb2088404b8f7b04be1e543be4fb586d214a429383988f5321643d441818b0a15f46e7417d82fa07a40c04fb3821a1192166c35505993ec639e87d09f5f00ec1b84fad814e0f7a7d5c199032a0f7a7d4c8650f393e9e28d85330366205c3b4c85f0ed13e960a1817e9f471aac35485709f4317ac3164f9f814e0f827cec1e101d13e6e35685050db93e660c584b69f2f188431c4f95814e0f8a7c9c5051f230d3c36f481d903e20727c7c6a703220c620ecc52506b21ae438441d783ae079c0ec4f7d8aaa3df430442318af608c27c6c59f00c20e127c5cf1f1f1301ec42dc77f0e7b216c39e469b843a1df411846978d361bbc34b4f878c0e3e1641c87809f071b1c1fd86089f030eb47384f7f8d9218227bec83710b2208a116c21d04593dee10e803f04653de62eb86049eef17643024f75842605ea7b9c3710c123dc63e9883990a620e2398c7d50e623dbe3c28f1e9edb07247b5c04f01993da633d814d05c11f8e3f188590f9d08be3f188590ef905a602082210b0e08ba0b0c16902c2080a7b3c56d0ab63d9621483789ec719ec0a684929ec3082c0f285310ee6219440a475b8f0621043ad4f5f81821f8c42c87469e9b1ab4265460b86d63d32303c60b0a92181a7a9c5d707de18227a6c5f301620f8278cc54d0b751e4e07f80fd04051e267a987888dc306e40df80c3040603f43c946df8dbe1bb43704793844a033401881b9037e3c62003c00700063d3239ac7350f253d763c887df90261f7a7adc6eb0c72218c7acc86510853d5e42c87e28fb30d9c1bc47238e461f627aac7d91ea721644164d938bb2175c6c9479590b21e527a8c30f066d1f963ed87e49e9317647a44f4f8bb2175c710482f8b2e0e0a3d6c42706f11c9e393882e8e5b1cb43d647db8e4e1f6a7a6c5d707913d2e1b3841f06f13d2641b86089e8f18247a2c7e310b220da7a1c70f0c711e2e42d878a8fd31cc43f44f419a42369c1578db69e7f21643c447ab8f563cf642987969e7716642de4f3990363cde42487549e6b051c0a580309e6705240a28030827b04fc09e80309e631ab40cc84ca8e73034c07547378c421c5c28e80d3042214cc40a881b0e721cdc4058755108e12dc07483f30c6d3cbe05482689e5b11141cc4f2b83d207c40ea4e7f9e5639cc1f68e7e9e570fc41fb8e6c9e5306540cc83e29d033ca474083f91cd93ca61f983ed1ced3c9e1fc8e909e4b1bd437981bb0382080a791c1eb03e60752790cf2119d60fdc75a4f2187f20fd46734f1f843a08ba78ec6f50dda098c1964f1b80d23c660368202980f3c6460380350072326a603cf19183e00fc6034f19806e00f40218c089e2f3c5c68983f71e213c5e1fc83f51a1d) (ReplayFast.packedGroup 6 0x197c23e50e189f2218286fc28b056d218619988608f6f1edc41050dd9e6600c414d82e0a1b70a7c19550d98c3e18da86bc8470ed90b3e17481330cc20b3a86ac14d092d434e4f288491d8e0fe4780410b8216041c10150d19dfa344c1f68ed89e2f3c5c76a4997826604d44cb50cf89ca0f2a866c197067e073a865c1970659426684c8370a1030d1c84050438d4e410a864c1971fad1e7e7df879f0639431e28590c5842a3f2a861c2090e1e02f482d5085904a42127cec2090eae1dbc7ce505781aa082482b90c19e7203a285fc13b0cd207943da82cca10f421c07440658a3604d40328534a17b016c11f50bb8416415a3dec7bd036942e637b86750cf63f6426550b7828a0b7285ac7f3103542ce4258636a163053424a50af82861252856c0d501a625fa7e7c7111f9d42ae1b6836b099142a63ba87f6a04f409c07547bd8ede1efa3cfc7bd0f3d21860c486a110c206da853c7610ee5429602d85991f31428e0c584b48fd310d421985970fd20f2a850c18d0631427e05f874d0fad4276130805b21371cbc3cc50998b7a425e39387d0a12b1adc132832ca0df0d6483750938096018c0185091833213fc0ea5059a0b210ca847c119036542364068816a1170354074505b8c02416a3ffc7ff102a14d2395c131025e0a54396872aa0a30624828508983260654018505186664142843cf370eed42164218636a107185436f5081832e3f3239bc1910d4e1cda83fc6ef0dee1b7283ec74d107d41ee134827ca0f31c6c35786dca0ef0ef43f88432a0eb19cc3845073877a41c63138432a0df1acc195906d8c9a1c22835c627050d41a62de90678e4e1dfa832c3c90fd31fa43bc50638be209a2830c6b70659417e35684fd0db94176390869aa0b7034c3108f82a0b3409c07446258666189282bc4f120ab1c44811505384b23efa828c6a106350476091811d0061413e3fa882a9f4b12747d243cf83320f3a817d02f0c6d41363c387d6a0973ce429a50499f521d3a823c0d9086921b635c84ce8ccf04640af46258d4206241a984f10e22082c28d8815102e1eec3b4884f06360c640da81b70d9e21b404b85d90c8603c405e8605106e1e543d4882304be0a543338625104941160a082e0a063187c81848618d9e1dc63b88860a087064425b504182820b8a7e7cfcf20453e767ce81b6a07f0664266503d8c3e10ca1e7c3cf099940ee2c09039a02240de7c28608a06b40d421946e3909618e231dc119036918d631d86e30c6940d61dd842ca06720743d2503181aa10ca817d0290a6940b60c5869f08a212d2815d0232053207442550278fe21d3a7ffc62705113fbe0fc817e9f9f1b3c42788169f8b40847d7cf3901d53e9e3ea877880cb1ccc40a406380c601941014f998e5e1de27c5c1e510553e0e07486370eb221327b9c38909293d8606a80ea9e5b13c4811486f8f822082436c57d0d9d1d561ac87548dc3013c370486b8b061a6a434c36b1fdd219628d8f6090bf0d7c7b9473789aa1cda39ac21f0e6921761058fa690b300e47c545318e2a14c242bc57d1f05214e28e8ffe90930fcc7e2437986d60de2417c3571f9d207e1af8fae902714747cc481186c220ba118c21d04610a46111829084570874115428786ae0a1a130c22104c1097e110825e879b0d8c1e6437f86c20dfa1c2c36107090b3e1aa82ce847f087c11f423d843e08f211dc21f04750a261ab828885070d5c14143c986c60f22168c35505a10a161ab828484bb088412e429784460a5a149c22305251f361b48f2c86e30d7c1b8438186c20e021c1c36107050e1e1b08386896f147425b44338a4210ca3bac7cd0ee91f063e687c08f6f1f343db47a78f9a1e9a3acc7cd0eb1079640f81e48edf207c3b747f5903e1fd23e5c81f10211d5e40f87568ecb207c3b240138f96004a3e4c7cb0f911e1e3e587868e9b1f2c3a647458f961d123d7c7cb0f5d1cbe409872e8e97204c3a548479092211a3f9c8490fe51e8e42487a28ff7215c3fd480390ae200a427c85f10b9203642f880c8fdf217c3f747bd90be1ef2412c86510491cce43287329017219440547ff90ca1ffa3f8c8650fe11eee43287ba9083210442747c590821f123dcc8410f711f9e42987e68e93214c3a4482390b2208a390c8590e411bae43586ea90cf21bc375486390ce1baa415c86d0dd520a643486ea904b218c3754555904a1552411c8230aa91dee41585548ef320a42aa41e58ef207923bbc77703c91dd63bd81e48ee71dd40f247338ee60792009c73300251cbe39780128e571cac00947298e52004a392c72500251c863908012846708742be8232a04b014c3ec431d86a60c7218cc35306310c6e1a9831a896b147425a447d8a3e11f221ac52108690f1e1b183c687970d8c1e543c586c60f12811c51b0a6114b628d852c8a5f146c29747ad86ce1eb280ac52520293ff61ac8ffc9e9b14947a64fe78a463f9a7b2c3671ec93f1e2938fc69fdb089c7f64fd786b23f5a7f1c36d1fc5408610885329f8317847e04fab86d63eaa7d6c36b1f593ece3298fb29f2b0dac7ca50118b023dea7c7c3531f1d3e7e1b58f9e9f1b0d847c64f6780a23d9a798c5051e61110e2948442898f149426343e586d60f921efc36b07bd0f761b583dc85bf0d6c16f42e386b60b8a172c35b05c911761b6845c865f0d64197432986b2)) (q (ReplayFast.packedGroup 6 0xfd41fc8bb114ce180c300827716d22eae18483368c07433c88d8b210bb207ec1ad87030b76170430185910cfe1af4123805700fa05445d585370956143c25c8496942b00ec2cb805d06c2088c1f585d706e21f3c3eb87d10e46208c3a28a14a29315841235147a2362b0c2ec803b0b2e01741b082230fbe1d0c3ea8811070a01f440f842f08f605441fa8b1315be2b9425c853715b612ac324867f104620b4887505980761e143ea881f07f20fac82c514580721cc282cc59700ba1df43c2877f0e461d0c393881100fa01ec2dd820d01aa18bc82c5143807244fe3be8230a2370d6459fc5f3016209a2517c59700ba088c2ec8f1f0efa1e143bf872310461d0c50ac72710220e1432486470c8a01f42dd85bd0c3e438c3898807105501360e890cf06b20d6c02685570ae615642ad858b0b1a091c02b801f0042019c13482a7142a0d641ad82a704d228bc59c8ac7168a2c645a383610b2e087401c85d91e3e1df43918823070a190459f4a2f945e446c1d48beea2370d84321822306b209a42cb911b0e46208c89f8811166210bc2eb83e11649446e3be911b228300e4118513f8b2e0d843918823102217842ec842f07c22f3250aca3d144228e45068a15142e17641b08597043a190c411877d045944f683385baa27717644115133849a07424ccc99905d226e2898ca67153a06bc5d85117848e158c153404d809a0742834c57b20d208c2548c85b00f92a3629080d903c91f6e3ed8724945f0ea45d5404da19e0d641ad87d9002a005c00c803300a6013402882470ac2158c2c885c704d20ea453b870303f612547ea835906b60a9c5d58361145e2ad45038a85151a2a44554857b00ba087404b80fb20b928be5958361012e28bc88b911b87522b7a88bc05d06b20d6c153821d222e1c8c390838501e603c459fc47b1faa2cfa88bc77d21fd442e3978784a19f0d6c68bc5b100e2091a58acb590d0e2fba589c35b07ba0f7c2b0801f048d2c462f38f94961b026486780c09613007c0664b058f0e3c7a580c83f15f71e1c1164af98b164092579c09915e31e143a580c0957f165c1bf4a8989723e52527c09f0bc20f2a508c09901810c2e29b84aa85e3006401380cc84e70f9c89441d183a20c2c88541d1960a2bcc57d81d1149e2afc68b8b130af60bc40218f1f0f0a44cc10e8a890f5a2bc4026809714222c341ce8b0106c2017439741d1960a293c1858af9157e345c589857b05e2010c78f87850e96043c0f681f5162207440d7834b04e624fc57884f322312c161788b0508ea2c42582c30b15f2445c1a582f1162a2bcc57d8a4f0836446c2378b09160a2c3288dc34912692c161f98b050a6e12e42875117962a2bcc57d8a4f157e345c589857b05e2010c78f87831082069c0d78b112236106c58691170cba1af4894c5370a31445e5798afb149e0bc488b8abf1a2e2c4c2bd80431e3e1e0441c87850e86196408c8609017a02041d68a1095e7293c55f8d17162615ec17880431e3e1e143ea8af3162a44761fc837095e70c2c13c8af895130d642f487ad002e09a2185c33105e2043c89882b685e32afc68b8b130af62a2417882e7055e0aac57c8af305fe08b43c187c522764474184830b15e144761ac835b130a245419a82cf0266081c4fdc7b50d031d940af430b95120bc468b8b1322761a143408abf0af608b43c0883905562bcc1578af913f61bf437a835104b209bc58a86d92252445c364897306164474301513b957e345c589857b045a1e0c42087850e962a24178830122360aac57982af15f20d644d3865d06120ccc36486cb15e224f458a8b110bd209d409487ad04d2293c57d8091016200fc06083ed160944e63c191379082197257bc95705d2243a178cabf1a2e2c4c2bd8af7045a1e0c3dc86f50e061a4c343897105e2095c03a89d711f61884069882f041a1e943ab80eaa26b10ac3ec510b84ee2be268bd10b1a2d446e321911b15e544ce07980f1161244bc579510b88ee442a898d12f08de2c22897c35906b644b60868653054d44ae2f38616a24701443ec511b86b20d6c31e8641054e04345844d179512448c68b8277149d345e5449123225a2c5488b8abf0b0a0ab457983312022446c89587810d8e20e43028d1704d62bc268bd0110f0a1d2c3be8795007e3edc68b809722320c4c31080bf041220bc0da876f0f4944b613c9123a2462bcc1ac835b02020a9c3298b0908d6442e8858b0ca257445c55f9011223640da88bc5d9222e2bc2894cb1515f21bf41ac86f50db21b244d451279072180a889c22b222602fa892c003000a09843d58296a2370fe457d858b2235448e145912184a60aca88fc9d705d2264288ec621050a1e9c433511b87ce0fe48128afaa233025c060511786b217442eb826901622c1288ac5d91a2d444e3a48780a223165c02e8384a21f165c7e4510d88fe3f62885c3af15f544262e78692a20f188431b510586a61a84412510388b6125a77bc36d117622fc46188c708a20ef426d8ef6a0db194483651018d421b3a87fc043045543f605e8209036d41c606c9070a1f700e42c290f980fa216c78f50f7841e057c3b088190a6943d60d186b9099543ce38e90e6a1e30624877c6a1063143b61a28fcca1d7141c38d8615068a1b72874c71109ae408a873c2150a89422e108908aa1cb084429a50e3826a) (ReplayFast.packedGroup 6 0x1d2c3be8f57009a202420d8407174a1f44215857b07ce28d45128b0d9ea6175c5864a2f8fa22e94215857b1e3e1e0441c877d0e46165c1b0804d1012106c203916906a201741c2851f145e45ac5f48bc316563d4c13586cd16dd45ae1d48808a2d345a440483a917ed45a6404841d009920268b48ba50fa210ac2bd821d03a2433c1a8916b00ea3c7c3be87850efe1c8c3a187d50e4e2ff44fe8b7314c2453c1b0859716262a741c2807b0b7a083409a872101c203dc07d87751012438a8b5cba522af1f44215857b1e3e2e943e8842b0af601341f387850faa0dc48ab81d0a2d32e940e8916922ae027621581d1219e2dcc2cb89fd016a1f442bd804d07ce0d4402e8f1f0efa1e143918f570e860e141c18b1300f6083409a80d5084a10342118b9916f22e2c84385d7096602741e55169974a1f44215857b1e3e1f44215857b009a45361f3914ca26741341184ba583a2092c51cc7d1007200fc023804d1436107c500442b83a2092c8998a39174a10ac8b48b9117fa1f5c3c38fb90fa145a65d2841f009910ae3e89133009a180c2c0842b18052e968998ba5180645a4899804d083a180a8b4d133174a300c3e88a3900723c7c899804d0f0a1f545fe841d17212ff63e88039009a0f9c1b84ba5a26629fc3e88a39007201341f38581174a45a45e5809922d61df43c287811eae1d2c3ea88390796030430484e517fa106c1b88b90a2d73eec3e85169a2662e943e88a7f0b0228e401c804d07ce446c5978f1f012e1df43c287810f2a1d2c41c825f017e181430486210e1e3d644174ba58bb2175c597911b17951f460e8824b174a1f445068035149145761849124974b45743e8804d174a45a24c6c98d007600d4530498d9436010450047d1931a1f440269169883e2b328b3ca53223629b25eec5970b7526365ee8a4915da01343e88acd07ce44cc57581d1219e2b4c8b38ac30bb2101c56b81f50dfa106c2668ae5012e08842ba859706b6092c1248a0d159201748b4873b0e8e20b441b8b13223216f47a982e909ca26328b4c3610e46208c39083850c7a1154077847b08ca2b6a8b3d13315d615d43e88acd009a0f9c88d8ad70132106c572826b159606c43669165818241f47a9514f943601745b94bdd8fa2013420e8acc8fcb1f941e447998f321d2c88c47d1a2662bac2bc804d07ce0744867824b06e21f4439387d70e8a1f3c3918ad3141a01742cb910f16260e1433f815108f62b7c22584aa809b0744126804c974b011c01d8a0c96bb159c1344b4f8392033254ec09701322c6c88d8b7894431f7c3bc424f88e22ffa026c04d049e180e301857b0af22b32301cb910b0e2baa127c04d03a2180c1278b91153a288258ac7b10ee52a7612481d0944311ac5ee912f142b09e4159424f8dea1c0c127886b86021a4a1bfc5610c2d093e0e8804d06fe21ac0238f1f0efa1e143bf87230e861c9c127847708e211ac1248a1494331fcc4024a15808e433c1ad8a150b22165c1238a9d17622e9400a8057004243ec89781510566072c0954a159f921a1c58a8b4f16ba0174589838502a211ec185424f8c060dfc1ad824f219e288450a8249143121ae0e8804d10d6453c78f486b8efe1c9c0e890cf009a2dcc2cb886b0b79093e033824f048e155c2b085630c2e0d2c57dc2b9228e0aca435c86b03a120d657d8834a2bb092c0e8515181f61c828a7c03922ad451e1ac835b228b040415349f9a20e1e74417437f959a2bac1bf90cf15a620cc1248ac890671a1c887437f93f22bac41987d508ee2a1441690cf15a6165c391835f08d62b6c56f912f02062b1c111864310460dfc1b8881f006601045068a49177705c45b0c1c902550dfe8678ad306b62d8412385631fb23f8c23d84b906fe0efc56b4b618ba2015c00f8383085e0efc1f08ad6968b10bc2264a15808e285478f4b1380ba01f250cc68714312ad6021815921f127e62388ae48c07433c3018b7317222b342cb824b143600e478f877f0e4e16f4435c68704922d2a301d0cf168a190c55a886b15a62eec4fc860322822e7c3c283eb0faa207a4fcd0cf1776453c8a891550bb2446c590486b956a21ac576804713f228f41278b611e3e1a1c50ac77f0e4e443a4fcc0470b2e190c111835f00ba450c8a2872310460dc41c1847108d610bc1df8bff17c62f3425c8b1290d72ad4321886b049628344fc859704460d7c1a88a1515ae446c56185d9228e1de255acaeb1806092c51c8ab514fe0fe4808904d103d2d168ae8b45225e11ac5ee515da19e457459c912f08d62e928aed15d225e45942358be2a2cb44bc435916388d62b6a435c047043a165c1af8f1f10d61e143bf87d50e4e0dc488785bb0cae45862fd8822a2bf01740ac807ca2bb433c59a8b39158e2d1c023823120b2456e1258a16976f416478f4ab5808e2ad45e583eb0e62207a5afc0a504d12ad68678bb700ba011c1ad8ab51e3e00543be82470e46456a55ac0a7219e2edc02e804704923c7c5af87850e861f5403e881f02b20fd40668ab503922ff28adc5610b223e7c2178382a2b3025c05f51578496286a8aac24b14494546023835f22a2088c8a9cb050ef54546867835b0b22165c12380671441453e1f5914b808e452a8a6c7850faa0dc28a5c73106e1180e02390cf22362c8478f87850f061e043bf87430faa1f1441c8727103e))) (q (q (ReplayFast.packedGroup 6 0x9c2b38464a1ab10347d650cf83961442863c5250a5242ce05885f307c92d7e2058b5e9edf103c7b7506b880e3dba7ebc6bd0a253e660e686d89edf149429483df07ba005c7a3c5590fb12ff6293852514d12f8e17082e3053a2f86121857097b303648354b958df61bcc81281cb0b1a1b6255bcb95156e2db42358be09777082c5dbcb8b20452ade23b8ab6974b03cc3208f98973f1c5c8108b8ba05218e2394c7490e512db6293852516c3040c22f4a6986da3eca528ca69201a29425afc5250a522d4e2f383dc8dab148c29286d50a1d2d1e38d850b21cd2d0e35c81a306592cf61a08fd696630be41714b25a12e16ea58cc061047912be04c83f1095d2c463a58f6e961b1ab426341758bce0f8207cc5f307c502561b280f9012a1c820b3c17502ce080a582c199099d2b962cc805b04790f2604c85d707912b6e0d385169593165c02e83829573166485e4aa98b2e16f21e4c3f307912a8e37b86ef0db12a3633d90d4951302642eb83f31e8e0f22538c347218d299e01f803918212926131819f064d28a607d829714923c7a2a5ca670a9608b43be87950f5228a2533c293224a1cb43c1822a948712e47f14a2985260a442a8800f04c1285e50b8a291485294e2c286431e3e0a54524c7a90ef9290e13b8a609453285c13b8a28947b0fac5404a398b0e011c78f4a35951a20aa514c477148528961f585d70c11285e0b482b68833003c14b423b883205a45668a4904762b2450b8a85009e11ac2388adb15be2b94081817316c1285e08782b694030c2419c4851882e2a223d7c2970f5e1dea404c3391f1a1f1e3ef87c6883309dc524423b94920b9c0e8c277056505a60b48acd225e458a0d7cf3f047905a62c281af03a211dc0b4423186920ae20b4d12f02d107460d78a97225e11bc5bf41afa25e451c0808567055a06bc5308b7f04762c6c116878110722d9c02786fd0dea09ec5cc86d90bb23dfc23483e717162e140e4812b094e14620d7c047035e2c1442841afa25e06bc080912f0462074211dc35916bd08c6027846b08e22f4c5dd8bd883a30ab48a3863d225e0744235865d16da1b2413d8be283a3013c023835b055a0404897804d0dfa1bd478f877d0f0a3cfc3a187d50832166c1b8823103a2016c03d807d041a0544174812b0476072406986db1322265438987d18c023e0a218c04d046a095a20cc0471e3e1e143a1877d1e7e0404897804d046210640e8842b80b601f220cc04f009a0544174812b047e072402d8a3508ce28a2118c2ab225e11ac5a941d188d628a20d7c46b14e105a62358aa882731064588409d8556019e2378a96809b1f44215857b00ce00e40d7804d04621e143ea8bfd013a2982026c1af00ce20243e8842b0af601340e890cf0272280488d840b08622ce45a38b35163241640b44431809a04e4500840b223606bc3e88067007201d4215857b043a0744867912f04621df43c287230faa2ff45b9914f153a2e645bf8b1b06c2165c1c2872f0bb210c2500c1af0fa2019c01c842b0af601341f38b792266207a09cc1af0fa2019c01c8809085615ec0e890cf013204e45008b39168e2edc59a4a0186c606bc3e88067007201d4215857b043a0744867912f04621df43c287230faa2ff45b9914f17322dfc2cb83850e42175c218c455104504e604c8363035e1f44033803900ea2024215857b043a074486783510bee08c43be87850efe1c8c3a187d50e4e2ff459a8b7313fa453c8978597070a0e0c589872100f616ec2de8b7f0272187c218820d01f21c4c0f290b2835f1f440338039101210ac2bd804d07ce107420f8407083606bc5a38a57167a2d0c2eb80991e3e1df43c287811eae1d2c41c916a835f013420d8407083e10743e88067007210ac10e83e703a2433c1ac835b225e08c43be87851eae1d2c50b9147054e03bc0138021048e15841348a01035e0d8c04c872f0182017489841af8fa201341f3841d083e101c20d912f00ce00e421581d104621df47ab835906b6285c15380270042091c2b082691402451c3c2874b164a2f240d78aa2942f1f44033803908560744118878110721df47ab912f009a106c203841f083a0f9c1ac835b0ac618f42b38247003e09a45008a25142e2c945e488578bb2215a512cbe3179a2ffc59880990bc212ba50bc7d10f0220e43c2874b0efa3d5c0338039085615ec10e804d07ce074486783630bae02641e58609104603042728597176128065408a7114da29f452985d7013e12ba033c1d106b62ae45008a17228e158c12380671471285e3e8803f0086011c0268a97083e290a500c1d1157244bc21587d1009a0f9c118877d1eae455c20f84070836285c51e824b145228045128a35013212be25783ca947b175c8aa4a17809a455c20d841f083a1f4421582310f0a1d2c50b83e714ce28f45408bff035f06bc88c4ab99012456c0e84a3d901207441ad8b47147a2ae403391470ac6091a50bc80903a20d641ad85610ace091c0108067054e285a533c80903a20d641ad8b47166228f41348067004e445a517cf850c0920260268809083e28ba41fcb05107d28be8b48809174a1f44215857b009a0f9c0e890cf080e106c78f8a2f0efa1e143c08a67173e2ec47ab874b10722c328b5c3cb018213947a94a2f83a2092c8b48ba50fa210ac2bd8f1f145e28043c088390f0a) (ReplayFast.packedGroup 6 0x2c3c1ce8afe81e72ab4509803901e611bc52340f381e6149c292836d1f66117c7ef8a8b0042158c5298fb50576091c58140f381e603c42328a470ca62a2a556c3a315792a9e89e8f1e88cb149c29280ef01e611945234a8b8a4e14a45454a238b2e16645878aa7175e0e74581824914452a9e23b85970b3216d409c8b6d08d6291a511c5970b32288c5874a9383921442547c08f02fd2a2e59d900d15e9291e2938529161640345d44a238b32165c5458a13154e2ff42a385910b6a2ab43988a51148e2a3c01c81511e3e2a4c3c28b170e8644d45118baf08d62ea2556c6f30e0216d43498a8b0a46149c0878fe509552a2e5538bfd0b2e0e9c5d48aad08de2a2a556c171151d2a9e5538aad151d2af61258b02955b023c7f24aa783fa1c0417085990b2e151c2c88a47151e05440b88a1300723c7c3c2874314462c0c03e8057048d288e7da805700f9284e2938529144640345094a938a8e3c7c3c287d515260ea45d74a938a8e1494294837107ce0fac7d68b06951f16d437985230a4e1c043d7c69309551a6e10e87af1046001434d4a518a4e14a45284a478a4e14a456a47798e8a1f8236ac03900b643e209cc731148e1de455e8ab7084a2d4454d8a87008e2a4c2928139154e15ec2938a8f06e20fa42358ab3155a1b541b68fb3056d2a3e2928139154e0d8c2bd821d15161f3c41185e104ea2a3a3bcc731148e2bbc543821d16922a4c55b8a8b0af60d8c3bc87d516a22a6c02383eb06e12d463988a470a4614a420f844c9693175c2ec8aa7218e2a3a596c0511e952bbe86a8aa69527149c29286410c862ab45348a9295d31c8c7c64ad9844215d489d483d8d0e26e2398c73116be20f2562c1b1018120f63988ab715de2b1456c90c7151e15d47b78a9b00820fe441e4ad9958a1cc4559847120d62a6a562caef15b21cc455b8ac515d22cb48358ad0965b2db42338adc958b431c5628f6f165a2b42599c40908992cb61fc80410aea20f61b885d9012e0fe4020883c9653425c7e44b23806a3f4a577caef15b31cc455b8ad916462af458b8b2916da2f9a58bc5270a5216642cb8b1696531494294821d0af62cb459485d107ba0f9c01f8f1f0f0a1f541b8840717392cb601f913e96530d945a44b2780b62162591d16d0e622c8c1f3803f156e15ec204840716522c9c3c287d506e2215c5c74b29807e15ec41f4b238e62431c56c8a8f218e2ccc55b857b043a14942948b2d222e0f7c1ee8b29003e17442b083651f6a2c8c2cb8b270efa2d263208822965b431c5998ab716922d442038b2d163e119c5b68b2896a3102429185250a212d2601f857b218e149429481a71692072c59683fb1e3e1e143a587d5018202441ef840706e22c7a5a4c1a7007e02d40f781f703aa2d243c2823296931d2c20490c70a4a14a41ef83dd01221564060902507f22c7a593c03f164d2b665af873094831ea4149483d8a4614948984731978e14945f685230e62290456c83f3169202642eb8ab70aea2f0435e8609107a1d2c06081a70a222dac5a88b6497832f1c5f6873114822adc2ba8b4915b202642eb83f316d62d4429185250a1e2d9620d8ad116ca283c1d98ae296d7148c29287850f021d2c5e84b51956e29045a48b278aea3c7a56ccb4914822b6455b8b51164e2daa5a8cb6d178219042ba86c904661e0c420865d0cfe1a1c5a84b2796da2f04320821d06ca2adc583857504d63c7c593913b0ef944c63eb87d30e9a2f4641c80c10c122efe0d38fd696cb2adc5e38bed0e6229041f985d701322d242ba85230a4a207c42f87d70d7a1d348984b49807e00d40208ad1075a283a520cbd101320d8c5b68be7156e2d941558aef1692087401f916901f61df45208720962f2efc8068b16948309441248a4100b62c5a5b2cb6516da2f9c55b86f30a461c0429286930aee19043438aef22d21e0c420865d0d7a144c5fd81251fc145d62cc85ba8e632f1c5f68731084e2db48bb473196da00fc55b857b22f21cc48ba5179956e15ec10e9179084e2df45c18baf166e0d8c32491690efa208c2f0826f163d45e62138ab717fa09bc8bb821d0af600fc8b4877d0f0a1f548ba8b7d17062ebc58f83630c8217844115175a2ea11ac5e0517795a211ac56e4ad58b32165c560cac1201a2b528bac3ed06e12fb65e38aa717da2a6c0208ab70af20fb41b8916d08422af404c87d31072148c2929175034e144c35e8a24a2eb2a6c0208ab70af22fce5f98370a24b148c0f781f70a4a4492827d04f08692f1e5e38ab322e32fb42388a9a9517149c29485990b2e2a2c8068aa097db0ea45584bc797da45c41d48b6d08d22f5a5a8cb51178e2e8e0b98fe0960f149c29485990b2e2c1c8068ba2a2e32fb42389170a15342a42195173a09603aa8b8cb6d08d22e0a5d7c5270a5216642cb8aff201a2dda587c5270a522c3c8068bae97db2fb45b68bdb075211ac5c7516f87522fb28b6c5230a5211328b5d0290c6d45a62bd8f7aa2c70c247e050d58a4a14a486a485590aa20a28adc0610b3e0e0a89ac0510b1a44d27ccc0510f5a3e628abc5270a4a117c7ef80210ac63ed27afcf5f07952fce3eb874d01812ade5f98ab69f331bec37985230a4a10a42878f990a212fce1d48bf2884f109c8aac58d2049453e35e91318a26069c06051258a221b540e751178a4e149429483df07ba)) (q (ReplayFast.packedGroup 6 0x48d669381591b5d11062208fa0a467357c0ac8e70a46304f40bf4f099db211ac784522f8bae40e2660c05d00b63302705c05d00b6382a908c6532421444e04b9112a267010c6144dc198da3adc6e08e9b007644cc5da522d8e2e2e2a915c3b104ad262e174898aa3ab478c8ea52298216117a6bbcd7708d635828a5c5872295489e8bd9029a05218d2912c101025540be38b902ea11f081c84752238de21bfc349521f8b3241a25f1c2f323722f8a5f0c2f32372053489f91ad17c11b3e1b48367077106d63508189036a1b3a201c40320a31fbc40b486fa17621bc8285191a3220ae28afc5a922bd47de90f88fca1a707c40fc80b3027927962f5843907b91c1638387050bda09a48fb80a9040521264f290d310920fec1fb8ecaa443018411f463b89ee18ea796c70d1e59487e472833311e148763009100a4370e2424b4e619cbe39a41f58e6092fb0354069897ca4331e8c3d947658eca26ea90bc20711c948562f18616a4270cf419651e98c2215c280cc7070e0a47a480c8246a4230434231520f89fa1b5a906c1251fb5482e08782b4a3230cf48c852098692049415c438780c20e1a903c8fb11c60ba44764395872a01ca902c9650c0225ca901c5d71ef948061c680729613005458451ff869204840e751a38df21bfc8d151fd8e1a27528fdc33d053229228fcc29d056547de05691dea3eb24e44d1833313a947ce081812aa3e3339475083ed1d2947be1f68d64a3db1c544e851eb80ba21628f4c06d239d479e03d91e580ba016c70351e38416083c48651e1967643728efc5ed04d1474e2ab91d2a17f42fc6ee51dd8046007c00a82411e6601ca8edc60121c147664ec893b066626928d5d1b12355475e2cc8e06a3ab24741038938a3a7156431650598afe41628e7c7070df21c1437891ce8143028c0508202a3a3005400b80dea15f128485751cf9fba091a8e4c13d239200c28e6c65911b92cf614c8b3d03e20b828e5c5eb1f3d470e013812aa33313a449c50f1844e08a446290f1115d1d7e8e1875ea05b13ac8cc47b5825a0b923b2c4e513650cfe19f82a120590b3616687b5103a1d94298847502bd472608f8176a38f115c32a51c5968614428e1c18b0e6547062b185670c5946fe3df8318a37b04cc80f51bb85320caa8dcc22504520b7a1a6c6f90de20d3436c48638a3e3d2c34f880d10c51ef6751833303121ef2581c62b160546de150832aa03b13ac08c852f203a0572675cea519d63a6a8dace891ce20fe466c51b3809e04aa435c6f10dfe21aa8d8c36d06d2123a8d7c22906da194c2b8405980b201ea8d6c29d05c1407e1078119203e3fd28d5cf35092946a68cf8972a34f082c47251a587f633ca8d1c4cf234307c424b4771841e04cc8cc41b58ee206d28cfc65912e146761799196a07f141481f47298e5203028cdc0270042037a8ccd01f0a5d465e14c8f68a32b05341725193827611f23bcc77900f5464615382b4a31f424458c518d85320ada8c5c45108f9462617982b8a30f0ecc5a3518589322daa8c1c13305991c9639e8724a3031334263819d1fa945fe38b8534a2fb136c4e5517b8e2e14b28bcc14b048d45de2cb9068a2d31e4c0a7515f871218b2853d0a702bd3a067408cdf19a60fac66a463f8c7e208a1c3c59f070d45660d1819b08c53e2601c914100ba3e2289fc14d05c506be0d7877ca27b00e401f8c1ca24f449c3c04b198b3e2c6289dcf031a320fb476f5035903a1fd4296853509a2077481a5131880e106c2664b11807e2c448ac422f845e0f2a881c6f90de21b62801c189200537866e78cbd07da3782878c1a3065d41ae8358de11b9e0fa46f750eb87ea32c24cdc1350266266a86ac66102663e2a85fc3eb1b9142c638a820f0a69425e1f5881ea1231e443ef8f8ca0e700dc61b4865831221923c6c7490f1941ae8358dcb07de3712835c3eb07ea377a82cc03b00f63ec67d8881ea05b065c195485590aa1a22671cce307d633827efcfdf1b8a0fcc6584fdf87f20fac65a4ceb87da33aa7e4c64301e20a5a592cb2506e13ed62eb885e9f6703c454546e1844a1b82514c64914513e9628f90be80cb083c032485f8afe217a2b6c6730ad92b1604b8ac4969315fc82c49f98c4227e22d0c5a116912c3e1058b0e95ff084457f4b958a1a2e52512c57f14493dbe06c90729e97137c81645318a3614c25e3c587178d2cee0a48b3a966305045984a67808e299a798c67322053a8e19990f09a371abc8754bed842a42425f3c2171f490f3e28183ce97a314947984bc7808e0dc25e0cd1b08ee36125dac579103d2ebe04b85d904bd2ea625c83e28adb15bc2b68f3500620e4424a4b6b8cf642c2166c66105992d9681190b508692d7e21180270032070c0664b518332132a5a4c5e30b1215c2035c06b04052cee12082e2962f3b0c3638ebe961f13648114b0b96160fd41f58ea296173a5c1f78e90960f17cc058850d0a0a0f8a581c6290ae12bfe06990c120412bd606a861f08692bbe2048ad5815e13041f14ac18e321a4255ec61f173d2ab610581b49517190c14a47ff8e2a083c3ff90e294a3108c2264a1388ee2b423d7c03722bd119637985230a4e1c047f287ae81e703cc2938529158103ce07985b50e62294409c8b6d148e14a42938465201a11a42358bb51f322dda232c5b502722db45238b0308d6) (ReplayFast.packedGroup 6 0x15ec11642eba3a6485214dc6871a310a562f383e2852317142e58570851b1bdc195425fa2d2080a12ec22704f908fe90882b2847b39c4741846d1a8508de2b4855d0c2d06ae33882e081eb0a6c16e409da112073a033c08f02f9004601f822b0f0a1d2c3be8795043e2ebc189831504fe027414682cb059208dc3978067112e004406040678bb2160401f822b0f0220e4033887b017a08247bb81e50e1e20aa033c58100cd02762ec8581007e08ac3c2874b013a03d481c80bd11dd03d600680bd11d9003601f822b0efa1e545d7827f0bb216043c088390f523cfc3c3821f16223ddc104870f01ea08fc006805f0c8a1dea07ac54f0b3a0a5441580f503c9027606089330c0224c2033d039017a2212008c601112900161ad8351009a27f410f8acd000a2d9c135827704f20d241a58b1b14c22e6454e803f20223edc3be87850f52019c0088b4b055e2a5c0788a8b046e1cbc1b08b73073e2e12008c5d920221df43ca82610f061ee43d48fb704fe0a042c0801080cf00145b3835906b62cd489682ad00cd00462ec8313062a190c15e82950022002c07a8735013a24bc10382ea813b079441589950e1a0bb2002cacd06b2001458d8b3f04de09b45bc8b9914c2175c1f985810d9240e2002c00506122cd40b48acd007e0d6c1ac912d16fe0134115877d0f063cfc3dc846f152e0aac5a58b85013a0bb43438b91076e0e9450d8b730b3e42f204ecacd000a0c2459a816906b60d648968b7f007e08ac5c2804d0efa3cfc3ca86410b0a0d9454e821f013a208c11c825e813b01342a6825b047a2c6402d8b73074e286a002c35906b6001459a912d16fe02741ad8359000a2cd48968b7f159a05a401f8a9d009a087c4fe8351169608ac3be87830f2a1f1412e8261050209fc2a685df052208dc16282c3012a0cd40d581e510561b1419b4291959a05a401f804d169608ac3be8f3f06b21bd41ad8703217a286c12a898717210016566804d000a0a445a582bd045a15242a54291800a2b34148803925510a461158acc800b2b34026877d0f5200142ed8b4a800b0af452080050521176e3be85db0f521e54130800f0c860a5a2edc77d0f521e5402685510bb6177c2ec82970526003c07b825d04fe2e6413d8a610f061f144fe835906a20bfc1808335066e269c48a81ab0d8a4352955d1150f2a1df4808406780ce2dfa954c2511435261e3498687130d19163228f8a807b00f40d680c0a54f0ccc4cf52a5a1ca1b628b7c5d90c112e3e2cc82bd0b7a20b479f87a9047e002c14a4ab3a2de2acc5c752a38442025c390509f87ce11325edc587008e3c7c3c287d506e20f9c8b64ab388ee11ac5ed8ab2903f427c40f4bdb96da2f6a950c58d2255104e209929f80a2033294ec57b2282419c55441af835e3c7a94dc199042a13fc0e9529989ba214a851c4df21454a5e0699086a52b19bc2475293901a20023afc75f02bd4a4627e8f4ca50f0684943527b809249ea947c21302f14a2e0d1886d08c24a2a946c1a325171ae419552898cde127c7b95287833a00c2942c1f9092d4a0e0f984ce90db068c43652818d621ad42b851c3802e470a1e3c5210a3a0f1a5f5c47117d549fe2f285e7098d1f8e020927f0fc60dc23f3c5210a3a027c2f083cc8fbb1c8c55f8bac8043008409543c78fba1c8c3f387cf078e000c1b8527f8a42147493c527d8c860a4a93dc0a700610f16290851d0bae0f1255fc5210a3e2afa93cc099078d49de3919110a4eb01741c052738f2a026c130818d0e4149c63248294a1071434841526f8bae0f2a936c7e10f0e4502838c0d920e1290615e822b0a961df42a88a40a4d70d6c338870881f302c407c4f1b9e36091a934c6770929499e327864b0e11499633987090c9e125a8f4c4691b8d3ffe2358de496b703647ff4b5996b62d64101466b8cda19ac2b850e58c1a47a22e1ce8308d639c203fc5c300fd2b0637b849f1581172638b90e48103095434b407f8b923e8a000c081000201fa931c5ad0e11498638789da8f3b188431b879d051141c6313907117760a223adc0431e3e1d6c08d5083869e420a92fc5ef07b949761a586dea2172f648388bbb8fea1e923e5d10b045518ce38b8bba896f0ef430f870f0c02138434f863310961f2c3fa84b703c210ca92dc36924b5436e0588b3f21b600c24d0c93713420ccc4e152518e2e1c444ec52458bda494291fc5872489485e0e4923ea3fb1c548fe51ed841a485a8d6c71323d9460e33a91aca27f0ba48c150478c4e411a19fc6b3067d40fe356903ea19319ec89f4f31828e3cc2854c34721913bde29090a899df0dac77b472b82661caa367c6cf19dd48b6916917ea4b716a42b8504da09a404292cced51a1e0fb477c5113807e444a92bc0ad064604240d252559d2a452c6dd517b87122daa692c46b08ee34928b5c71722d645ea815c717205618da929c2991ff949462d5862ca05b082c08c902c887b16a421e862ca477006c91d524f861228a26cacd9108d63652926cc37249711dc60f485b90b608aa6c3c05b00ba361a6a0cd3d08d63502924d04d178d491e15c9225056549162bf85791be1490e2bd85810b0e3b7a920c47708de39ba615d241185211ac615524188ee11bc639523f809e47ca91ecdc708de348291dc02d045204ac15b4bb78e2e2eda91cc5810aea37a291bc58110b1)))) (q (q (q (ReplayFast.packedGroup 6 0xc0c7378247115a0af46984b999a12232c4638d0b1732230a685c4f104161c447a5908d2045342622588bb119e227c861887c9a0b13f45f44cef86ce0dac216884911752fde108902a893b0da41b6849d09212fbe0c5893097d30dac1b68b0c9787187c81746258c4a42ea5ccc49f0cde46c2535cb85118d218614c82b289c73aac75984671d3112de45d887d117e233c015801d06d60db425b88611732224406684e3118e1ab427e84c689c721f405e861f01aa0da41b5836d077a062c5e184e31a0a29ac77b888d0a6e04b409a849111852e665a38bd30a1612646774861917622fc46788dd046e1c3c3008be9117621f4015801d06d60db444880cd09f202f44308d0911620ef45cc4be9919e180445f836b17a6231c1de84e11e0214dc77e44b786ce0da4104820d1122223404784a707722d1c2da88dd096e231c5e9c4ff17092f361999100978721f4015801d06d63fac22584a70a1622ec0668891077a02f46814bab91621a7c5ccc86d118d2e460f881e903a52e3e767846f1ac12e2e782846b1da92e160cc90aa96ff422c8248bd883570bec0d54b798c0240aa3dbc20f1e5a1edc89f4b739fbe37825b7c4f71285130e38484c3130d2d9e36986d10e112d3e21b8174969710fc8e84b4598060fe453f4b4187f20fb45e643e5815e0f922f1c5e30bca1c2259ac6130c1e15c2595c34903ad2ca66e48de308da349a58dcb3f067a436a58cd243247e373c2ba8dcc962b1a1c6f44af98d0e3c4a577c4771afd2b7e2358d0a892719bc249445b808a0dc20a3c369071e051c249845b0ae12b6e06191c288330c2420c8260882b10548954acd828619bc2518492955f1a8c8514a9da16a172250cc65f026a187c06a8433143211f254bc643171d2a3e33d919494ef2ca45da4a61897248423ccc7992229162e53b858b07f2298462883fb1c8a0f9c3f08a8f07620e7c29b8e471c7e2d145644a8f8b160fe47214a7787f2162c3c390111b3929861fc858b14c127fe08584b924521a6c241856713fd115602e83650e461c8422a911094c30ecc7214a418b6209247b4824693ff2bbc1014987a4ce118a459c0ab08760f7a35fc4bf24bd191626081bb0a21162e1f983a91ca20ea42c58d3b07520fec72b83e707520eac81285590ab6290c72c83a9075a0eac322836107e6165c72a8da118aa22cc32080b122862b6470c464587360ea4726458b87ce1afc00c87d90b161564013864507e622ce1d488b31cb11afe35f864507e60fec4c383a908de39524c3cfd513fe11fc4c38a410d360ebc7294a41875e39724ffce510d36395a4c3cfd508f6261c34d89ff1b45261e6cf89871c9527fe7278987a4da444235fc64507ce159c2ad87d9002e1afa4b1d26d15911afe1f986bf11670f9c1cd83a91c9a368472883e124da10bc56446bf87560ea472c4645875a191234dc4b908c519161d48c548b37085c0a082f9151d0de60998b15227d0d463108f591f7d08e60c48333036d004606581d4801b00445a0912f17a600342348be8801b00445a0912f17a600345b782ad06f100360088b41225e2f4c006800504720de48a3855b06a108e60088b41225e2f4c006800514ee08e45fb842706f311bc557423980222d048978bd3001a0014364857d08de2abc029914715be156c812837907ce48bc5e1401195be004414582390b360adc5b78b2b061200340028367009a1bf41ac86f5084e2fdc13e8f651ece16042ec85570abe162c9528bef0c861b242cc88b30d35166e5f486f500222dbc11c8b2b06121bf41ac86db0d9626a211cc239007e09b453b43518852409211cc359167e2f0c1378bf70bae08e219ac09903620fc4060423986c600445b7828b001a0014026821f0b023c7c3c0878710720adc3218f7f0ef60f9c2cc8af917dd004613c8bf704d62cac56f827714ee40443be879506920d2c4ff804d06a20d6c04b8fb7222a0a04008400d95be08e45a08047001a2fdc2cd8b6f04561e0c3e283350d7a2eac3224335801a2fdc19a864584de2caa19ac047045611c45f487830f8a1df43ca8239168200345fb83091f822f0c19a8415130e2b6a2cdc00d04f22fda138c5890c2d08e6897846b17a500362bf835f009a087c4ff835906a211ac5e9912f1682190c56f804704722dbc0068b2b167e09c45e18a770bae0fac04c901120721df43c286bf0d863d5c411874b0792167c2ce859b017e0354827400d84722dbc56f804708ee2abc2388be908d62f4c8978b410c8615fc1af804d043e27fc1a885d91e3e1df43c287810f52208c3a588390b32166c5f78645151649f407b831512c629dc1fc9119001a18224b1c1fb03da485c157825502fd191602681fb03fe07b40fa82bd055e2d6211ccadf008e11ac5e9912f1682190c2bf85f706be013410f86fd06b21bd419886c904661b643be87810f5220e45128bc322362cac2ec83090c8a208c11c896294371b247da49fd809e029c5a7498788d611c45e984b917d124ce29390748fa341b415341dd8e1e1f42076c55b0c2d039e07381dd01d924c61aa81330ee923be0f8832a912f03548138af4912b0e7c22148858d6646da43dc70f24391b1681490208d3306642828f9b04f60752322c64306120a4a2edc6710d3115a6310855d8e2e2e2c2e4454fa48235022a5d2111519152645d88b700610ede07d9270874f) (ReplayFast.packedGroup 6 0x2334069862115162a3c032888911a6085438d820d0e261a64462851d03221a9c86a88ab05e6461c12b4065951e2a2c3ef8229044e0be47fe88c9115e21e444488d30e6e0c4403288aa951f08a4460c30105650c4685882e9077e2062032c8c91136034c28d862106ae08a41128a8f05f623042e488d300ca197c18888149c970b9c1594e3f8452448270cc6ad09fa1b6a6f0c71b20bd368e17d88aa917708a445d923a951708a445dc2ff05651cde38b88cc8ad7082c299431b8452089c17c8ffd115d0be617c88d8863300e483442f98ad6226c114822710f22334310873705f2060c19388af0312064444788c5063209f45f685f706350be62b58737119a1c3c44d862110f2034c34f83570452089445d88ab151e0bec17c88c111a6222428f865f026a3e2a45dc56b0e6e2334387889b0c4221e4069869f06ae0bfc180888911a604cc33090d51176146c45e84491191214e42391068e6f21e410682ff11111a7e34e869f0d4243c22b5c22905650c6e2b588c886331c3c44d80b50196416c45b425b8632096c18d42fb8452089417d87368fbf232410788888f1f010488c46498c92457451447358bee09f212dc25b0e690c4618888248f1716d412b472d862a0b241658f8a8ad713a4815455f919a15ac01483e10e5a157c43c81dd911e02f410488bd0c3e03540ee88d88e5b21e444780bd041222f430f80d501d2231483b874e8abf157c00d84fd0fb22122311d29310a5097630a80cb04b90cbe0d1832e8aab08a411383411ff90efe09987610f62057c89f8293821e437a0adc6430b3e160c01d835f00b6087c15e80250f221e3c3c587df0e861f54396855522b62c4c03d837115160a4c31183bf01aa056c0aa818d1ded367e0538f6a9a8316642bd85bc9a1b00ec42f4d0989be13dc27589f09a0b082c10488f6865f08a411386b9065d33be26784c90d5a146262ecc5b08d6317246bc66911ad2fde12c8be9816a09f2585c62116152f4e376869297571c643494b9981aa45ca5c2c6010f392c2e11a828894e30cf44304a358ce20b8a166c20f02660b323afc6ef14690d1e28e83468dbb0d04430402b807600aa1a3c1190ebd09d6357871b068e142c538908104ea1b72557c46b1dcd2ab673f8cda94d73a5c2358ea8946b1bdc36d48ef9db633dc1f88ec89177148445d48dd96163a9474d83e91d691c96392807c91af11448c948cf99ea11ac68648cb9eaa2aa21dec0d50779231e1088fae91870bfc90448bf8666401a45dc627146922c60658b2a915b1c742a2463b8c9218ea44fc213039e07c40bd488d8e2e187c446489187da3b0a446c82b103a2c3a1dec3bd207921f605e8afe90e302642f08260902707dc38447ab95be33ca39bc67105bd18ee07d8309052e1eac7e044e1832e0c9a26ac46b1de912de10e803f013241721b6c21d0b02175c8a9436b9eae12ba1aed0d106ba3b141f98cf286cf49641b38ec507e233ca1b4c46b1bc50d761f5835c86cf0fa41fb8d0286bb0fe4681423798ea06de2358c8882770a6416f82dd0dee23ba017c57f212d00ae7d8807c804b167c910401d803a232c225801d036e232a00ec23711ba04ec5f488c706ba02d4467889f10fa00bc012802b003a2bfc26a84d90a92032c448413b86ba02d4467887d113e134409d8aff11950d7643e823711ba0d74465836706d2141c285863a86d30d9c11b88dd06ba232c38d887d06d20dac677836d117602f413c8891096e3c8c221849d8df21b6a1b6ccef046e185446e436786ba232c09d8cef046e237430a81b7889212da09dc23711ba3414463851d119e227c43e80d306ae134428588910412062c07490870e9e1d4424e8fa910161da44618fbf036e214c09d8259066222c492988ac86bb233c43e889f06ce134457f887d046e23741b6835d118e2f44280863a86bb21f44678211113e1884268902b09c2408411b8b9f0aea2a2440a8fa9105e16647df85d910162374438835d0e6e0f9c2868f7d11221a8c4094737895a227c467887d09a2408440a8fa91f7e0964295823711ba22ec2888737210222c231dc8bb017a22421b3c8cf046e23745f48cef118e17dc269836689c321f410888cf0e2e227c31080d3046e2374438802f004a00ac1ae801d09a240ac8108b9f16ca205440d85750b2e3ea43f8880b1e6e3efc81e80eb012e17841f980351efa1524304850d0a0220dc44888c708aa2aba181c0d305fb0844074423785fa2244270863b046e140c45d8601119d08de463888d046e232c388887d0422408c40d8f37102a1eec7d4889f01a613842be86c90a360bf4181835706ba233c31086010bf22bfc7df80eb104a20bc01a805b0e6a3e3c3cc463b89c218ec446c23711960bf444884d109ae29aa31dc5f7046e232c388889f19de02d431d887c89c31384467463b81a6159610890c12045138611b88cb09c213441b344e1846e232c17e8891170a231c26b8367913e18845fb887c846f112c27088bb0d7a233c11b86010a6e0d9c1b68f0889c322ec35e88cf046e180417e889117a6231c270836b1e020ef422488be85fb0bf446b86bd23991276096836906da2a3424e88ad02662232181c36b06da1a845d542fd9a12232c278820b0e2200941b3856506d60db45cc886d116206241999023102a205c3dd87691d4618ec556828b111a043c237847705fa)) (q (ReplayFast.packedGroup 6 0x1e643df83a9143d1efe23b80f3140a1e640fe8a0b0e6205cc3df40f381e621de0088ab31f32287c21188730ccb11dc50540f38f320ec455b8a2300222acc7cc85230a4e108c07988730cca04e450984ab10eb19fc834487380222acc3f4c5230a4a2a4a079cab701e61e640fe815102e6199409c8a13152245023dfc68f1fc11e66519852995c600e40088ab30a4614a43cc8587089a0f9c211842106e229ec8268bfa8f33004455985230a522e2420d844c8df71dfc3938bdc84032b745b68a8683fb07bc0fe86fb040207dc5ac83a908ee2d3237dc20103fa07bc0fb8a9516b21e6437d8b4c8f33004455983af1f321cc452e46fb96da11ac5aa46e38b8e15c236bca2d08d6287a360c64115b11a8e1b192028d3f0fe48a5442b807210aa34ac46b15a10af615e80248ccb1994022803b1415199654d8037143d16962d283988c930c2432440118de61bec26880110cca1b5a008c0110a461494684869509a613744a846958a4a148c684894d09d2252a332c4690cca2db423a91708ccb45b4238841d17050046008834f0d2a1374332852313a91a5633285230a4a272a332c0110a4a13a4269834f139d00468b684d103de07dc008466389d2241a2dfc10f0e61157e2a489df09ba27a22a4c4e909a6278a26cc4eb09a62502079c05b00ba03ca26bc6410c862e0c5fe8b368967118c35486da8963032c0eb432f8dfe1bc434a41dd8cd2464a016c8cb222100a615382a91685008e011805f06962362011c1dd088a112419780231192226c388821109da408c40d884707862332011c02d004600a400d8548865f017c198889b10fe220c310870f0c023ef431b8881108a0cbc427887710f613e41a4887487871c3c300910687831d1c88c421b81a638fa0eec8cd03ba21e454e88cd09ae21e445e81dd0422226c310903115ea157c7b7902f113616fc1e083c306c6034c10d84b1204238fc57f8abd102a00d402e85750b2e202c3048f7d106e1a8c9398455096912c644d85bf0422136425884b30cc6422c79b881b22fd198e1b182111136034c38b851b0c42017c19883570ad245fc5cc8575102a00d402e8fa90f7620943cc825b051116fe1e1821101a61c5c3108fbf16fe1e947d4881d0eae210c8118b0f01d6441c31c80350aea45922afc879119a135c45e903103ba226c38b86210abe1e944258fbf220e18e42ba85bf07de0fcc57f45c189de21f22dfca4f1eae3d2226bc879119a077444d8621042240bc45e889b01a6135c2788e3f0c4242ec40a8fa90512016c3dd82110e2e20742fe851b00be0cc41ab8b6506c21a7c41588af0312096a26bc89b0c4208442e080d30e2e22f444786e31136034c31082110b82223c3d282891f7e17e42fe87170a36135c3fb875901d603a402d88730f7d135e44d80d30c4208442e0888f0f4a0a247df85f90bfa1c5c28d8357043640c457a8363013e018444987bf21162bfc3a784d70d8220943f486650cc616fa449c2110e2e2e623dfc7bf00be0cc444d8357043600d43cc91190d421d1c415927304b5223e2fc8211103a1d5c3fa90e901d603a401a903101323d7a2afc81d0b910776464888f10f223342af8e6f03ba224a737c34900bd223e2af8e6f111d224e22588928abf017c13b8279034e00b4011802900362324225855f0a9122be02f833d115d39be1a7805e82f304f40bc406b80de01aa733c0bd1f39398e0d186b9067a46ea72ec1a30d7243d4230832a8a6713b42994e5584263fa40e744679cce398c2338e5e9ca703740184e51868238ec5514e4d818e030c3da4e3f84223f1271ec047152228e2510ca2107052de635686d88f9708743e545c189da2de22dfd0910049151e2e085470b7d2c6e2d492628c47188c46b401d803a2c6a59ac01d166938ee00e90e4852300741484da3803a49ea5f1c01d25492f8600e928096e30074943409d803a0272581c01d211101fe00e807e8cd700743354a8f803a48c2545c01d21a5290600e8be291a700745f048c5803a477245dc01d23c122de00e91c89157007458145a1803a1682444c01d21b9047600e811c9027007484946e1803a1b823f1c01d1f451f7e00e8f32827b007409e47b5803a3cd2018c01d006115c600e857085eb08a411282f51ff11cde0fa88128e571c3c82d45ff80e229022cdc3ed0fc5104e253859a828b029c20940f5828a03d2208c411254116ae1aa90d4836b0ccc0da431b840e407218ac2230e550c461aa8fa485f316ac80c4193832647fa12ec0dd240101967ea8bd080bf21e403288bb05f2233402f8211041a232444484a7168d019645d825d05f1017e44d8621044e22dc02f827d0bee019446484e720550196113827d0bee22dc45d8bed118a0c4403288428623226c8838713151e234a032c89b0fe23dbc22488bc80bf22dc44d80d305f202d413d80e90e9e1eec39b85ff00ca017c28d851d1192378446240658636019445d82f904523e3c46285051bc238ec27388c880bf226c3108fa9105e3efc3dd887301a60c6c032835706260c54399805f0592096c455882506221c5c46447379136188406980e90e9e3ea44178fbf063601941ab822916e238f47c183130e261ccc46982c91b451a66724858b19950c4644d80d311760be41ab8229044a142c83f87b5210d019645d8229044e0be47fe889b06ae089471f88af10f2) (ReplayFast.packedGroup 6 0x11524afc22124e522268dc8888924f25dc493833312bd3c064dc865913753ad62798950854b00c40cd82a49d573b5423a8d5e9d5344b413291ae9d4b275427989b49d270b848dc87de9d070ff482890229cdf25744b98333124939a67ec84ce9ccb0d2c46c42a580be0a9419647e98fd2046a6bbc109023535ce15083289abb26243b8891697ff2ffc1fa83f715012ffe5ff83f914f9351662d83f918c5338e14f832699a332e41f98ddc96f31b7c5bc85108657477c00f91ce854b0994152832a97f72fec6354cab967e22147f64ca389d226ea609c20f122d2ff65fe8c1307d630725fec3f907da321a5c7c99f126a0ccc4dd4a9d953a2e3a4a3c4e7128d2fee7598dbd253a3a7a2dfc10b0b7d251e27484eb128d26760998135133924ce4998138815f02bc1ef4bdb8976143a333c2070ccd2f5e090812900612f4e23b846f1d2521d6093811f006107f602681fc86db0d8c1b641f583ea21d25d1c1f101661f7a5cecb0304bd2e6615b8b9588c2402a3f4cb710fd12e2615b90cd054d2e0e0f7812a917b018c45e494396fe277c26f894296ff139c26c4b7d8cee16ca54bc677152d2dde269894c80df01bc0a1839896db338c1f98f2696cf14445bc851896b339a466883f91cbd168e2d1867c96ab01cc5814999875e0ada328c651056514ee48b853b133127ee33a9044859f04cc4fd82ce969b11bc75d4b3788ea31da592c4890271051e2b681471e611a263898688963f049c45b4b1b8cf61a52571c6f715c52c3e248867c95e319ac34845a78b4e1a4c338824695c717d433a49c7803e271a56ec4d71fa92b463438d10956f132c4244ab38cea04e2558c2f70d252a8633882f717552a7623b86e0953717943598570926724cc33b8570930f261c4ed4a97871e16ca513c98f144e274a245c48b0235198e2698662952b083c4714a9389d23f3a016c68700592a465f091c6950f135c53dc10b1fa929de8f78d7294cb328465583eb194514ee1748988838b071429d821894bb11d423b8e72949f11c46a2494f92aa13a44a74a4d88ee11d476a46758cf219d42b84a4797c22dc426645ef8bde04e2519caef1db128b608d8933029d271e013814e88e7369c6d884731a391ffe3ff89c6944f0ba448e4a238152037a50fce650d0e3aba509c66b0d25283e0b2816d0235282e3438577152d28162d987e293ff236437b8baa93c7182c1ae49958ce21a4a4c3c99505d2248a4a0c68719d1241e677851091b31c6436c41d383e607ac0e948cd8dee2f4a465c1c3037a046a464c47b095522f60a7811a854b0a942b848bb88861132457c5791649226e8e085a0912707f4123488f9606046a441c1010061220609e8f7490ff02cc018487d97c2131a43ccaf1045521de88f891e90eb1bf42664873a1ea2cfa39bc7b5092108be2eb822e863f0c7c191827c898b131439b481397c213320cfc19f033600c23f4c0af07c510562c484148fa30d6c0a0811a8f7f2d0c908479987ae1ad494184428f271c6c27e85448ebb10dc806473180da01a408d47098aee3cea380cff90de7432423046e19aee11a42388d5c8daf02b408d469585e622ea265c3e107be17bc265468fa46a30fa035c5810459003e007806a8ccb003c58d45e3801e178a261c00f098516fe00789868a53003c5b3425f801e097a0b3c00f02cd149e00787d08a4b003c4ff4523801e4992050c00f0141135e007926688db003c78d4465801e49aa0b0c00f02c10ebe007906c8217003c0854203801e204a100c00f20dd018e007806283fb003c7ee41f7801e1b820f7c00f0f2504e600787088237003c10140118be602c420383e0801f04e4007811b076a07bc5eb846d00222acc558873114f6108c3f441ef823604e45b68477156104e609c83ad001d04e65c4811b8766003a079c59f1045003e08d8a33023604e408d800f143e03cc8a583e707da1b5c88b8a26801f07bc08d800f05ce00445598f991fc228141d785bf1fc907be08d800f05ce1bcc3808693075e287c0f78b6d0cc907be08d86d6827321dc502411b8a52003c17380111566148c292811b0a1e144409c83af172a119209cc139001e03cc29482e70de61c04235847703de05448848fe083df28e43c287430b0e00e436a8b13148e2db48ab8aa082731494291811b00222acc28786bd0a52003c07980390a4e135c2c28f1f0f0a1e0c3a188410cba19fc34384ab156e05441d28b1316ed046e07983e7229600e40088ab30a46149408d85851e3e1e143a58423084210245328b9d16fa07dc04c914e8237004420d8ab281e72b8c07983a9142503ce543820101e62adc1d7869481e7283c0078a230b6a0044559810f0e6229347cc887315a20f9c3438a76801f1e6400780f307522b42079c0f3001e29343cc81fd02361a3c23b87308237003c3cc81fd174611dc543400f97b61efc01c879903fa003c08d8ab70272288c0b988751fc1046e34783af17462a6a007c0f30f32043c0fe87bf001e004455984212249003e0088ab303de003c20d8a64801f0044559800f08362e72007c3e70072148c29390110f0a1d743a58879034e0304007811b02a212ac33f868f156e288c834487980222acc20d83e700222acc29185251fae07de8088781107216048b7903b163e175c8638b7c83df043c0088ab30a4607bc0fb85250a1e14441a781ce8f7f))) (q (q (ReplayFast.packedGroup 6 0x452c1cf8a0d1a122ddc4a7865912a128364138f0b22223afa2dfc021238647cc5b08fe308fe00cc23d849901da086438f83e7088a037c8e085bf000a180c1b8914b0f9e2834575927715a507d6179826f04f2357413c826f12860bfc179830104a60924128827b05ce0aac0fa45ab81a618842d541f5968607d42258499238603b47ec927f0c2e15cc53ececf14ce08ac3c287d5073e11240ba8a7d127e196449e4e098cb224fa53eca7d09ea13dc4dd4a7d94ce209c5358f0b119e29f405e83710c7529f65938f891c1107d602f85f711de184c307840b23aa1c7c25582190042470c08781f521820e7c22280df21e2120c08d84c50c3229f486a91991ffd43568ea871f0956120c08d84c50c3229f427b90d4a1e3468426450d5a3aa1c7c25584830236060c262861914fa3d34928902f23b240027a6c65913a529f64ea902f13b123be38f84ab1e0211ec10c91c3021e23bc0ba84390876435408784f5098e02f453e88cf03de413a477c8ef073e1df43918f4d21ab3ffc279894712a1250e129824904f2017c3088943202b1c6c36d86f70df21f8c1cf85b29287183430a861105fe0bcc18082530492094413c805f04de09ec25582a314ee1b6c3788a971c76250c6aed0ab056d250e36d86ef05ce0aac8e183e31286195253bc6f914ed250e087847b08fe40544a18d5d13694056477877d0e463d347ff84e712953ffe49c890d0ee224ba7a6c4f521ba131c05e8c19222233fa263c8f721aa238a151c6150c22017c35686db0dde1bc454b8e3b1522115c15582a3098e40547a6805502ea07c412e80309d9f3ffc23891e891df3cc45338a391e3e15ec4774ecd89ae3f62763c47121e118ee7228e251d9e18ec7634b8b9d9a2e2a878c4691da1253627984f509b625327ffcfff1b953c2e76d846b1e153a5e6de914b1d2d31ce238846918e50fc61f883f71d213b362388ecca1d311c474a50098dde4302259d009096543963c187c5066d0ca65a1921106520c9c3279158a1bf45f44da50dd9db634541f68efea1b726d427a89389297250c26d84f51295328e2738ca2a1ab1dc447650d383321322868d1f516863424863c95109ba252a851d0a30771430637b86ff126542ae15587bf0dc1428e1c5844ca12f03b47f150938c1e0e3c8af83af166942461ab9296a11b0ecc2a2508b817a039a438cec51c4621c467950899bc6365c6ee863b1b4141fe5a18516a0ef47044cc4f5d9eba009283ac7c506751c0e37b86ff0e0624ca766c4691d991efe3df912c8fd3179c21d87e89ee302c419282689e070fb41fc8f028c0b3dc430247978f2e31ec1fd8c109fb73f6c72a4d79a00a35e42358d62a0df2f842674c4597ba16ec2cc8c44a0db2c0c7fcc39f00e53f4602d85991fa12dbe4a38b6f13d13ef62048518840308047fc8fbca0bf44b435c9210a0bb1f8c36c505b801e046c05480309fb7031c061813d1fb51b5e05486d69f7b08047de4f858c0e3e14035505185d22612827c4810985413621d811aa07310346cf46bb864a1aea1cac14b072920ee89b883a8ca319447fa4a2f8bb228ba63bc3f918ed351623b8c2c94bb11dc652439581ba0e52527ca5d149e34f2606cd45181940ae497890d05d224f2055c0ab07c53dc67b883709d1700c406d83d901652e8e0fc8ba299b7336c1fb83f91d15336e66f83f519b53c867908ce11d360fec74b50298076011c61950279ce6452c6d84fd19fa216ea80ec0a1019928be2c08a2f1e3d406674a846b1d4d3ff613292129ff309942b84ff58566451415c4ff1824207da655c26b19553fbe8938f1e9fd3397c8a58da49fcb037c0f746bb8be21aea246c48d14f501be03783b89fc3014c5474fdf83da07ec0bf4fdd83d63fba7e7c39100e53bde30f8ef69f8b36bc8a58e708f131e243844fbda0c215c2010c01500413ede379912c9f6b04141534fb1a01a0ee27d7c621205d3e565a18f949f4b149c153855b24292dde68484e916ed3d5649e89a70666276a732cf551cc9329e1fc8ca69f470cf48c64d259a4a48f2553c57b0b322a9a7cec5e304e13e6e4c789cb138a188c4d14f999bc611bc6934f879c863b34762863b1c453c9e8f892549cff0a7415b4d778e3e178a6adc1f11e4d33565b884ce95c71bfc5714aad8a9612aa082c1051aed2a7674d86c71d2d29de54b87e28dc32a7423a86e08bb71c742ed43e99cfe2ab47c383e919a929965328a7707e60fe46ad4f8f8c862b622f7cba90ace1a6a262c4c50b7d17ae2f585ee88bf12e422f437f8aae0dfa7c3ce7f19a5284e3088a129eeb1c6436d4ab386b62aca191c32316bb2d741534f6f869627fa7b2c67111113d7e7b48a6115193d6676b84771af93d5637b86ed0d213cee79d8b3e9e9703e49468b3e9e931b247c34f3ba51a42ca79ac42122513cce113810d225a098c0184ed59daa452c6f3456d8ada3fc459a48638cbe218a076c56701d93cc67988f331b960fc46584f3387d20fb465d4f31996a37141fb8dde9e5b36ac65783ed1b4d3c9e0f481ce859b0ba4166409d80be02726b9c58122dd2b0603f8ac091a719ec46946b38d6635ca3ccc6290f3127f638a8ff4882f105c4fe4f1b8972103c2ac83e3004e156c2314977811a021c446c023006107f611a81fc868f081c1a3481f8076207a25bc363096d154e28e888c86f30d541bc44558aa6) (ReplayFast.packedGroup 6 0xea45b549439af611bc782485380460e6c429844c8cc72d840cc894289bb198c26e4b7d873622ea5b4c5410e3d1c163828442969f16142c185771b99213642689b896732dc48374b2584c60a7c4bb4b21815a416a569c215039d1f3637790c10b5a1f32563c643227208b24bdc02305e2368a4bcc04f12c30bfc095495992b225844bd862312f12ace28a8b8a93eb3c8c79580729213452c1b445a381da168c7ce42a580be2cfc05882a486a31c4c1a8490582521ed42dd44dd92121374482494f929e13ac27b89f494fb04a45ce46378e2618da21fc4d7087d29de155928c948f42246dd4a0d85e246ca1e7c71b0a6e0e7c1e74a058076011460f4523846a01342b191790a45280606180c7006105e606180c702f1263644a86f92195254611a804d1fe105e6109811d02f1252e5bf894a92873f645b08563102524ce8b588f8912b2254226478d8f1a44620f5c1f303d6073a426c9b70e2626bc290861f0c6e259449a88f3122e26cc4c4884d01a608245f7492f8c3e268243fc4491f61214e06d8442901347543bd419383262e223e3d1fd0e221c5c4fb448b891604e206dc0db1ca51276378849c8ef726dc4b28faf136919968ea86650a5e206440d87b11e6e0bf405e893d125e44fc4864665a3aa199407480bd127119963a987b1131e274c89f891c87270e4c5be462d95aa41320fac46b03e916ee0e081bb023516ae12983b88977374465983ed1b85122e0fe862c88af2d4c0ba8bed238510fe7f184bb164a3b321cac1bb02520e5408d40df8602037a1cac0b30f6907d62d583ed196d07be2c291391e3d06be15b87bf2015037e0fa825104f2017c137827b0bee0b9c1ca824904a60bcc17f83b9035e1084155845701da037c0dd8121025210fc2268bed16a63f8c2dd877a81bf10848e180210a322d3c29f84490a7a037c332800503de122c3bdcf871e4d199600681ef091616ee56f8f272112452c26ac3ed09a9115e21083b904f2017c137827b08ae06ec0908129168e1216226843f871a10fc21b887e88af0ee4306843d0da61b44087842109a209bc13c827b238600845a78457090a11241cc800d0cc912161dc860d087a017c8518e3b001a3ffc79384d72112131c7c38adf017a452a22bc60d0c2209e402f800d12650e560fa825104de09e413d85f708ae1214124825305e60bfc0d781bb024204a4185827900be09bc13d84990842143c22683951d15121612982ff08ae07d428286d30da2142c306861104a209bc13c827b0bee12ac24282b70b7609240d745bb80be2acc5568e7f24b5121613c805f0c221834369870308f61b4428586150d7a069c128826f04f60aac0dd812102521214124844d085e0e5401880db016610e4294804d131a180c2dd8f1f158e2b4c5658ac30612202232ac7c7067116ee026877d0f061c8c3e2915b16d22c845008b3888af07d4128827904de09ec2fb824904a60bcc17f81af08ae3cd20d7cc07056e0a2c3df8c2b1a4a34c46bc805b0456161490f8599035e1df43bf86d51e7e1c9c85e85bb227e1c4c42987b288af07d413c805f0556115a2d5c46b1bb51216242847f071e195471d44578da61b4430686150c2214dc1cf844d0956144422b87030caa16aa22bc61108ae12042d5ce3b115616ca269c71f21250e46076844d25123f620fac1f504a60924128827904f60c0426981d7024204a413c826f04f62e2c0eb839117da112c5a3909687230ee47918f2b03ae017c2d5871f05460e441c480311606113420580b28b570ee43088615089a428c12e8389086e291c5b044d385fe0bcc18081f504a60944137827921560ee413c827b056e470c269844b169e16ac38d86db0d521ab433bcfe3171516ae22585aa8b7f43a475645ab86ce3c02269c279056e470c1dc84d3098b08645c5810323e62d2c006848b89161bfc2448adc8917178c21e8add098a122a269c27b0e3e18545a783671daa26d427589348967017c30887e30db50f3e02f86110b7d0a8e0eb805f020612cc5b08fd90332158c2ad80ed0c9e075440983cf03da3e8476641f583ea09e4137827b03ae0aac0948121060205cc7918f2b04a60924128805f0546134c10a906d03a9134e2d584ab1d9e299c2c2822b0efa1c8c533847b1e56017c1cf84970dee19dc3398b51166a134c4138a6b1e1644447278ee7249e38ba2d5c1d70b5612645f68b608b573c8c795805f09561c7c240847f00e62c0c01881d5016607b420584c308721132151c27904f607d40eb82ab060205cc12982490c221dec25582a30b551dee02f90148b57184402f8a770db61bbc3788655152e38ea151c6150d7a07d413c826f04f6075c15584e102520484179830102e6043c7918f2b034e094c124825100be17dc17384b30e161bc438d84ab08f60a8c23f8fe300e618f42268b03088607541dd820509a61dec26389431d3e37dc2d5916b0c42463a269d0df09ce134c4d9477b898e0cec3e489430b561dec8b5862112c9250e4e8891f0ee226423bdc5ab22d6489c74185930c3618841af858311321dea2d5c9cb134624744c789d312da14740c886a70b5523be1cf8a8c85cb1f7c17245bf8db61be450241f583ea250c17f82f30602094c124825104de09e413d82e721560adc2df8ecf0b0a470c47784ab089629f2477c5bf1d9e299c115877d0e4611ec24c88ef07ce)) (q (ReplayFast.packedGroup 6 0xe9610c84ab05661efc807828b0bee008c26886d30da21c0c7fa8563048e095c1d2849703e207e40fd8665145907d615987bf22aa04040a88171024e05940b681f50de21bd4369922b0046345c22680db08861fa421fc0571d9e299c11587850e8601f4213cc73104d07d60b6817102a20acc080900f0d7a45542fb86db0a221b447fa922b0c9a18f42b184ad09a21efc11a824d1a2e091c0268b4f00ae1cc41d7848b0982186421781f5084e317401a807d0e761cf47ab877f1e3e36ac796927883eb07d44da916b136d07d65a7843f090a07d46e68d911b8a12ec11085e106c6165c510448594ce08ac3c2877f0e861c9c03e848518f21a1c0f7448587da32144198c7c887f10fc87d81f5196110fe608846b182908060ba82d5057245540ba820104f609bc16a82b90566040421f8485098912fe1718ba3097e0f648e98138898b03b457d871f06fe008c28c9247009613142e6824d0b4244ac8648ecd10fa2aca262c5190e3e13141dc448586fe008c04781271916146424285cd049a44ac4098701156512160118485077110fe0ba820104de0b5407682b9056604041538b43087d119e1269013048d10fe28a82b3082b1efc5c5420182ea0b5415c915504de08040ba82d505661d943df84150b85109e669846b19ad10560ba82d5056609bc3b287bf04f61eb43698a270a7640ac17584ef119d0806308860d0046023c10083dd82820f3e33a8a40840305d416a8c8b04de3f347ef82b31fea1efc3268b8b0a2214a46778439238105d6100849903260f741e780ed0572491c159915523863f64027804b082a0a641d88257046a109c29b846723ee3d548ec87130bee11244fc817507d2249a213c2350bee14dc21384e3073e11240ba883d07e22fec27a893c87e3250434383f121b9109e8fb8f5523b22e3c3898449134227e449780d5098e249220ac3cf03260ae41ee8201248e012c010837f04e3091c915420183260ae40c983dd04020234923420183260f3c2fb82b304021c2c138825704f608d420a8299084e3d5449e88fb137202f46724427943e47dc8ec89f91cdd10561ee83cf06fe0084123436799fe345465d929d18310bae90380bd205509c617582010dda064c1e780ed0b9a09c489585e906ce45541d08b6b230219da1b3c6ef05663fd45a1906103e20eac1d0849508290bae29e820183260acc08083cf01da2bec1ee82eb0a8a079c100825704f611241bf91550042115c43f8247232e0d9c7aa85be86cf287c1b38b8e840303b41bf80230b9a09c47ce85a1075644ac10085e5099a3e9433d841594d22e2a175c3cf01da064c57d8427082a095c1dc887f0892345c175843f1ec5105622483cf032609c42f48415084e134415981010516043c1ee85f70a2e46cc5a1877b1eaa24f44d388fb19ca082405e87bd13dd1dee78091f123ee47644978713134203542638e0880df129c10b844900de05fa1eec3cf01da008c0c984a7042e023c0bf813f02fa104c7fa8b1f1e3a098c83f8fe6879f0f3c0c987ff1fd6183427e844907ba008c137827b0ef6049c545808f202d1ffe1e787ff03260acc15c826f0eca45543df85c28fff1c6c3d6c19305660ae4080810f0bee1d949239155004214ec903902b10ee403c0258209017a1b6c0b484d11126095c2da863510961dbc3ab8ffa8ef7279c0be808b15151d960c980230572491c8fc804b1c7612ce2e3824304ad0f3e308860d00461d9433a871b076214dc1e7824309651d960c9871b05720acc080900f0a6e1b6a2f1cd1704ad163613787be86b7457c247419381be107416a835b042a09e413d80df22aa075c28580ed05e6064a263c209017a3e0a1adc0df07520d6a248c7b1227d0d6e17f80df083a0d6a208c76512690d6e06f858d06b6185c1378279204a1f6400c84c708220ca483081f107361242208c411056d131e13c80df0b1a409415b835b0c2e0b5413785f708c2131c5a18fa320c2145c0f385450e3a112428b8943129a2132263c0df0b1a1f6400c8279204a0adc1ad841181da0bcc153435b85aa1c6c30a827901be163481287d9056e00641ad86db05e6403a1adc2790c2a037c2c69025056e0b5427e921107520d6c6a8846f1d4d0d6e06f827905aa0ea430a858d204a0adc27e92110fb200cc35e835b060e3e64872822a86b70b5406f8449075209e430a80df0b1a409415b82d50fb2006438d800d05e641dc15342d58602037c20e82d4832b065405942d581be0ea4263871f01be163430b827917de0adc16a837f01da4854208826f0bca0e6c5be81f303f207fc19685e3225a2c3a16ac35b05aa178a263c0df07520bfc13c84c7093a1d7c12982490c1a185413d80df0b1a17dc65b81d7056e0e6c2d991af128647543bd84e721b5131e30680df0da62bc406f83a9098d1b4686591c48ccb18648ea89990ef619943d688f6898f037c1cd8615089a109c306826f04f2008c2c685f705ce0bcc17f82b705161b4437f86190c5622ac8d786b3091e131a3d6d1d5126619943d644c789a2131c2828f9b22d6275c4e687ff123d131e8ea877b1332199447288e30232131a332c0d30cc926668ea896d0f5b40bc4b746d181be1b443698615084e1eb400c800d1332149c01490cb0a2132de30a8befa2aa037a578c0230b1a0ea41d58af0973b35dc30b4b899a6611bc7064b7f8736) (ReplayFast.packedGroup 6 0x233424f82b308c22d447918f2b03ae069c7ba9223094a19fc2fb80ed03e63fd404884650e160f6426d84dd13c215244fc897489b70d9c2628ece87b30a541c8c4e709b613cc4f842959d9e109c785929d155e3afa0f9c4a5072222545a8829483ab108401181d50b9e0f6425281f30a310f66306856c83e712740ea84a5089a173c91188cd04f60f6444a81f303f203740f585a70e32143c1c884ce87b307542e780230bce0f642b6c6d314250f660ea84a5089a127413785cf119a1b4428780ed07b20ae47fa8129048215b22c6c98b13811626584897a864702b4191456d85ee3d921c9c62b072515562f98f708a5314ac3e345158d6e3ff2277c4d1109108a6114888284b71b9412d44d586a61cb21dfc2e9077d115e1f38ab6828f156c0a3422786c2288200ec227003910fe3388ab0884b155472842a380be2f8a0eac123084a00920d0cb77218d048e012841d04de115c0128195094e128404781230c2a1c7c06f8023088a0ec424e8235009a0ae4159811f09aa1efc0d08ff52382149a0d0cb4f01be18541f38023060e2d0c3598b350b223b3c5338f1f0f061f14151865903aa0684684833883ab075481342a3929e41a478541d58d0e3c2a091c6150e3e037c0a880231caa084c09182a3087e0752271c5890dc512ee1aa83468807198c2ad8fd8832b009420e80df08ae100c011826f0566065404684d508290656012841d01be491c012841d01be0ae4159810104de184c212840b08ae100c0118f231e5606542b686631715100e20184ba89ab12cc14e8b34898f478c29a41a19fd20dfc8a581a0897712ec1d480de89770094205839f0752108422284ab09760acc137828b07ce17dc01186150c1e184c38f88d30e061efc87884c71fd2409c5bb90d0898f475426a84c723aa40ac26a8a27121e25cc3db895689ab289c7d78876898f260c475891112fe26041068bc2898b00fc43c44bf988211c461b44bb804a008c0c9860f0c2612ac46980cb0c2a0acc38f84210e063cac1cf858d092d075658181d4893b0ecc91544578842009207ec0fd092d100e2258024874b085404e40c9819201521cacba305c10dfe3438e9885b7113406d82d484eb1c6c70c414189ce100c29a402583260504904802480cb3c8c7958b5503a900960a082b902520194011827b004a09d45a3871b0a160e9432886da804b050415c806504f62fb411f826f22aa0854011837f01da0e540128ff5060e432c7e58a9b0ae614dc2e1853b093a3724116877d0f2a21c2012c27b072a050415c806517da08fc8aa812900460aec1d282db049a0e8401284bb0b0a3722012c4bb1b9208b43be8f3f1d7a00946fe42db969e0aec1d28f6308ae092c1d185c305b612ee484849d89aa2b7a22bc87f04ad0e9610a853707660e7c79181d5118a2c0a1cac2b900ca112422b42db85b608b43be877f1e7e1c9c1ca80251d821a1c38443959c0237e41adc68715510b6e6e68d851b861a1c3c4802480cb0acc16d814104de420413d82b922aa04a42fb802300ca0d6c14e844d207e08fc090812901b60654018838d08861864383849d09a207041ca84ab0976170a1adc6110c1a38ec7fa867917462902032c14105b60acc137908104f6184430682b922aa048401180650c9a194c5e88b5306b63cac90d84ab17150d6e159802302820ae409082db0c1a1844137908100ca0a743298bd1052a007c0948b5301b6193435481c10da60e941d984bf0e0e0d6c53e44bf801a0eba25dca2722d621da1d2c563048e095c1d2848b876200321d2c0230252048406d8f29087228b2032cff50402234c0328b5285b7050413d82db1e4609bc07682b9024204a401183a50c2e44ac2f28195219600c47fa825d08990e960a0827b05b63c8c13780ed057245540908129004616241d28195006225dc12b8241202626347fa43a58ab2050416d826f01da0ae409480231e520e945a18ff521721a541ec844c874b162415980ed06fe455411f8b53052a007c2458ff5074a2e2a245c299048e095c1d98b8a85b709ec13780ed15f60ae40a080230376143c5a18ff505b603b41bf912b173a2f8433d8e6885b703b42878b431fea2bec159871f024204a401182db090a16ea16dc2db05ae12fc3ef41f7846a01340fb448581b611321f8c08b010a00c21f4c6ef0e050e96255838915590b5622682718742110a12ec0870482052412e42018cea15c445585c704860e2c2d941f58422469a0d0c6871b7d05d62f183b8828305d416a82b303ea0a640a080ed15f6080415c85190e3e455408085f7034212ac92391b3219209bc019804b049a23bc886844d07d209c41d2880887d310e482743a59e620e941f490dd0b261a1c83443a5874a0fa64a2894721a20fc21d2c3a507e22fea0d0c2d505660a640768afb057214648aa8101004605c4093816502da128423083b104ae090458f85f70046113406d87e90fa222540d08619129629ac1d2d1f522d647620fac17505aa050410082b904de09ec0fa427187d220220fac0ed05662bec1bf87bf03ea491c010804b04e107d628c871f06fe45540a881710942168c12b843f048d050610081750046183430881f50cea234c5208141095507d613d826f0c2218340ba82d50572080415981010f7e07d425592470042012c1d2875f0762095c1cf8247092e158c0f890ed054d))))) (q (q (q (q (ReplayFast.packedGroup 6 0x18365b884628b530ab416f44d989e621ea049c9c70dad01fe049891705fe26dc2058093126a245c03f89b9109a26ec19882b90566047c4b285a90b9a13622d4c62111e6023c12b8235105e1e9440e89fd136a104c35d44d992ca188436f84d111e616d42e38b9f0b5226d2049c4d905e6024c4db44d988160cc40a8893505720acc080828b133e23cc0c489b709b225948d988710f3d1366198884d13761a7431584d88a631e244ff44d98e7a26d442689bb06622de438c8331109a26ec36f84d1137214c440a8fa9136e0cc442689bb0dbe1344479833110f22592049c989026601fc4dc866102a214ec49a899f06a622d445c884d13760cc4389840b09b237844d9865b0cae199c1a3876109be1a9c28e818906a61dac4078829211e410c30f861b0c3a024c83244d9931201fc4dc87130266054429d8935203e26d203fc84d13760cc402f84d9136a01fc46c8f75136e17dc26886110c1a19ac31185b50d8a23ca311c3011755136642689bb0662129426c840b1cc91366205878880ff21344dd86ad09b221344dd86ad1366267c198805f00fe2b0455089b10c46262243ccaff17ee3efa438c25904f921369538934907b40443c2874b0efa3d5c01f85d701320f2c81d80c1095a2efa247d009091d1d6e1838b3e8017002c03b875a906b05b40b2901c904f0fe482c43178b0a3ee214bc317052d201e5548bdd1592444450c8b1288fb012c0b891f2812b201c0f2809508f91bee2bd86fb22811d7e2bd805d0df91d264a891b288cf025c79e874910724454060833322dd0be621b83b885b740cc7df425f80be39346ad420184020d3c15c425d804a3e42100c0251f22048412f897702520d3c02f812104be00c428582db08ba14341008561089a095c17c825d08cd097e1a78025039219d4100c5050a1a0b6c012845d069e017c285825f07460ecc22682010b1e0fa43af4201869e017c094812101b607040dd82db004a117400688bd0b1e47e4100425f8a160d3c16d845d004a14340e081bb024204a402f844d01b60be41dc8389071a0e2c006825f0b1e47e42b842f98a0a142c1a782db004a3dbc0e4839f0956152c17c8b0704f90be61a7805f02520484286850b089a036c0e081bb05b6110c17c825688bb102c1a7850b2106440c36f845d04fa2c1c41390250ab20e6c45d80532106142c79790a90202214a2b6c6df0b763c942b64827869e420c881845d04fa07ac36f8b070a162df222ed0831f260d3c3ff86df1ece070c0e481bd0186031c55182db00be142c1cd83a923561174226842f04da00342b98557104e462423648278d122e247cc822d0efa1c8c413915b106711bc77248279afa35fc69c86c11ae90b6e1a780250dbe0b6c0e4825305710b6e1a780250dbe440c841805f0a1609f458382530572048409482da902703a417e854890131884916478980be1e223ffc0cb018e1f623f4cdab07d636d23e6c5811fdd142e1a7850b0dbe00961a7802480cb017c03247c7807e2bcc7bd448d891a046a3dbcfd517151eb609480548d830d94360478980fe23623bdc5d904c11d960208bf28ebf08fc247473d982626d2396cb41147a29b2383cf170e0e469476c470982fa085c7f0470787ee0fd4689470389fe439a380c08319151bf601c90f88de71bcc3df46f1855e29da344c68923ae3bb2208c94d08211b965728c74890f179c2438b208367082405e81b28da7411c5dd8bd88da318043658f108b53017c38d905c888316a422046bb8e36403c36c46b78dc214dc80546b3890629ea1d7c3af0d7604e2193d0b3064d1a262cb859f1c2119f6605858b18ad19de24485ad0c9619f233ac26704f9199623b8b4c86d30da46e44663972a0ad2324c6af0c571c6c36c46159e9609f2309c05f0b1e4172273cbfd09cd183e7fb86888bd30264937445988b233ba2a9c6610d4e154a2a5c54b1ed106062c181808bcf089403880308bcb0eec83845e38d7243d47de84ce89830fa424b40af898202ba2f0cf0307e63b222e1cb6d19d5168e2d18cf71a320fd468a45a38b463b7c1fb8f148b470fec1fc8eda8b4315dc2be8df08b2738d47568e571e22379c78285d90c9115b637e86d8820b046c08283228a93152410688f68a93136c48e44f99b060fe465444e798f631c41f98c1089c70f9c28c44dd99463a9226dc2111529134e5ad882f11fd119626584c8883b0d7c1b08eb88167322c7ee80b2881709e401241b589f206d21ecc1fd048d0b4609982d086d705ac0278163024a407218ccf6913f612aa14acadb1ed903b67638f0a80df1c4c3878954804b064c037841d004a03b40f941958af620d42de406f81da07cc012861501da07cc0ca808f004a183c011806f04ae138c01180251fbe108422584450e3e226c26b8b8a83e7173c34b406f81da008c11a824d0496013480986970772065401285b11a2e01bc30786130f9a1b3c269904483ab470c7f2812a81db0ea4076412380a6491a076c3b304f6048c2e784a501da07544668f75093e19fc137839f052a0acc2308319081607ca18cc94721a23b3c2138ec7253a11c474742958b9e19fc1598461052903b613d81230b9e23340ea849f0566118413790cb0cfe0ecc1cf849d075208d4076840b052a07ce5a78ecf084e3b1c2388a671e3e0c6494e877d0a9a3ae4676836b1d7503b61d4839f0766) (ReplayFast.packedGroup 6 0x1b5a247c005091d121e002848686d700141b546b3800a1aca1d7c005075d0416002810483ab00140ea48c5800a241245ec0051d99226e002889a9127001483b45bb800a16ea447c005112518b6002862c90ab00144654827800a29ea2f5c0050bd51f1e0028a0e8e630014398400f800a003a261c0050985059e00281668a4f00142934525800a1492050c0050141135e00284d688db00142364161800a0582085c0050215080e002820280c700140314139800a04e208dc00502351f0e0028a868f1f00140dc8bd7037e003a0d0cd0903411cb602e802a8e0b00148e084d68cd7001436b826882b305640304603841223ca2cfc0050426223a229c30114e10e8e59f870480070c242c086cd0bb20ce43e187c50f2a1e0c13080031e3d01860308d4907523542030c66b184e092c0028d2d06be102c6ab8d1f0746352c030859f0c06355434f8c9f22960f9c1fa83eb04da354c6a68d3514721df43918ad909ca0e142298d4e874719ac1d18c268c07180c335c66b1a3d1bd682480e88cd719ac6aa840b1aae45046a88b49073e352a335c3b11aa1180e12a8c2682ef020c0bb458d9d2a3ac434f8dba89ef2c546d7448b9f2a09f21acc0990bae429211dc361012e1bd20f6c0990e5105a62c68918819b160436a404d91924442002c66b0009004e3e391ed1219003620780cc800b0034128804d0026001423b8a06809b0034157823a801b122c026823504ae0ecc00641158af24262009c23b091601340098169142e07b453f8a5714160abc52d4013800a122c301823b022a01d41ac804d00b600ec1af821f04d609e427b8aed15860fe44138097176a00ac3b287d7002604441578a8489ef02d434f914b055e0d241a58bff16822bbc218c5371f79045605a804d00b600ec1af8aeb0862038c13582791ef62cbc5a28c030efa1e143c080970f2a4a8c3a588390182045427b4431816a09ac13c8b2f168a2c4211dc40b04750d6624584308477122c002804d06b205a411d8a17008e07b453f8a57150209f42cc864304b20db48b34359800a0d6405a8be9167e1cb43c78005016a1cb4020914b15ae286c565478fa2962bb227bc3f91eee2ebc88a878f22de13dc38788bf21ae3e5a41dc3b1170d203e1aa866110a900f61f9803c8c0f12e407c45ef8aee18c4342883b0c0d00f62eb80991efe41f401e4013816e01dc009456f8ade33922f0c42d088a42ca2b7c6c91a25130623a894288331b242be85d922de20dc1eec7950f52190c20c40f386c203ca0efc1df102e1da484743cd83063f321c0c62105110bde17b8a3486cb0d2c13e41cd86021a5a077c39b07523bb2066cf1b0fb2005c00c85ee80630d941f583f3006233dc04fc3a91a2100c6018803307ba16041f3836507d615bc04f804f1ac63c7c3be87a90e46012463c801508de3b4476b8537089a0e7c2178ec100ba456c1c083831c0211ec2c88461048e391c15d8fb280630d941f5809f0ade0f741f385e11ac6203c2eb8ed70a6e00c428884ad21fe1df47ab844d019a10bc04883cc80633b5c8028c7900863eec3be8723039a017c0e181bd0a6e0014061844d073e10bc760805d22b60e041c18e0108f61644260846108da00c472382bb01de294a407c3b31dad17861b283eb013e15bc1f381c905e20724002812b106a3b5a04fc56f075201441ee83e7013e35f40e483ad07360bc46488eed025601740a890fa813f0f742b783a90b0208741b28363008643fc3be846f1e0e0eb47b3839b19223bb402e85e10e42027c1368e368bc33244776805d156a3a1c07780f11faa118c72c8b6b04da00a22b7c36507d60fbc76d83a91e1d0f761b283eb1b9a0ea46f4436587ba341c2fb83650bc10f761b28ec907ea3bfc1f383dd08ee35c21eec04f03921a940e4804f179620d477d436587523bea0a3c567028d0bee17d880e83ff0d940ff422f8b0208ba17ac2f507b90b7e2b782de90a31c6c428420f89d2083a45dc2e70401066e0cd8ce28a93136c2a4432380d2288a084c109064510761b1841c9137049453e44d5862613521cad1b90729224e8278adc8c5b102431646058afe18120a3c56f028d220e2c28ac6859f0ba416745239a2e148a16fc56305bd21f67ae915a90f7068c35c921290f332bc8a58cd290a31ab4907484d86020d2c298480f8ce21a52107c20f20a91f6e1aa870d0cc21baa371c5cd0dc51f1e103820911c51e267d482828ed7084482588128e7b26dc38789ba89cb214425c85671166118c5af810a845f0fcc04c9011045e175c1f987c709ca40ea37ac05d0fb6444235dd1a3160a110c37b92848d3b391c7e48d62898308d40268b0900d201b446542df8ce62a42127c7b5098107fe111915083f7403416f414982920b720f6c1ed03f605cc00641fb8cd609dc05a8169056507b613b805f049e013411a81fb03fe1bd40f6804f0d3a07242a280c3211a04847fc80308d3b013c34e86a595b6033234ec44b049f09dc05a866b0476093c0e480050dea161c023827b1e3e45345b3424f8cd6001405a823b009a09ec51c877d0e461a741f3844d085e456c12783eb07ea2f2421b8bb08d3b001405a914b047519ae1d4800c8ccf4524134462386960d2449f428f8d4a0a3c8504179804605e2308c5751fa505ee109812509520c140bd821300460d0c8668ff3018e04f21bfc37f1cbd)) (q (ReplayFast.packedGroup 6 0x1d9440f8bb50056081c07087cf1e7e1c8455c813702220614375431786c60c5a0dac70f0c0206d21cacae30729108637f867708850d6631080d30e724124143404982fa017c44f804911010c5e01a857506b108f63439176837b200c290414f8a3e1e8c143410783d207e479588c8810b07d4682893880c7127c34b400580c600141f386b51f890016031800518be0eb4210862e80c718fc0028c5f1f02018c042840b1d1102161b7800518be17dc1f583f5236a39f474280a7062e1622031c023000a317c1d6844d1ce2102c744863f236a0fac1fa80491cfa3a1421d80a70b12105c0de81c310aa021403187b50fbe053c083823c8c7f001462f83ad1f8918be73884711d09001631f87dd0c5e39c47448fc507ce0012317c62f07563a1a3eec27b0c7f102c3178e87075646d47e2462f96ae102c74487dd0c6218bc4bf839b1cf2260466c8daf006a165c02e83610aea08748a08f89253a1d7c3be80e101c61c8c888865f026a025425a85d50c7d26064bf839b1cf201741b0840b1d122d5c05a826d1b5e386c01c91411f121d7c2ec877d041a1c8c4af8ac92222035409a857e92ff102c4bf8e888fbb102c74487dd12ff39c47e283e7236a00161f583f5000a39f23eec39b1cf21bec6d740059d0a001420b823c8d6b106c203841f0fb91ac646686b50d620a4208ec449023925ee20383b88bb7173c2ed41cf9f56085494d8fad039d01160238a0480870114021907292eb1c147ec4955817a430c3ba8189135125364b888e712de25cc4b2892512ba1c4c05e91da8d1b1a3438f49458a8204e24a1c6c7151124ce10f90a4926314a429a492f811e322a482c905134d249e8f989268b273c442be8592924f118415b4911910a4184371490987ce278a2d6c35506a626122a7c5ad0a9e102c6a345ad8b5a34f23f2c7e51591153e68e914b0a9e16b61d48d428a9f0f9c69e854f149e0fe41f58c9d000a34fa1ccc0410076011c60441fb9ed20e642d681fa920b414448a48bd826a462a0a4c2410291219e57b897090770f5c2fa482b8f8e2322414c40b04f920960e488bd2396100a407c4771a4d1fa63f48da680db00e4899406980d201b20fbc04f020207dc91247eb982e320c61f8c93045e323a3e8c2170fa11f9e6b08d6507f632822a1c54304311f766d78e851d1233641178e7c8b3f167c90647db9e7217223c3c0d30ed500b601687da8eef00b44074095805a02523bac02d2121135601684d48ee700b47c54733805a4212375c02d214d0de601683788d7f00b47ad459b805a24c22c1c02d220915fe01690868adb00b44144521805a1dca28fc02d0eed079601681e48a3b00b4399451b805a1dd227fc02d0dd5135e0168866896b00b44154481805a2092234c2291d250f7e7558a4d08e235ea1e3c40d00090f16211847c876b120409c4387951a0e7c7b14317889213fc1ef411d8d7e14f409c402d8ada00b4205811d062e0ed45318b9b171a11d42348b8715322e0456783870efa3eea1c3c7231eae0e1c5bd83ef07890e1e0819039073e07dc5ba838715f90ed618b811d081611c45f58c0115ce3eec3be8723096a0e7c5d94317920a04742388beb076628da08ec317170e0c5c1da811d08fa2a6456790ff0efa3d5c2378b81000a2dec3f3826d16390c5e08e83b5062e0f1c23ec04f039220d450643c7862e04741da83b3078e0e7c23e43c788d60f1c23b800515550f1e2c1840b08ee282455d8aa5096a0fac1e3447d88ee2a7a18bc11d076a102c5fc846b17aa00145e28ae107d6452a08ec3b5005a298c08e847714890476016840b1506292c2358a7314f214dc23e8a6f0bae0fac08e87eb1eae1e1c41b831688fb12e4867802d14be147428d84b90c0e298452189e514aa0ca452c84d7061214f44d543b5805a102c1f3842308122a0c5318a6f0bae04743f58f570f0e20dc23b8a45005a11ac5398a7914960c5e016840b15063dfc52f81cb08fa0c5c50143878a42147c1c3402d88160ed42bf8b9b17f20ec40168c048aff102c1d48bf8876b0ed42b6c39b07560ea41d68bad0ada2fc21dac59b1076166c1d083b1175a01042bf87cf0e46166c1da83b1096a28c22cdc59b17260104484857f17721f3c39184b514760ecc5f8459b8b360104484857f005a1f743e7459b8b36241650e83b3170d166e2cd9141159d166e3be8723157e2dd41cf8b868adb28c455f87e10f0e4504570402d921224142c1859b0816147c1d98911179e2ef451f802d08ee11c45b18abb18020abc08184b90a6e102422f88b30a1e1444241856c9223160c2cd804107f215fc3e78723157e2e8448884711765244628e851b097214dc20489de921324142c1859b073e102c290851d17d62fe45e284b908120fe421b89dc920b0104235840b17ca15fc3e78723120a2e9c1cf8bd4920b2afc25a8bdf076a28aa373c0410aff15fc88e44b58a42147c93a411d87d60f12045c6e7096902160458085023a2202036c06d0482041247fcda707f236d2477cc5b229630ca0bcc4a7024a023c0bc459f80460224041859e91d7382c03e48d9824a05e6947813f1f86084c1a48179039d1d463a887690365233e38790e08ef32b2402e877889cb160481b8f1e898313044a184691ae9001600284e4919700147da48c9800a2e0a049c005012520d60028834891b001424646d7800a) (ReplayFast.packedGroup 6 0x164c523815f18aa324c0018c4c82bf0b9c0af419185ce291c634815f82be064206fc0df0602121409283b1076611940e481c70956112c027826d0a82112402f88250752163c09082ab037202d408782e70186254450084cb00ae0b947678181084e057e37e8859041a0e8c0af8997026a266c09981b312b50e8e3b18f370cb20e8a172cae305c911962428125060212ac2a08449038e017c225882501be0ea40c083b30242142c15581c9037202d40618a0108ca015c13684e1084e3b3c0c8c2f30b5a1bf44ce89cf11fa270c4d48191041a03542bf40dfa26a037a242c499024206fc0dc81c700be393408d80cb009e1212290d17b089913ce60c8c77192d13be15382b6891b100c869448788360ee21f0c3b912f63d1c1f0445988da1c041234425842223ea1f2cd1707710f8e2c68ce487b32be400243a3a15a03a21b3c64301e50c9e1f2832682ef0bfc2cf414b82963f3a09fc13f02ed0d6e2bb835a81e7087c07941478ce6051a036c04700d9077e0fc81de85bf156c16f42a387e620f20eac02103a908961128486833b067422c42838346178a138c04f106907c6325848c83bf07a435941b58f423efa0d9c3c30e56210c05a8fa920a609f20d0c4eb205a077c29740ed8c02233a03dc0d300df15a42e485b5102a3ea45858256803718843a787571f52212c1c0823504ae16d431c40178096014c02787ad01da043c00d8017002a01ec43a801300de14ec903886720560bac48280d309ea03a40c4875080df01bc14e81a080df0b9c037824d2192005400d801710ea01ec076810f03660acc1a581b5002625341ec86590c4506d6009894d07b224f20d9ce4b06963c020d0c01905ce01bc12690c91faa005400d801710ea01ec0768053009e0a2c15681a105c607c40fc81b5136e01bc03d81b2836b102c029804f002e06d20d9c053009e005c0d9807f081606d613e8b3f23be418c1388849027214f484f41b380a6013c00b840b04fa096459f9063099e170c4d9893511e6267c4b2818b0d4e1e7a0d0c0130b6a1bbc37b8679054620a412c826f167e06cc4a681a123ee0d447aa41b3a3b206862e18f0080f70cf4037824d0b6a03b4027807b024e0b9c009813b240e219c43b82eb01a603a43a787571f52212c7df863504b21cd203dc06f049a03b4173801b002e005443a813b0a7501be03783e303420b9c076801b002e00545eb807b1cc601fc0d98f0080f7005400d801700de2f5c1f181a105ce014c03d807f0366145c2088e968367012c12b824300a6013c019801b002e1af4290907b1b8217442728c351a1a36da03dc0150036005c5eb83e305ce012c12b81a1048601ec28b91f9084a2cf203dc06f01da06841739197002a006c00b8bd7126a01ec1f1840b20f21cf44dc89b712ca26ec4d889b306ae1884431407b80de068407682e700a6043c00d8017002a049c4da8bd700f6398c8cb8511129612ac76a407b926a01fc1b3406f824e0f8c173804b04ae068412180ed00a6013c019801b00de47e4290858f0fc615c4315827d05ce47e47f6810f04fa427c0da88bb1092144458c8b731e3e1e143a1877d0e46099427384ef05ce47e411a82b305460b5c38581b311f601ec343805d00623bca0d9c2190746033c217825903660a0c3b5881312da1e243a742838d3e0fb47818ac91dc506d61cf835c8367086412c83a30f32033c22784790ff21ff43fd8fa90eb2206414188130a5a02f4495406f81da012c027805305ce095c11a81a107c61eb417388610026043c0378f5523ee4764389894d036a18844fc882f0c021e944d4893f0ede06240d941b589ea13cc49f406f8026043c4a6856b036a24fc472806f0c7d06d60da89db11fa02f44a0456b93b206d449d43e383420b9c0258257046a03b4087801b002e00541a5887517ae0cf41568f691e02004c4a683d9127e239449e893b01a61c345c243d9836a248c4ec89c911fa04d44aa41b5836a19644eb41b5836a430c47843679372400c4cf41a181da068400d8017002a21d45eb82eda40e219c29d88772056170451341a185ce012c12b8015046a03b4027801b002e068433388290662006c00b801510ea2f5c90388670a7621dc815862101a60a2427a8e670f49068612382ed067a0682176c71b0d5e0f620d0c5610aae185c13e825910ea2f5c90388670a7621dc0098fbf01a60bac37a40ed85ce012c00a82ed0b9e095c123866d034203b438e86928343005402582570d6a091a076c05300960b9c17685cf0b961bac00a8257048e16442b185610aae345c8e7867f009e006c00c80170c2e21d45eb854901da09ac3338705093e39741f181a1109222541b38935136a26dc06781a90ad6245c4c4859b10411c1633f8bfb1296127c72e40ed963219fc26e849f1faa03b42de8195105a37bc6f286c11b311bae00a804b04ae091c029804f0d6a1eb428c46b58cda2eaa176c5cf0ce20b9c17686928cef180438789f88c7f18044fc42ed80a6172c5a7871d0e320aec33f80330036005c00a839f17ae146426e82ed0f721e0c4188f1f1bda0d6c6eb462f89ea3ad22e5c2e703e516262e586968af31c744ca4521a3f238ea28fc58723d50b8637b82ad05c105ae3e4833882c7058c0b5811a840f0e645338c37006a32c2040c3b304a2020209bc70508c500ee02d803b0af20d7c10f809907da))) (q (q (ReplayFast.packedGroup 6 0x142c14741bd83720a3c0de89b3081621420dec935051e23cc4b280d3131206e40ee8315089206f218ac355122e14ec0998346851f06e428d8f0083bb19bc18a81b880ef00d403b8728837325944da81b9122e23cc45c88b5136e04be31080d306ae08448bf883b1f5e15a417e8815104201dc03c8fa91f7e20bc2ec8097025e257c0c283c0825f166c28e8ab9025e1e420c2c0d3030906e64db862111e6034c4da8211116a22e40a8917f10763ebc2b482fd102a15d47d487bb1f7e20bc2cc805b03b906160c48185037107762ec8097006a01f4392873b0e7e1e544118467051e1dea0dec2ff011e11345f389b103170bfc04784a7042e1e4c4d9845111e611244d780d502f224d40c58603037e405c4c4812d06aa06f40ee451b8cde0c56252871d0b9e1a4211cc55d22fe1ba430740d189e2408440b884f0ed220543dd88210e220d4c5e68ea3031208e443780b70c860c5428d80d10a390a2630c82888b3f005400f8021042e1e62068c0d10b3d21761a585318602102c298414f923e2474471890f110e222c48a871710b9022e045814e90bb1d5481142e9867a0ba22afc0c70f590c9e94683268723064c13e415f85e6057a1a7c3910abd0d36001897880470d3c0114271824a09c2012c02506991e1e0128f92841714ac3c341a1841606822f7c6c30bdd216e2058b78823b112c08e40cd98fa38146e880cd1dc52156092817c8fb7180448f46a786aa1a9a279c357058a0b1c27942fd8fb60bf241fcdcb1db645dc75f483d88c234923cbc543023505fe10b879702fd20ee46385c8906b2b4466c45cb9d0a1a1c787456590ba07842b245158432495c08d43758e0a36da064c37501910ba644285150ae10a4e85888190f621c541748133227e0a4c87b45ab8d0e153a28dc35701a6146a055c4b914862d842b3848315aa2ea405585bb0b5501b68a090670b95011628b8ad30a1d010e022806d00850f5e1eb844c9067452c6c9885e906311dc6c0419180623c4a011c02303210c6601183188bc7008c2f143f180460fc2085c02302151236011848c82bf008c0af439580460e52358c0230d61209e0118910904b008c500481f80462f5a371c0230dc5093e011824e901f008c43a448f8046123a384c0230e111ff60118b1a879f008c1e747f9804633523f1c02311891f7e0118b3881b7008c06d47dd8046226a1f4c02307d11f46011906e8e6f008c39b47cd80462b8a3e4c02317450a4601182908f6f008c5f047b580462dc23cfc02316051e660118a8e8f2f008c545478f804646aa34ac0230d291e2601188aa8ed7008c3f1476380461f7a09ec023027915c601185708ea320fc6b946298c5220ea39ac04f248d10fe376843e8e5f48144b747218096075213dc27b18ca0ea4634427b84f630d204cc0991422069c2eb87cf0fa63d5c41c83cb144a12b47eb427b98d209ec60780410e421a7c63647218e421bac0c98c59073e08f4633427b98d20ea463287010752319413d8c6d186a0f1463583f522951c861d88c688aab194c52144ef86be3e9c37342698aaa3d2a0c8c1910401009e1348027238613ba091c12305710c5e10f83168e332c047bf4705875236ea0e7c449039d1bd60018d9e8dd71bac74c86f50e0311dc03046f58dea102c38046f584f61c1437a84711d651c1638083c51d5d1c066748dbf1d6e1bac34f8e988deb3a64375c3a91d5d002e05e800a8c0b18142a688ae829f0d5c0a742c381a6135c3b987a7058620ba35ac5970b3237e2359ca3904560e9c01f8cf68d5f17fc806413189560012097c12f02621cba353c66109691a4e4198d688cf33ba42378d6c8cdb2f4c030463f9a8a31d2003cf45000d18d680d854e8c5f203c6e4462ba192118485b8fd48c4737bc65d83f91b9517162e286968c2f37bc65e83f71b9d1836018913a8bc705940b686d700d222da1cec39d01fb04ac8f980fd0955172e2ba8f190f9916ae3e391c287bb17641ee4325a0c604e2190c32506420aca2cfc09721362eba2c9d031216a40822c6cddf1bde0fcc65d4095812a212a2bfc8071f1115de23082b28ae704e422084cc8ad71b24686452f88962832296c8ff195d13ce0f287a5070113b630084ed0d8913861a4827c899700e442d842a8963187c258404380863482258c7130c71084e3db8b8b02060f7a09fc503096102762cc811481130494109813f1caa022404e4485815202c42214049824a084c7f9804888cb1a0c2ca90688607006c18144038aae112c812429782aa03aa07bc0f7052d0ed68f98b8a8747062435087728217046c085860c86372f6c1da42e589421182146cd791a4a487c6984203928e18bc5b740ed841202f407641e38206223a0dfcc8b1fba1f420dcc82f213a0a1a0cfc31b03c638fa0c8c1251fb505de1a481251ab607ac0bb415f867a0a647d191fb0292013c0cf828d1111037e43980f880bf1e5c27940038492030c0e3805f0f1e000c06580c301be071c0e481bf009e0aac0af83ad204a44d422e855b04da113402f812117ae036c0a5882709ba164a0afc0c301be071c02f81b9037e048410185aa8007000c06f825104a6030c0e3805f0f1e0ee2001c1c901be06fc2a286ed038e09b4865850b019609ec12882530dde43cc061805f034e013c05a810f08920e6c8d582ab05e62f5c81283e10806123402b85730322) (ReplayFast.packedGroup 6 0x3ae10483a2815f102c38d80eb01da045405782af0db21aac0c1850b2386141c1b5907a815f03b408a80eb09fa141c224816f116602bc0b140ed822a03ac29f850b01da014c22481d501d6141c08a80ed204a155c1d683ab04ae14dc29f841308b103b60bc834b081603b20bcc1830816045438d850b02f2470c209834b0ca21b620bcc40b022a03ac29b853f0a0e142c7b6801502f20616740808a8307102c1a0864882f3005c1a59246802b0054407411da2223e3470b40cd8af608ac3c287430dfa1d7c4758cc107e6033208ac50b01d6141c27e8115023a0d2c0c986490e361b6435486ab22060adc29f817904fa0bc4179852682f3009c92b8f2f05a6046a08ec2ff022b0d2c15c40ed81d615ac551811c816f188c1fd90ea80f332d44b18cfa80c301e44ed88fb13ae01844e980ed127a42ec40a8fa912e21884069828704b221ec4eb89710c4201e44ed88fb00c2274c076893d217620547d484f10436234446a8aff006a02dc40d88470e2e441c06982870bb206142fe838100b61eec4d38f5504b6160a076c9d700c203b40dc807913b6274c21285331036211c1e1897081db066403c89db11f6275c03089d30816140c274902110321fec076859307761324065844f085a0dbc23c810f116103b622289c080f301e428080eb8816497203cc06113a623ec4eb81b90f0e24f42e0897080c303ac4d389d711f6112c4dc8115127a03b44ed8061066209d2030c115127a112c4dc84f501d6269c4eb88fb01da276c27e818321fa1db479b807900c204647f5892080c30d2c0304079927a26e427a89db11f602f47f5892123863dac67382ad199e32ec845864300f207ba08ac8fb02f2248410689d70896142c4ed89b901d604544d3418393ae23ec22589b901d6269c0ed8189127a142c4ed811592e20f0c3958845016a213c5f6833109b103ae08a8d1b022a068c35c84fb099a0eec4ed80eb242504564eb811513b626e40d186b911f625c431080d321860f0c49e88431f520a1c12c83430659045635c871b09fa0d1436d40eb91f6275c12c89711f7e1e947d487f5108640c41e189c1088e022a05dc8770c42481c0698357022a02ec4c380eb0e9e1d5c7d4884b070218e424082c50d06264a075d207041a034c43b82e701d601d4205806f144e180c0d985f6822b083431080d306ae04544c981830d0618e44258757052e07920c1c20d096a1dcc3ab8296822b1884069835709e60b0a05dc8bb2056004c1a588770c42481c06983570306062448290ed04b23efc3d28fa90f461d5c42184ff01d218e42ca82eb017606a42328683022a0dd2016d02b002621dc310920701a60d5c49089131116221c3078661005a061c3998f370f4617e407480eb01760612307c8770c42481c1ab892112261984161460390ce481c1a5898710ee0d2481590c30bef112c29d45e99b9a16fe23b8d288b2f0eb41d982b52016198c08686530496165c8c8441786de14b43f483f5082e36c21ebc6a5024220921e8c3d107ad16ae2d58d7c8b7310b4424807f0b7d09a6134801c8b373d241194059870220bc02c40839d4622fc145920a802b005400f80830f31165e17990c881ab42ec40d88471e6e13c4387861f01aa415c55e8b651ec2436405d8610800f175c512800710bd15d66e78e4914523b4a2b5c4090872279427e844c8ad308742cb857522821bec8b0877c86f3034c10683788abb038c3de436b86d60a522a2c76b0bea15c228dc7db1245137e07a812a89a7175c2b5449b88e2325a249cb611fc619cc857445586ea1b246e7416782ce1e5a228d28b0a2d10d621485188793086439043c183961f1c0e2882a86fb39d46d98e8d0d3e33721bdc08510aa15220fdc4370eba0e1c1d0839f202629840fd4355876200121a3c1dd062b0ecc00241dd800a07741d48c5a851f0fcc2f441dd83ba102c63141dd83ba11c463041dd862a0a3c0ee431586de17dc60688ee83bb0dbc0ee854e851f0f1400241dd88ee316a0b7c16f011506ae1e48c7082df129c0b7418b91223b8a0b7c36b02de102c1ae83ab0736062c6418c1707e6324a0c5c19106d605440d58cfd0316344a0d5c19103563bbc3af8dea83570fcc770818b8ebe3342045c1b9089206e40f3850b126a06ac4d881dd1372062c09a828f100a211c3f98f37100220344db87130c061af445a88b911e626bc06a8f6120622bd486c84b101d201e41be85f70bae16e405a80b71a1a40ec7be8609069620dc4148de106ea11544b28259136606a40d8808a851f07744dc81ab1362062c0dc81e70cbe438c227828f252222f44d9428f830606ac4d8818b03ba26e4871844f136e04d40dc81e70a1624d4301865f11e622f44d984fd03462c344cf83bb08920d4c4d780d51ded062e48b81ab136206e40c581e79e0207760dc81bd894a173c0e641ab837a06e40d58413122d06ae0de81b9230a0dec22489af11e606ac3b387f115ea26da0d5c1dd03720a3c38d81bd230a12640d589350cf6134426f85451366079c356857283bb06ac49a8119037a467449a8603133e01fc80341ab837a05340dc81dd0e3a126c2498703242206aa0eec8f30372230c48b820d0a1626ec0d381bd057626e438689b7089246144d7837b01aa187c44b843500f21fdc3f887a70eb2210c07486390b6e25942698bd90f1a42f20dec1b9037a)) (q (ReplayFast.packedGroup 6 0x226444e89250666034427890bb121e205440b83050f761da4041407791ce25bc108895d0d4246a42749021102a202c03b830106921cbc0458a93046203f409084ed0b6a00940e6412188161b4424f86b10aee2d4207ec08b0a56102c8d4895d0a1e25ac3689299093e25a203bc0cb07ce13a481088150f76069c4ae86a1081646a444c889d069205dc270890f04b201dc18e828b118103762988970815b25c405688e7042202bc205896f121e0d2c1498201000a249408c81a10472153c05a85b524ba01bc41440ad92e222ec17388e70e2a25bc492890f10ce13ac08c86dd033e15944ae815501c20d4c43240a385fe46a44738211081625bc1a5925d05660ae409380a3000a0f140b883650bc61e2c11c40a385fe46a44b7834b0572102c92e80dd014605b40b283c50dae0d92051c52b0816037400f82ff0572047c09391a90dbe134415991031546239c46180a306ca02c41318267015a02a40b080a5201e3fd489687f90ac63f1c4838247088a095c4ac85b51579029617f840b05ea4104126858f0836214a051c52b014a031405380a321da241c23085212259037617f82b92352102c36f88c301fa0bfc15c811f07e2239c2e4881b108e102c8d486df0566203c55181270d2a04f406e8c8b0cb61a1c02b815106ca2d744428265024209346f486fd192104861f886e304ad037634388e72352230c8cf852b081605b41e283650962041406e909f12522284451816e81fb108c7b540fb87d2125205dc5851e3e1e0441c87850e961df43ca87512226445488c88570ab900b605d802c81f3203c0be406f8042470c1d9801904ae134407c8247239e199c2ab85af060e0c84159806f01f6053a07cc0190616470c136826f232e1ff407c8b3f02461c7c07e80fb0a02245c00b8e8081fb08fc1c340fb82a20c2c1d9801904ae00848e1826d04de043c07d870b0a72086438f8501248e048c00b80fd232e2cfc0c240fd84ae08d4268826d04de054412386670ac20c1c2268209025a18b40c240fb81f2091c8e786670b5e076207cd1970cf6093a066c5e30565009629b80190766095c1e2882903760704398881f01521b5c0668263024a0804012924509561c7c0a685231fe903360dd81c10e62127c3ee804185ae0aca012c1c1078a20a40dd83b30032095c398881f0dae02a40588125040204a409084450a1e00942bb84ab0fba10fc5824025844a120c35d40198a6e0064094812106020aac0b98193078a12ac1d4858f008203ec0128505032609f407c81b9213e0e2406640fb8326143c16f81e704fa427c7a583890f12033606d844280830ea418081730956152400c812104920bcc0c983c509a2043c222850d0a061a3413e8259216604dc07d82670fc6033c0198041204620547d491a917b20a1c31089be8083247410d81a4806747f429489d280330c040b98193008202bc551801900a60e7200cc10f078a05cc02080af04920c04255819322062a5c0198445019a1404551802123860bcc2688613073e1c2c20e80fd003209f40f78a2302ce05a2066c50121660e42019c041015e092418081730956064c8818a9705560f1428882df006603341d4858e819b3fb41c84033821e13440b98041015e216c288808b05560c0425582df0dda09240c99103152e0bcc1e283b3033a25840198053030609641cf81ef16e6183427380cd04360afc13a4041a25210241d483b3078a064c0b98301049201041f382e7021e112c1608ce11b823d041518e908583144c3788173078a47d48fb82c123b101061f3923f0732452c225837109560e7c3e7804108f61c8c7c68c391bb236e42698dd0849f477c19240fb855611ec284840b0252069c1f383b31632081c2c7839f049e107404882cf01f603043a3874b0e461e1478f8dc31b9a444461b40fb840e332c6768cf11962304402e80fb0f950b3e205914b06e21d943e7804115d232ca163c24d09390b160e388730bc102666e5872d1bad01066c68d89195a1f5c3a6804101310b0e7508eb1045e33920f0cf131a223c3c77d857d1285063e48d891f077a246209ac135023205720c6c5370b4501de0f0818d031e0bf403b883a81a3062438784f101a10b0615782c0857f0abc02782bf05830c0414b8292857f0bcc094871705ce238c47291bd11d90a4e4b8890f05260bcc4ab4297832621c412d427585ce275c8d682f3123e26448de893a84b70b6c2e4421b93a6263c0dac54913a225b41df81b483df238c0d2c2e705e623b43b888f682d324740a78353123e2484489891b121a154c48c416785ce059c87b897d131e24e425d89ca82cf04b40998167034a263c263899111521d544ab406f82721c2c08091c3021e07bc26884ab073e0ec41d9851124ae48442228497025a2d7418382e9152e08d41048877240e289c0b4886701b201ba104c549029e43dc4e982cf131d053e2a4814e83df102c13e842308fa0ae20edc2af0b7d071e1d4842c835302cc407419986e60e520c3ccbd1a0244f48bb41838bea05e62c78570822f0abc2d441118006071c15940d181a2044480040d1a042205c3b4821101a2045c45f416f89d605e432d816e82f316dc30e863282df13ac32b86870d8a18cc30d8f7c81d71a840c4835301d60b1c16081e5237d03ae350835309ae03ac3e082bf1d45058e6f58115a2963b62076c3b30d2d) (ReplayFast.packedGroup 6 0x4841508b43065a43b437b85131f8e084a090c40b030200040408c8b02da367c677890712961b7c096812082db054404080c501f2015c37e823682d3102c09b813302ba05940b080010102322c126810104fa05a415090950dc505a60408a670816060411687850e86322c0a880011fea44b45ae8b3f0ac6156c3268fc7003e1f441ae85b90a22452c22285a5046e2c4c36a8df882c304dc000873502c1059e0409207144e21dc069871706050586205815d026e04cc000827d02c20a8413286e282cb0b1c0aec08104ae04cc68b83b9081604cc0408137169e00040ae826d078a1cd40a8816d02ca1efc050880f00ae1bf4213415d8102095c09b800104fa057409385e282bb04cc000827d021204dc04082570b1e05740b082e9064215040fe41618202470c5ae415d8266000413e8109026e020412b8d1702ba018c10c846d00d2158c2c88ff50642098c0fe822902c201bc36f871e82c3004c298816107ce080c00b851919b639ca0b0c5310cfe0204533914b20d23b7c2cd86c9101227520aec08104ae00040ae914b07ce058413881f682c30f9c000808104fa2d6400b85e3244904ce099813700020a741d88861049a16d40b085db081602040df80af02823d5439a80af23b247dc031827d04b20d420b0c3b110c20934031840b02c22cc4551862b025a40620b0c3b1049a1cd42058181045a1e0441c886100c609f459f8141025a1af4551910305c607e416a83e7238641ec2e8860902c5050631590188267050409b8133010206fc12b82d905ae000414e81f710c2020412b840b0486163c13e83cf1fda17c42f681390a7a16e2099c14100c6102c042816102a2163c34b808104ae0b5c120824305760004430829d079e03e4133827d016a029c0b38133220615120b3cb4f045a1e0c3dc8a1f05de39847f441618432102c2c781410d2e020412b82d905ae090409b800110c20f3c0a78229009e09f459f91df0be216e409c871f02362d2c1dc411b8432046c28a84bd0a023d8c00b8130828304dc14e808104ae0b5c0008141094e0004430808104ae0b6439a91c3081620a483d91df0be225120aec6eb010209ec1bf929d1d1d050604082570482090c205858f0ae217440a0880f02da053e05086748283102c4308063028204b442e925d00de1cd44144141810209ec01c86eb08162d3c11687850faa1cd413e8b3f0b8637045da84e519c23a441518a9c826f000415c412d810204b2099c081001347647aa800923ed04b68ec91f700f647d2090c8dd1d2d000615682770001036e16c86948013034c074871300350006154840b000203941d8914b00160e7c00484770a9d002e23b8a64801302048a5804308ee11c427c846b047a359c5308d6a8003102c040804303023c7c3c2874301b605f4090923303e610ac03e80011bf6093400489210b56002c41a4009810205f491989170302010c78f87850e8601f4004877d1eae163c1dc82570b620f7c8058409242246bc25685d107963b1206dc3b10102010c0968137073e04cc24c80da8267020402181811e3e1e143a1844d026610bc73589631ce904de0408043025a060478f877f0e4e1e143a1877d0e460e7c22581330a9e39dc6698e6b149e39d423782a30afd04ce0408043026604dc6b1823d1ab104de3d786651d823b0c23a810d0ca61a1c41f869b05463ae2099cca10f5e33b2096c08103ba31e411e839f18dd04ae07f8ca08243020431f40ff88ea33d205dc0810086328405d8d3681fb020459b8c2881cb297434f8a32810f32846b292ab1a6d020604783ad01fa021c072804b07ae020422480fd0766102c072804b011603fc48484e081ff04ac8f991c303aa03fc29f845681030eb4205824b04a203f4072804b00ea0ecc043834707ae0204045812106921e7c270826906b9048626f82ec81fb112c1f3914b010e0ecc07283ad01fa069c40f80cb0122131467940fd888a0f24072c2510b2d037676b8d411bf9036e15a84610d6d00b643b8987120a1c3c350802c81ab488c38e85790a4d03463e68694815b189447c40a38ede07940a988be811309647df80628107121c2264077888a3cea031c063015e46a40de806392da018c04191a880c721744b68063067a01da031c063016a25b406886bd00ee467c388840b11ce08441808089032e05ec065833f212a1374487872f01160a441078141102e206c1dd87ef1e6e10141b7858f0ae2028c03a826d04ae066c12288248147039422680cf10d60e2c221408992da034403188e7016a1c444928089015a243a044c0d112da249485d88191006467c03186bd00ee09b4229895710f60ca44b58acd01a9018e4b680d100c61af403b8453233d018e4b680d10d7a01dc4b680d1233e0c0404484db0146043c48789570266173c10788190ec2200c3d8815d00ea095c11a8d1701b64a3414582d100c619a44b440db860225ac11f88d712d2127c94a40a381a2028c8cf40d591ae25a2044c96d01a2467c33f86bd08160544182807711ce25bc0448211124a09f413180d512ce0ae48cf89250d7a01dc093811f07e2036c06e84a302da20ac4b481a31a1625aa06ec305191616242e282e881a325b40418972815b13ac08c856481470c0415c408388160d2c42680dd014602b203bc9732352257403b808311d2229445386251259020e0fa895d11ce)))) (q (q (q (ReplayFast.packedGroup 6 0x8640078083090a16cc21780a708c23aa41bb878e801f0424007804508c23ccc1c783771d5101162888907014a2cfa008c01f04920c04179800107561614116877d0e4602241c88109012602841558081002207ac6ad8ad3073611342178045014f1a4c3448026808b118400684211ee5009e8ad838300ba311a008c01f05e602241c8810905560284022824905fe064c00080930a320e6c224853d0022224c013912d08c20c1c23d80010756161411687830f8a1df439180810d12029c0458191032a196419b40a784f61bac8888e9c804f21b426785f1004d0296150886d0c160e341c5826906ee3fb2050c01f05e602241c880930212000415580a10982484482f91308143106c000406981a6035c05f4057a336232a00fc40b0126001400083ab0102095c031808901aa024c15c81010142007c02b8951028a01a405780a50e122f9c78e80c508a23f9a052c0af10ee481c009844b130e06cc29d40698756020412b8951028a09b405a805300c6059c6458b2d24260dcc37c885280af000404480d501260ae4050801f00a60eac040825700c609f418f82630452091403482e9040a015c22e88c3130e21dc90381b306e614ea02bc08100ae167c1d5808104ae345c2c2822d0efa1c8c10c81510dfa0dcc226842f1922204463f401f8756020412b8ff50ac6159c2ad8247003e2cb483d40a180020eac044809305720404029808104ae0a6412082d905ae11a405081bf0e9202040df827d0dae085409140a180a60eac0408257048211a415d8585045a1e0c3dc8063014a254405080c5014e08640a882ef143e04b48818852814b014c1d5808104ae0904234827d167e02a413386d7079e029422e85bb06e60eac04087eb089a0e6c5bf842f091a07844b1834f1dd5029602983ab0102095c120846904fa099c59f82bb0b0a08b43c187b900c608640a882ef143e04b488180a50dbd035600083ab01261a5a044c27900020eac1548081055a0cf41a5834900c6024c34b817d000a00b413b80930112000403180d5055a112c22484c100020eac154869706920204156817d0696022c12b8585045a1df47ab82350a2e018425685ab07b220d4147851b20e2046449b40898002022406acb7f08c1022600083ab05520d2c04082570486090415683490112130202cc62100b1024e1d480008113020428c851301920dcc20787de803b37f43728ed6802b358c6978ab91851000600a82ab0326000404082f304a6163c00e855f0112402c5cc81af04be3aa4799839724d1022600a8081003a157c0c982ab0086094c115877d1e7e1e5417982490302018c1ab8001051602243368c2b1a620a346bc8aa71572132c59387130cc2188489f83790f661ec43d1856d1f7e0c3c2ef809b04c102263df865308c2077c23f826d1e6607ac039401d802a064c04082ab0086094c115877d1e7e0bcc124818100020a2c00e8f591bf618fc0d78aa7243e2ae42658b27227e4864044401d802a0aac00e86b70932118200ec01505fe004c0c980810556010c129822b0efa3cfc17982490302018c000828b003a09b43df8093168630ac69886e1051a35e455c84cb164e144c1e68378812700540c980810556010c11587830f8a1df479f818100c60d5c000828b0cda30ac698828d1af22a9c55c84cb164e46b43108661059a0efc8fa87a10ada1af47a88fbe803b005417f819301020aac021825304561df4391858f05e609241808063000201541c88259021212ac23d801d053e0ba41318591152e0e3c1c9888d2206427c02b914b070a3b0c74786d30d92270a00ec001002a0e4412c825305e6092417f82ab032644b4040804304561df479f818100c630ac698828d1af22c9c5538ab90996096c0da4015802a04dc000801d01aa04c400a8137003a0354083816102ba085409481250202069c0008bed2422024c0908ff5028e20a4205844b012202c41ae853b098a21e2090c015042a0004414819704c608a400787368127171c2e68829012604820b0c215020216242e2832f115a1c740dd82e90a4d05760408174820f035400e8015026e00040838131839209b420a4107826e007406a810708160054092810100c6000413e81f30262171c2e681211d52099c1d0848e826302040988141a40e289c03d8876820f005409282010002020412b869703ee058206ac29d000204dc430801d002a102c06a824d0c56041c0e48b8a820f060413e8b3f02820d7437181630ba21c6206ac129000202040ae8256803b04dc00e801501aa0b1c00a8125040204a4000808104ae00940fb81071e46058410a810510510586080840b0e3e163c13e810902c20c840fe82e882c30cac29340d5858e058200ec5cf002a04dc0b28129024a0404000808104ae0094466922303ee3c8c00e90c501a90076000840b0b1e09f400e801f048a048200ec10908160074216889482cb04a414e82fb0ce2030c0b0824d0d160a4417b85eb04ce1f220b0c1290002020412b840b02bb163c099c2d905ae1a541e780c30ce9048608482e916b900560b2815d026e04cc000808102c2322c09080af042e2f9c2cf801508c205a406280a70b8e17343e88517171505a610b8015024e05a4131882682d302bc3288ff50ac6156c41482a50816112c3e885170b71048609b813302ca058400080811916018c0b4826d0f7e) (ReplayFast.packedGroup 6 0x13841b2833d00c616b4043827305fe092411987850faa1d2c3be800d06022ed429b803309a2004c3d48581000202946fa8cbf1be63f240348751145e446418983810f4a207405185351239029629b803300261ea479f85810002016c55c80a500d2029c0788fc9096e007c2188e20814f14dc000808b08120a8c72040a59996331c7e4828104fe1352043c2f3067a16b417f826b032613840098063049202040068043010e11dc00086990c8611d4052839f1d7d021e11987850faa1d2c3be87a900022ed407f84751c8a37fc7d980690b02000423a8e451c4a190c7e482cb05921d4488c82810bde0e8a00ac00d032600540728d5e802b0924040800d008608cc3be800104d600546148c21184a308c1af85991f1d00560c9800d0102010c11987850faa1e0441c80a706ca138418085370066138c17f819309c2004c031824904a60204006804304661e143ea874b0efa3cfc5da80bb1a5e00546508d37010e01a400f40a7810202e40538c2908e230ba05cc7e707ea329a053cbb5025634dc42b8d60813f00040408c5307ba312a049c429052a0ada044c3e70d490036006809f0002044417f8011883e2832006c0930756064c040800d04f6004464c8c1b013e022400c8c9081130204364806b0f061f1464a81b1067500460408193012600341d58001074e1e143c1874b0f8a004489e8c1d18ae027c04480191925022613d8c9703620cd43658c8706720c1c1848b3f189d00460408193001a0e9c3bf87270efa15ec12480010752004405380890cfa0e6c62285fb188e0d9c63f40a78102029c1fd8c8e814f020404584070fd500461d48081182e00361d58193002200341d48f12801b00e41d5801104561df40008581075202fc06a80a7006203bc2c5800d00ba216405c81ff1e0d03561d58d10817f0ea41d580111a22029c1fd8f0e814f0eac00880930dd600e4115878310820ea43c088390efa3cfc12482e71c22160401c8f7f0b361b242a685510ba6175485e865d0e261dda008c249032645043be87850efe1d0c3938011075202fc68980d51e7e15ec01c80011c26396c5fa8ab915ca35048ba839b0c8619843108685014e3bbc39985dd01e503560c9914101263ac43c187c51e2206c4365833a817f0ea400891410efe1c9c3c287430efa15ec01c80930492064c00080bf01aa162c1f9839b014d03562bd8001073633f45ee8ccd198617ec1b340bf817e0fec000858b0736190c0528eea814f1c8c8f291e7017207fc4038ee1001a3b92008c089002245043c2874b0072024c0c980010752344c7588f11158a0cd471c80a71df90046044809f021e024c1248193075202fc00891410f0220e43be8f3f0af600e4173800101aa383c72b8f7f0b361b24441805b1572174c2ea863110b20b2435386fd01c61a0206ad14100721e0c3e287850e96064c0d886cd01820ce481d8091060e174483d40118022022a05fd14119ca1e0441c877d0af600046878ccd0ade3d4c1ee8d031992029e2038f4a8143000415b409f80020adc049c27703260abc04983a9014e028404080a7013e0fec1f98c2d191e320c006846f1911029e0408c9281430ea404983ab010232441578081180e024c1d48249014211d40538643188e323c0458599081e0db464140a78002020462a40a1810230b204fc081182d024e1d58193055e0204603822b0efa1ea479f858506de02841d480931e260abc12482ff032600046bf8e131a26396c5fa805b15722b940788fc9059211d41358349096e38e400980a707f9024e1d480a107560abc0408c070456161412480010126027c077858b0efa384432180f30bb209ac71b4093875202841578081180e08ac3be87a91e7e09241b780570002162c32180a501260e6c703409387e60fec2cc826b07363bac7708e2d001a024a02bc2af00ae0204603824905fe190c6528fb31f9211d453a8cc305921664572826b06920db4664801307fe029e13f83130a3a1fb2052c3610ad102861d581930752028478980a10752064c1578081180e08ac3c2874b0efa1ea479f858504920bfc0408c07000235fc7098d131cb6016c55c8ae501e23f2425b806908ea3bf41358f11081e0d241a58e3900261cf400f40a181420ea41d582af014a11d40448f0e814b0eac6be40a181160abc0408c0701420ea4053847501e2190c12480a50836383c18b84071df1029e15782490116190c6998599080e0db46b740a5994a11d40448d0e81430ea415780011a7611d472b80898836022a02bc00119990116009801f85021352008cead080e0b0a007c857045e38c2000c0890002007c0c982ab04920bcc007826d07521efc00884c10386000406587ff0ab615643df83a907561614116877d0e461e54040804507361a2405286930142009c7e0842f060e015c15340a589163e7c21d88ca814335bc2378ef48023003c1368089003e0bcc3df80010752064c2c2822d0efa1e5415581450142448c94f82f10ab60244153830700210286007841f0001024e3608ee480230044022ce3308de34e2008c77b1f823bf2007c01f05e60bfc18082ab032602241c8810901260284007925d16561304086921120be133430584390876112410c871f03e2130a007c0a10126007c17980890722064c00083ab0b0a08b43be872305fe09241558081002202bc22e8aa32206)) (q (ReplayFast.packedGroup 6 0x2b2475f402f801e00e4119877f0e4e1e143ea800b073e016401783f520e201ac01884310b4501ae03c8b49086233fa02cccd319ee0d6c676405780c6003c01c82330efe1c9c3c088390efa1c8c00583e72296011c11a824d00ae0e7c225806b00b210241518e6d06b63ae2035c01d1c4d016621683bb20e20f9c02c8ac91ae6387a02cc42d162e0eec838896280af09348a5803904661dfc393800b10f233dc1ad839f19d9011e005849c803f388c2ec8dfd0c8603cc1d08ebc803b00e411987850e9601a41ab878110721df479f87950b02445488c8f770ea2444c35081890c423d0c38780e310861afc7d487bb070243bc26a859d2179003e00e83a90016000415983ab00c600e4119878110720d241a5827704d63444007808b01de011c02e9237017a24ea007c3ab00161a5c04080630b020f9c20d84070896007c1bd8621001e172c5db89d2808b0624051401d8752002c00082b3001602041d582570736018c11a803904661dfc3938349069609dc135801d0116011c2a38835008a0fcc28c90710892240c05e8948808f0eac00586970102095c11a860113b620d402283f30a3241c422489c2808b20d41fd85ca803b0eac01c82330efe1c9c3c088390b020f9c20d8407088a00747bb8f8517ba1b1c717401d80161a5c0408257046a00e411987850e8601643d287f5003a45dc47d8af513810076005803904661e0441c87850e9620d42e58069045e007481e8962803f3ddc7bc8e30803b08bc42b8e2a802b161c01c88070a3d003600580010569002e0408193002a0074005800d055e007c649801984a6006200fc0810935003600580150102064c61884770039002e00f8015001a064c0058045055e3c24081834d07ce064c1ae87070c0e0e42022c193002a0034519800b803e0f9c17f8001001601140888a0c808b003400f800b04a60abc00c81930492168c42483bb003a28e43bf87270f0a1d0c3be8723008e161c00a819308e211ac70a8045100e2c9a022c39f1de1002e1248253003e0f9c00e8a390efa1c8c00a800d05fe0c040c98001056e09dc00584711062071429b839f0956113423d843b023a149433c401fa29600760c9800d0102005463d803900023924129824916323b7c7018f1f0efa1dfc3ca87231e7e1ea43938ab915ca0b2c164801d003e02d413b826d1d3638a48b1828104fe10043f687f108663b64564839f1d85007e76f8b19010231ec01c8b970002392467c8aa71a822c9c31087130c6e038c07087331096191c07b81e4803b064c0068081002a31ec12980391632000472482ff003a09dc1368dc11c520c242ba80a1009e04448f9401d83260034040801518f6094c01c8b191e3e1e0c3e287850e9633e400e82af1b820e4476c80191dba06c419a86cb1d961d6c19c401d801a064c040801518f6094c01c8b191e3e0924701805b19f21df40008e491aca03c425b8ecb1c92359407882b704d611d47148edd2546102445c401580ae007c00a82af0102007413d806b0efa09b402283e707d61bd404f405784a6007c00e8015055e00340c98081008a017c1fc8019182d011600f924900d5007e00a82af0102007413d806b0efa00340008c5107ba31241368015055e020400e800d0326094c00f805f003231d200fc081001a007400a82af04f601ac3c088391efe175c638808b0812007a00ec01505fe000400e804f02220224022401d84a6092400e803904661df400a82af001a064c02283f900ae00643d58ce507f20f9c000835d199a181c1ee8cc880af0fd41fc835f00721604000821d0b46333c66285990c8645845534045803a00e49248232803b094c01c801505fe000400e8111008a0f9c5064045802a00040889039008a013c00682ff076a108c14a4045802a0004088804f055e003417f8193078a47cc1368f4f09ca1b1c31d8a9c803b015c0c9800d003a01140008699007208cc3be8015055e0f8c1ee835d1e96388a02bc193001a01140008699002a0abc01c82330efa160410e80190b463c8436f86c90c8601b444185fb0b6e236c41140458116007600e8409002a0abc00c83e7001a00e411987811072064c1f18f7f0bae3b1200ec015055e003401c82330f0220e40c9801d003f00340c9842d002a0abc1f380011efe1744222832720f602c41c8401d885a0f9c0008a9d1ae601dc70e4015814209dc00082b7001a094c00a8f5904a6007423b8253003a0924040800d008608cc3be87a905fe0c040c980011c021a747238fb304d613841b2804500c6389c009818d04fe00cc00f404584a600340008e470492380467b82330f0a1d2c2c082ff032609ac27080631c4e004c03487510d86007a00ec00d0326358c27c914a802b0034040801d0c7e0074040800d05fe064c00a83e700be139c0e28537089a10ec2928c2a802b007400a82490102003402182330f0a1f542c0845b0102010c00080fd18a2310c321859901160db42048c70803b005412482530102003402182330f0a1f543a5877d0f523cfc17f8193010e011400a80870492094c040800d008608cc3bf87270efa1ea479f8581032600041ae80e501ba37f434c8057003a1a1455c86d5164e3f240ab80e1060e2cfc00f8e22808b00040408bb51bfa390c679801d157201a43218fc90bde09ac27080451c45021e00a8081001a010c179819304d6) (ReplayFast.packedGroup 6 0x401fc4771a4500ee0008c07186e36146908d9d1b8637346588d91043e03c411d40378002076a017c2ff001a00bc01b826d0a5e0bcc15b8001075214dc2a0844b08920bc4045889300523eb48354037805e003413e803705560ea401d4037805e003417f83a9006d00ee000853708963d2c835808a806f000402a8499124e3492017c00d075214dc0008277055e005405b80278896022a00ac001001f34ac23b8dce801b0944000800d055e36ec1558da11bd6003c1368003009e365c20c82ff0111003e0008deb1b761b246d08643044637a42d0827d0492362c2cc800f00ee3d2a007c00119a21a8c6ee400d801a0d2412482f300c6003c00a826d019600ec05a8001187e349c0a98157006e365c6c58de90b3237ac00e844d085e009c6ea839b005e022a013c0270ef21f843ba879b01360c343bd403b8002349c6f580cb069223640e78ddd01160fac1f78dc91bce024c3df846f1bc50056000806306ae09241738b2b002a362c6f48c3f1972106c2048dc90076377200ac0011bd62cac270808b19a202c42f98ba91f31003e000800d11b20924179800f0196245c1a481a71b1637a46f58c3f1b76349c91c805b006e01f47e887410c0241d2007c00111b2138412c800f123a301c47180631b1637a46f58c3f2472096c7e8400f8692356c0f58215020a0ada006c00d001e0054136801d07ce107c2068423008600046f58de71b9200c63668832802b0004007800d05fe0924603844b002a00746c58c3f1a4e32e410f805b035a044c317800107ce0e6c2038dd51bba0d840f6401580c6238c48e8297123d003e0068015001e000401891030c5e00e61788051028a214a018c001089a37ac045802f028a37741f784351bcd00be00082f9217d003e0008cb9001a0054414801d089a0924000842f1b1637a46f58d27001e16640d682f907362cfc6ea8307004e1f84364816a802b0034124801504da000461f800105e6362c6f48deb1a4e087c02d8599247200dc0008d271bd60adc31780011b2e17640a2929f1bba02441b18ba50f7e378a00ec0011b75005600088290892182c65c800f800237ac6dd8d2719a206b449a400d800209dc005862f04ee301c13582a904920e6c0008c3f000216846c58de91bd6349c6ea8da11b2e0d8432180f10bb2025c499400b99720006017801d010200341d58a67049a060478f877d1e7e00041d080148003002c000800d056a0acc1d5800f0102452c1f3805f09ce0ec40e581b70972145c0578510802b002c040800f03ba00046218c51057a31ba006c00b002a002c0408257001e000400680310d661df43c28f570faa1abc040842f086e139c5e38c7b03563042018c39b001b020401883b9010200c400680390016095c00082b300a60d241a5803f0a3214fc224805d03a900fe0058081001a00e4018869704ae1614116877d0f5200041598349067a0d2c0318053001e077401f805900ba022c016867d05760edc8f98057182901760df82170fb2155c22c40598002002c159834b0692080a01fc00b0102003c0ee8c19192a320401f823c80af0fec646403980620204007840708361faa018c039001a0ea40058081001e077400080170062017c27385370c8a2ccc21d83c10c2900e61f38031801602041d48a67001e07748a58c6f047a31e200fc12702fd003e007801d801600560008a14801f00541d0800e802b002c02b801500020acc007801f0102095c13b85b100e21c1c1ae81fb048d003e00e800f002a015c0058001000a3b641268e5b17ea3bbc0ad8e12803b00e400780150062015c58c8f1f1e261dfc393800b07b201748878eee802b0e7c1d8800d003e0f9c005808104ae0054027827112a21a9200ac03900ae2c6478f877f0e4e007c1f3800f001a005402e801d08d60164786860d0156168a02cc3f707ce0d6c235818b00b23bc200ec081003a346202ecedf06b63b0a00ac03900ae2c6478f877f0e4e1e143a1877d0e46002c00f800f06fa337c73b8e7b07da11ac00a405981563ba202bc39b001e002c1d583a907b200e4115877f0e4e16147898aa91ddd007e017801e808f091c06280d0805f002c00081d0803f00bc00f800f0229007e1cf802f001e00e40058001003e09340c08f1f0efa1e1479f87d5178e39dc7248ec3057a380a00fc00f0072002c10e8b191e3e452c3be87850efe39dc5cb8cf91d863b7c39187430e4e01747c4801f17b900c60058004805f018c000800b05660d2c19e834907520eac34b800f07b200e4040825704561e143a58235043a00bc034803113d6242c4d689f711c2254c225862513e500c6930879c805f003c689401f96262b248bb911101c6038423281550c3e025431b401d8536061a007c00b00020acc13b802f0662003c000808104d60074018869f0b16007c12683b9202616c42ff886906b9007e007803904661df42c0800b0102007c12b4031805e002c1a5833104d600740f9803904661dfc3938031049a20d468885470c02276a018c3e7005e0d24006800f0016020412b8cf306aa005c3d583a123e633040a88e3c803b018c007914b00620074045824d001e000404083b9088a1aba00ec00b0102095c71185b5003900c68a58cf2805f0d2c1a48331001e00e4119877d0e4609dc135806300ae011c11a824d011600bc34f83f307f641c41cf91290b46))) (q (q (ReplayFast.packedGroup 6 0x3a43a78fa90702247a008c001001a20a400d800304ae08d4031800700a2004401180cb12a2030c34782b111c6245c06d88770cee261a008c00d1052000c0038010803700040318007001a000c0ee8db31b6a00bc00d826d195e0ea46d3852d0dce0e7c3e78da901161c8c225804c803700046d981dd04ae20a405a83a91b4e40a41cf8da90062008c0658951007211342a48033085e1de4069820b01d2006c4e84031800220a41d48da7205236d46d282b9078a40e420b80311b6100e6000853708e5004600882b8800f00040018007001a12840148577075200e41e28ece8073049c1d98257019a20a2014c003001a0ae2003c0010006023c003825707ca06fc809892f00ce003402480f9005240e406285210aee33bc483894b20d63b52014c00d1052099c2c782f4800f000c033808f001a012401480390002095c38284f7083e001c94f8b092206473c8fd8f548073000c00084f70b42023c0a8839b1bd230fc65c8b231ba900be0018004805306fc2cf8028801b09ac13b800d0766000c18a802f0072012c12581cd00c6138419e834b09be00b201cc00d0006165a017c08f001b0d2c006803d093e1294254800304ae08d419e834904ee018c01f80210b4e1c2c1d4801786ae152400b84d10a32111401c80d916b6189c3d087a50ec240d448e89c51272268c4ea80450269005e0008ecf005e47cc00b8445085a179401c403f8006003401e849f0752000441e82b4807b003400181f2803300f422584450066006201ed129011600ae00080b70c2d006601c8b5b0c4e1e9481a803c801b0d24000800d0b42000c12b833d04ee09ac01582ad00320ea4000802100c6150c01f84ab1ed200b41238db51b1e32bc6d38d9b0b221764110864309dd00fe29b8449089600bc01dc01703a900e64de88f500f626fa017c0010a5a369c238902680330cf41d4858f0002129c38f81270942054415685a1073e00641f3844512ea00bc0a48319072a0f54407402f800200bc0318d951d9e088426884310a2610740308033010a0cc401c862100761a1c5db403b810a24e44d189d511ee263c06980ea8073274449d89d9015a2692017c00103ba36a43968da6805709dc19e800d0006095c11a82b5005e00ac25583a900aa163c01d803909660b6414e82d71676234c25582190e3e00cc0098063073e0e1c2a5810b07a21ed43db80cf099a04e426882890f4a2074811803d9e9a275201dc0010c6900e601680628057000c0068001056a1264230802a805f0ad4172800100570ea46924019800214641018ded1b621a1c015400d8692000400184f70b4209dc1358019055a003401782190042253c01c8f690966379c28c86cf081e014c0cc40398042095c68b82470772155c02987d9006f11140ea402f8002000c2d084f704ee09ac00c82ad001a095c8e1802100523da443f80530ec60b84225887f00a609dc1cd800123e600848e1844903aa0f8429f87f908221634045402984ae345c12384030771003612b8151024e047c014894f001a17fc2f385b100e202cc1cd8868801b0034015c001188232ec6f68b231bad00a6093825717ce007c43f840700b9006603380010d1e248200ac0011b91003e000862e801b121c28c4007883e00e2001c251000200341d48015005200341248015073e0c0400782ff00560bcc1d48b190006006429b82b700860a2c031802f016a294421786c9007600dc01e83eb000d00f60008537008602d4528842f007a00fc60f8c3b08de0f1c61e403f8002361c02f8056807b00046918dd108de0f1c6e94037800230dc6c28dc300b6017a017c5490079000e17f839f07520974364802f0006074c5c8807300020adc412810d1d9d00be000839f0752075c3d680b713ea0aac032881f042a09f45248063167e248c0e3841d13da27a448088df025d00ae000837508e236f400c8700802b0c041a4800f800200341d48015001e00a66e7800108ee34ac00c8058801f003c00a802f05fe000400683a90052006402791f31d9d00a6000800d073e0ea458c8249008600a401b924b00020adc14583a9016a004c6c3802b07ce1134217806300ae00fc02fc59910221de443e87e10e46034c3a2882d10262c4c2de84910ea500ae015905906e21f3c79f8057013a2ae457283bf01a61d4c409405780022f0201bc0010b7d00a600082b7051600341d48043073e2c64179801304920b9c61b8d851b86373435a84551b0e087c13680371b220f9c2ec82f1089a10bc113863d0c8200a42318dc6806f00041b0826d00c6364413f85d922de20dc3918f3f12be44441888ab8801f000401b8207002a00bc17f82f3001a003c00c80571b9e01662388dee80af000458c80b700b2017c034805708e232ea02bc3710fa6004c233805680d300042388dbc80bf000436f8cb106ea11546e581b1127d01660008dcd08e237b2007c001001a0e7c01b8015005e0bfc179800f002600f601d8001040e09f40318259007a016402bc06307f21b9c30287d70c4218c43a68069050e1e843d2881d0a6a274c48e83bf131d00f600082b7186e370c658837508aa34840d6846f007a371c885912d15920c1c32a403b800217a201bc3a90019005613b826b000200341cf824905fe00bc15482af07520054255847b007600dc926800100ae444439187cf0dce016623b8c9a80af) (ReplayFast.packedGroup 5 0x102c0144009800e12a40e640078816001c1d98008800f004400580c30036018c2058003000e0804006800900ea092c4bb80f50025002e205800d04fa004400d80630006001c10081a7001201d41d6824b00262c6409d80f5167e25dc019809100161d9400a401b8816000c18a801a8023102c00840018002026201dc001082d00e60008368806f000425f403580023b3a019c00116e500c60008da6805f00046d8402780023692011c0011b5900760008db4803300046d5401390ee481c4c38013016a032c073853b0eae212c1e14013a40e21dc414825900323efc2a4820d0f4a112c2248bed01161fd40c74011801202341258003000e004426f831500ea018c00980af04320bb42228720803321dc1ac92068023000400483ad04960ecc001800d0562004413686f31651004e0098877240e40ac4c3873921863cdc045881b089642ec513401180020ac41d683b310522c947db8b288013000c0068007003600440048257046a018c1d4839f003220a412c801d004a3cac0158023096609048c1881f04ce05e2011c5f702810076000802316d20ac45958537095615240a08aad070e3d7c09f831b16e626d430c893120660a1200cc9510571002600c800904da095c1d48543003a01bc92e802b16d2022c22282c5085a49140f1401d8892112c01d4019801209b412b83a900c6007411a8018803b09b402a82b104ae02bc2c781410956036c13388d2801320a40048001078a0ea42a1903920d6013c01b808a801320a412b83a900c60ac400480af0b1e0864255814111a60b5c355814f01b603241cf844d0c522ab2004c257046a018c05a8013003a057c004802f02b209ea00ec877240e40ac4c381412186009a008c0010036000c12b8007001a0044136801d00620ee41f290130b6200cc40f80a901622dcc04586cf085a05342dd403380021eb4011868f05622cac1d2813305b207ec38f855916e610f448b813f075d00c6000826d00460ae438281a704b2095c11a8063073600c41208b7f103e15dc04882630162099c0198de91bd630fc6ee8dd51bc632e466885d70fca00d4060842f0e8e020c7ab84af1bcd00ce10a80410cd500c643b9207130e3efc38787a513f2207430086cd204214ec2258a26803b0004001801104da095c003800d02460ee41f290130b620ae400e8031015e163c36e91f90ae22cfc1338b7300fe1b3c222842d0bfe1ff40a68323023500c6001825707ca003400084f710c23d52008c00304ae001c006882900220ee41f290130b6200c44a880c70186036c1584031800202d40018257046a018c017868f009e40e42c78047141900be00988e301a6)) (q (ReplayFast.packedGroup 4 0x1c001800100220eac00283b110c2002c1594005800e000c000801107560acc007800504da00241e286f300690026002826d000e000c00083ab00120aca002c0070006173c000800d08160eac002806310ee188490385cd0b8e0acc2da827d021232ac75480330fa214ec2f0844b09a22e7c5134011849a000a002c03120520012007c001000e0ae2006c0030b8e173412683b10002001c15980030756322c174800b9f6e00e2004c7bf00710016013801d05660ae436484710076217c01785d7003211ac2aa80228003000c1d880030756001c2e7800906920cf41a5800100c609341568005005a3da408b82dd0dde1bfc0f481f90f8600e2000c0030762002408f800702a20d2c1a4827704d6000c1d5840b0b9e3f7464585cd049a00e4005871f0002052c40781a9001a122422084c2801b050c07d83db092500060c08fd916c225d4327864b088a1464101802b006e15cc000400b824e047c5f39017003e2d8409e845f07a600ac0f3400980060eac1d8800e800f094c001c0070816000c076800b0816000c12b800d000e004424f84a50aee00244a8802504fa3c8c43583a9058a037c44a40098012102c001800d000e14c40318257046a002c008849f094a048c01085770e6a169c01a870b0a260a0c00b40118816000c34b80068017) (ReplayFast.packedGroup 0 0x412a80028003))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29403 : (runProg 6 (evenMask 217) (s29403,get4 s29403 0) p29403).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H3_R1_H2_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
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
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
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
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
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
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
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
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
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
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1457 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1466 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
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
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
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
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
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
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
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
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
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
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2522 := (m.upC 48 0 [56, 16] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [49, 50] (by decide))
  have Z2526 := (m.upC 48 1 [49, 52] (by decide))
  have Z2527 := (m.upC 48 1 [49, 56] (by decide))
  have Z2528 := (m.upC 48 1 [49, 32] (by decide))
  have Z2529 := (m.upC 48 1 [49, 16] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2532 := (m.upC 48 1 [50, 32] (by decide))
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
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2609 := (m.upC 50 0 [48, 58, 18] (by decide))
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
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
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
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2930 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2979 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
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
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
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
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3190 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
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
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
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
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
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
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3930 := (m.poolC true [31] [16, 32] 0 1 (by decide))
  have Z3931 := (m.poolC true [31] [16, 32] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4077 := (m.poolC true [11, 31] [16] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4179 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4187 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4325 := (m.poolC true [22, 31] [16] 0 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4337 := (m.poolC true [22, 38] [16] 0 0 (by decide))
  have Z4339 := (m.poolC true [22, 38] [32] 0 0 (by decide))
  have Z4357 := (m.poolC true [22, 55] [16] 0 0 (by decide))
  have Z4359 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4425 := (m.poolC true [26, 31] [16] 0 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4511 := (m.poolC true [28, 61] [32] 0 0 (by decide))
  have Z4517 := (m.poolC true [31, 37] [16] 0 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4545 := (m.poolC true [31, 59] [16] 0 0 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4617 := (m.poolC true [37, 61] [16] 0 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5887 := (m.poolC false [17] [30, 46] 1 0 (by decide))
  have Z5891 := (m.poolC false [18] [30, 46] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5935 := (m.poolC false [43] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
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
  have Z6010 := (m.poolC false [3, 43] [30] 1 0 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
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
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6069 := (m.poolC false [5, 36] [30] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6081 := (m.poolC false [5, 43] [30] 0 0 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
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
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6258 := (m.poolC false [18, 34] [30] 1 0 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6262 := (m.poolC false [18, 36] [30] 1 0 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6274 := (m.poolC false [18, 43] [30] 1 0 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6320 := (m.poolC false [20, 36] [46] 0 1 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6418 := (m.poolC false [24, 36] [30] 1 0 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6473 := (m.poolC false [27, 43] [30] 0 0 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [27, 45] [30] 1 0 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6487 := (m.poolC false [27, 53] [46] 0 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6498 := (m.poolC false [29, 34] [30] 1 0 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6510 := (m.poolC false [29, 40] [30] 1 0 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 43] [30] 1 0 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 45] [30] 1 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6561 := (m.poolC false [33, 53] [30] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 40] [30] 1 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 43] [30] 1 0 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 45] [30] 1 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6610 := (m.poolC false [36, 43] [30] 1 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6614 := (m.poolC false [36, 45] [30] 1 0 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6658 := (m.poolC false [40, 45] [30] 1 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6666 := (m.poolC false [40, 53] [30] 1 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [30] 1 0 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6678 := (m.poolC false [43, 51] [30] 1 0 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6681 := (m.poolC false [43, 53] [30] 0 0 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 53] [30] 1 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 24, 43] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 24, 45] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 40, 43] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [18, 33, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [18, 34, 45] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [18, 40, 43] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [18, 43, 45] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [18, 45, 53] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [20, 24, 43] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [20, 34, 45] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [20, 40, 43] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [24, 34, 43] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [24, 34, 45] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [24, 36, 43] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [24, 40, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [24, 43, 53] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 40, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 40, 45] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 40, 43] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [40, 43, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  intro h32 h42 h44 h58 h82 h84 h86 h88 h90 h100 h104 h106 h122
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := posOk (f:=f) (i:=58) ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mpr h58)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u20 := (R u84 Z970 84)
  have u22 := (R u86 Z1076 86)
  have u24 := (R u88 Z1182 88)
  have u87 := (R u88 (R u86 (R u84 Z1209 84) 86) 88)
  have u96 := (R u88 (R u86 (R u84 Z1219 84) 86) 88)
  have u72 := (R u88 (R u86 (R u84 Z1220 84) 86) 88)
  have u120 := (R u88 (R u86 (R u84 Z1221 84) 86) 88)
  have u26 := (R u90 Z1288 90)
  have u36 := (R u100 Z1818 100)
  have u40 := (R u104 Z2030 104)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s29403 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3718,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u79 Z755 79),Z5954,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R Z1947 u40 40),Z6695,(R Z1947 u40 40),(R Z1947 u40 40)⟩,⟨Z2767,Z7359,Z2767,Z2767⟩⟩,⟨⟨(R (R Z167 u20 20) u36 36),(R Z4030 u72 72),(R (R Z167 u20 20) u36 36),(R (R Z167 u20 20) u36 36)⟩,⟨Z1142,Z6094,Z1142,Z1142⟩,⟨Z2218,Z6852,Z2218,Z2218⟩,⟨(R u58 Z3073 58),Z7665,(R u58 Z3073 58),(R u58 Z3073 58)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4875 u72 72),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u90 (R u84 Z1435 84) 90),Z6258,(R u90 (R u84 Z1435 84) 90),(R u90 (R u84 Z1435 84) 90)⟩,⟨Z2382,Z7007,Z2382,Z2382⟩,⟨(R u127 Z3258 127),Z7813,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨Z617,(R Z5504 u87 87),Z617,Z617⟩,⟨(R Z1787 u36 36),Z6547,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u49 Z2548 49),Z7168,(R u49 Z2548 49),(R u49 Z2548 49)⟩,Z3491⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3764,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u49 (R u1 Z830 1) 49),Z5994,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u104 Z1964 104),Z6732,(R u104 Z1964 104),(R u104 Z1964 104)⟩,⟨(R u63 Z2815 63),Z7445,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u65 Z221 65),(R Z4337 u87 87),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u90 Z1268 90),Z6136,(R u90 Z1268 90),(R u90 Z1268 90)⟩,⟨(R u100 Z2277 100),Z6891,(R u100 Z2277 100),(R u100 Z2277 100)⟩,⟨(R u63 Z3128 63),(R Z7707 u44 44),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u90 Z491 90),(R (R Z5010 u32 32) u96 96),(R u90 Z491 90),(R u90 Z491 90)⟩,⟨Z1482,Z6314,Z1482,Z1482⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z7043 u82 82),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,Z3317⟩,⟨⟨(R u79 Z659 79),(R (R Z5655 u32 32) u96 96),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u104 (R u100 Z1850 100) 104),Z6571,(R u104 (R u100 Z1850 100) 104),(R u104 (R u100 Z1850 100) 104)⟩,⟨(R u113 Z2621 113),(R (R Z7222 u44 44) u82 82),(R u113 Z2621 113),(R u113 Z2621 113)⟩,Z3539⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3823,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u84 Z951 84),Z6024,(R u84 Z951 84),(R u84 Z951 84)⟩,⟨Z2015,(R Z6760 u82 82),Z2015,Z2015⟩,⟨(R u58 (R u49 Z2920 49) 58),Z7589,(R u58 (R u49 Z2920 49) 58),(R u58 (R u49 Z2920 49) 58)⟩⟩,⟨⟨(R Z272 u22 22),(R (R Z4530 u32 32) u96 96),(R Z272 u22 22),(R Z272 u22 22)⟩,⟨Z1345,(R Z6172 u82 82),Z1345,Z1345⟩,⟨Z2330,Z6923,Z2330,Z2330⟩,⟨Z3185,Z7738,Z3185,Z3185⟩⟩,⟨⟨(R u79 Z544 79),Z5160,(R u79 Z544 79),(R u79 Z544 79)⟩,⟨(R u90 Z1533 90),(R Z6430 u44 44),(R u90 Z1533 90),(R u90 Z1533 90)⟩,⟨(R u104 Z2497 104),Z7112,(R u104 Z2497 104),(R u104 Z2497 104)⟩,Z3355⟩,⟨⟨Z710,(R (R Z5730 u32 32) u96 96),Z710,Z710⟩,⟨Z1885,Z6608,Z1885,Z1885⟩,⟨(R (R Z2673 u20 20) u36 36),(R Z7246 u82 82),(R (R Z2673 u20 20) u36 36),(R (R Z2673 u20 20) u36 36)⟩,Z3596⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3879,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R Z1048 u22 22),Z6062,(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨(R Z2133 u106 106),Z6825,(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R u63 Z3025 63),Z7635,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨Z354,(R Z4723 u120 120),Z354,Z354⟩,⟨Z1390,(R (R Z6215 u44 44) u82 82),Z1390,Z1390⟩,⟨Z2356,Z6982,Z2356,Z2356⟩,⟨(R Z3229 u122 122),(R Z7771 u44 44),(R Z3229 u122 122),(R Z3229 u122 122)⟩⟩,⟨⟨Z593,(R Z5446 u87 87),Z593,Z593⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6486,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2530 113),Z7133,(R u113 Z2530 113),(R u113 Z2530 113)⟩,Z3434⟩,⟨⟨(R u15 Z732 15),(R Z5808 u120 120),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1920,Z6664,Z1920,Z1920⟩,⟨(R u49 Z2719 49),(R Z7270 u82 82),(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3651⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3724,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u15 Z760 15),Z5959,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u104 Z1952 104),(R Z6714 u82 82),(R u104 Z1952 104),(R u104 Z1952 104)⟩,⟨(R Z2778 u22 22),Z7366,(R Z2778 u22 22),(R Z2778 u22 22)⟩⟩,⟨⟨(R u84 Z181 84),(R (R Z4078 u32 32) u96 96),(R u84 Z181 84),(R u84 Z181 84)⟩,⟨(R Z1154 u24 24),Z6106,(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2229,(R Z6869 u44 44),Z2229,Z2229⟩,⟨(R Z3096 u44 44),(R Z7680 u44 44),(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨(R u65 Z449 65),(R Z4900 u72 72),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1452,Z6270,Z1452,Z1452⟩,⟨Z2389,Z7014,Z2389,Z2389⟩,⟨(R u127 Z3263 127),(R Z7835 u44 44),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u15 Z621 15),(R (R Z5599 u32 32) u96 96),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R u100 Z1796 100),(R Z6552 u44 44),(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨(R u113 Z2568 113),(R Z7180 u82 82),(R u113 Z2568 113),(R u113 Z2568 113)⟩,Z3498⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3773,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u113 (R u65 Z857 65) 113),Z6006,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1968,Z6738,Z1968,Z1968⟩,⟨(R u127 Z2846 127),Z7451,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u65 Z232 65),(R (R Z4425 u32 32) u96 96),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u90 Z1315 90),Z6146,(R u90 Z1315 90),(R u90 Z1315 90)⟩,⟨(R u100 Z2288 100),Z6898,(R u100 Z2288 100),(R u100 Z2288 100)⟩,⟨(R u127 Z3151 127),Z7719,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u90 Z502 90),(R Z5094 u87 87),(R u90 Z502 90),(R u90 Z502 90)⟩,⟨Z1495,Z6328,Z1495,Z1495⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z7050 u82 82),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,Z3321⟩,⟨⟨Z679,(R (R Z5662 u32 32) u96 96),Z679,Z679⟩,⟨(R u104 (R u100 Z1855 100) 104),Z6580,(R u104 (R u100 Z1855 100) 104),(R u104 (R u100 Z1855 100) 104)⟩,⟨(R u113 Z2632 113),(R Z7229 u82 82),(R u113 Z2632 113),(R u113 Z2632 113)⟩,Z3553⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3830,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u88 (R u84 Z1001 84) 88),(R Z6034 u82 82),(R u88 (R u84 Z1001 84) 88),(R u88 (R u84 Z1001 84) 88)⟩,⟨(R u104 (R u100 Z2061 100) 104),Z6783,(R u104 (R u100 Z2061 100) 104),(R u104 (R u100 Z2061 100) 104)⟩,⟨(R u49 Z2932 49),Z7595,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u86 Z292 86),(R (R Z4538 u32 32) u96 96),(R u86 Z292 86),(R u86 Z292 86)⟩,⟨Z1355,(R Z6186 u82 82),Z1355,Z1355⟩,⟨Z2343,(R Z6941 u44 44),Z2343,Z2343⟩,⟨(R u58 Z3195 58),Z7745,(R u58 Z3195 58),(R u58 Z3195 58)⟩⟩,⟨⟨(R u79 Z555 79),(R Z5169 u120 120),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u90 (R u86 Z1543 86) 90),Z6444,(R u90 (R u86 Z1543 86) 90),(R u90 (R u86 Z1543 86) 90)⟩,⟨(R u49 Z2510 49),Z7118,(R u49 Z2510 49),(R u49 Z2510 49)⟩,Z3375⟩,⟨⟨Z715,(R (R Z5742 u32 32) u96 96),Z715,Z715⟩,⟨Z1894,Z6614,Z1894,Z1894⟩,⟨(R u100 Z2687 100),(R (R Z7252 u44 44) u82 82),(R u100 Z2687 100),(R u100 Z2687 100)⟩,Z3604⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3883,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z1075 u87 87),Z6068,(R Z1075 u87 87),(R Z1075 u87 87)⟩,⟨(R u58 (R u42 Z2142 42) 58),(R Z6834 u44 44),(R u58 (R u42 Z2142 42) 58),(R u58 (R u42 Z2142 42) 58)⟩,⟨(R u63 Z3037 63),Z7641,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),(R (R (R Z4810 u72 72) u87 87) u120 120),(R (R Z377 u24 24) u40 40),(R (R Z377 u24 24) u40 40)⟩,⟨Z1404,(R Z6220 u82 82),Z1404,Z1404⟩,⟨(R u42 Z2360 42),Z6989,(R u42 Z2360 42),(R u42 Z2360 42)⟩,⟨(R u63 Z3241 63),Z7785,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨Z602,(R (R (R Z5458 u32 32) u87 87) u96 96),Z602,Z602⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6498,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2535 113),(R Z7140 u44 44),(R u113 Z2535 113),(R u113 Z2535 113)⟩,Z3452⟩,⟨⟨(R u79 Z743 79),Z5813,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1929,(R Z6674 u44 44),Z1929,Z1929⟩,⟨(R u113 Z2733 113),(R (R Z7284 u44 44) u82 82),(R u113 Z2733 113),(R u113 Z2733 113)⟩,Z3668⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3739,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u15 Z767 15),Z5966,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z1956,Z6721,Z1956,Z1956⟩,⟨(R u86 Z2797 86),(R Z7389 u44 44),(R u86 Z2797 86),(R u86 Z2797 86)⟩⟩,⟨⟨Z194,(R (R Z4148 u32 32) u96 96),Z194,Z194⟩,⟨(R Z1256 u26 26),Z6118,(R Z1256 u26 26),(R Z1256 u26 26)⟩,⟨Z2237,(R Z6875 u44 44),Z2237,Z2237⟩,⟨(R Z3118 u122 122),Z7689,(R Z3118 u122 122),(R Z3118 u122 122)⟩⟩,⟨⟨Z460,(R Z4964 u87 87),Z460,Z460⟩,⟨Z1457,Z6278,Z1457,Z1457⟩,⟨(R Z2396 u106 106),(R Z7028 u44 44),(R Z2396 u106 106),(R Z2396 u106 106)⟩,⟨(R u63 Z3267 63),(R Z7844 u44 44),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u15 Z634 15),(R (R (R Z5605 u32 32) u96 96) u120 120),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u100 Z1800 100),Z6558,(R u100 Z1800 100),(R u100 Z1800 100)⟩,⟨Z2594,(R Z7192 u82 82),Z2594,Z2594⟩,Z3505⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3797,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R (R Z888 u20 20) u26 26),(R Z6011 u44 44),(R (R Z888 u20 20) u26 26),(R (R Z888 u20 20) u26 26)⟩,⟨Z1990,Z6746,Z1990,Z1990⟩,⟨Z2870,Z7465,Z2870,Z2870⟩⟩,⟨⟨(R u65 Z239 65),(R (R Z4472 u32 32) u96 96),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u90 (R Z1335 u82 82) 90),(R Z6152 u44 44),(R u90 (R Z1335 u82 82) 90),(R u90 (R Z1335 u82 82) 90)⟩,⟨Z2303,(R Z6907 u82 82),Z2303,Z2303⟩,⟨(R u127 Z3162 127),(R Z7725 u44 44),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u15 Z517 15),(R Z5124 u120 120),(R u15 Z517 15),(R u15 Z517 15)⟩,⟨Z1500,Z6342,Z1500,Z1500⟩,⟨(R Z2477 u44 44),Z7062,(R Z2477 u44 44),(R Z2477 u44 44)⟩,Z3326⟩,⟨⟨Z691,(R (R Z5719 u32 32) u96 96),Z691,Z691⟩,⟨(R u104 (R u100 Z1861 100) 104),Z6586,(R u104 (R u100 Z1861 100) 104),(R u104 (R u100 Z1861 100) 104)⟩,⟨(R u113 Z2636 113),(R Z7234 u82 82),(R u113 Z2636 113),(R u113 Z2636 113)⟩,Z3575⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3849,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u88 (R u84 Z1013 84) 88),Z6040,(R u88 (R u84 Z1013 84) 88),(R u88 (R u84 Z1013 84) 88)⟩,⟨(R u42 Z2084 42),Z6808,(R u42 Z2084 42),(R u42 Z2084 42)⟩,⟨(R u113 Z2956 113),(R Z7607 u44 44),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u15 Z305 15),(R (R Z4545 u32 32) u96 96),(R u15 Z305 15),(R u15 Z305 15)⟩,⟨Z1367,(R Z6196 u82 82),Z1367,Z1367⟩,⟨Z2348,Z6971,Z2348,Z2348⟩,⟨Z3211,Z7756,Z3211,Z3211⟩⟩,⟨⟨Z565,Z5189,Z565,Z565⟩,⟨Z1553,Z6464,Z1553,Z1553⟩,⟨(R u49 Z2518 49),(R Z7123 u44 44),(R u49 Z2518 49),(R u49 Z2518 49)⟩,Z3393⟩,⟨⟨Z719,(R (R (R Z5747 u32 32) u96 96) u120 120),Z719,Z719⟩,⟨Z1905,Z6624,Z1905,Z1905⟩,⟨Z2700,(R Z7257 u82 82),Z2700,Z2700⟩,Z3633⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z3930 u32 32) u96 96),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u86 Z1110 86),Z6078,(R u86 Z1110 86),(R u86 Z1110 86)⟩,⟨(R u58 (R u42 Z2153 42) 58),Z6840,(R u58 (R u42 Z2153 42) 58),(R u58 (R u42 Z2153 42) 58)⟩,⟨(R u127 Z3051 127),(R Z7647 u44 44),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u1 Z414 1),(R (R (R Z4838 u32 32) u72 72) u96 96),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R (R (R Z1420 u20 20) u26 26) u32 32),Z6234,(R (R (R Z1420 u20 20) u26 26) u32 32),(R (R (R Z1420 u20 20) u26 26) u32 32)⟩,⟨Z2364,Z6995,Z2364,Z2364⟩,⟨(R u127 Z3250 127),Z7792,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨Z606,(R (R (R Z5462 u32 32) u87 87) u96 96),Z606,Z606⟩,⟨(R Z1735 u36 36),Z6527,(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R u113 Z2540 113),Z7149,(R u113 Z2540 113),(R u113 Z2540 113)⟩,Z3458⟩,⟨⟨(R u79 Z747 79),Z5865,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1933,(R Z6679 u44 44),Z1933,Z1933⟩,⟨(R u113 Z2744 113),(R Z7290 u82 82),(R u113 Z2744 113),(R u113 Z2744 113)⟩,Z3680⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3760,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R Z810 u72 72) u96 96),Z5982,(R (R Z810 u72 72) u96 96),(R (R Z810 u72 72) u96 96)⟩,⟨Z1960,Z6727,Z1960,Z1960⟩,⟨Z2806,(R Z7418 u44 44),Z2806,Z2806⟩⟩,⟨⟨(R u1 Z201 1),(R (R (R Z4325 u32 32) u87 87) u96 96),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u90 Z1262 90),Z6131,(R u90 Z1262 90),(R u90 Z1262 90)⟩,⟨(R u100 Z2273 100),Z6881,(R u100 Z2273 100),(R u100 Z2273 100)⟩,⟨Z3122,Z7694,Z3122,Z3122⟩⟩,⟨⟨(R u42 Z472 42),(R (R Z5004 u32 32) u96 96),(R u42 Z472 42),(R u42 Z472 42)⟩,⟨Z1470,Z6298,Z1470,Z1470⟩,⟨(R Z2400 u106 106),Z7034,(R Z2400 u106 106),(R Z2400 u106 106)⟩,(R u127 Z3291 127)⟩,⟨⟨(R u79 Z648 79),Z5623,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1817,Z6562,Z1817,Z1817⟩,⟨(R u49 Z2598 49),(R Z7198 u82 82),(R u49 Z2598 49),(R u49 Z2598 49)⟩,Z3524⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3813,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z935,Z6018,Z935,Z935⟩,⟨(R u104 Z2006 104),(R Z6755 u82 82),(R u104 Z2006 104),(R u104 Z2006 104)⟩,⟨(R (R Z2884 u24 24) u40 40),(R Z7481 u44 44),(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩⟩,⟨⟨Z251,(R (R Z4519 u32 32) u96 96),Z251,Z251⟩,⟨(R (R u90 (R Z1340 u82 82) 90) u122 122),Z6162,(R (R u90 (R Z1340 u82 82) 90) u122 122),(R (R u90 (R Z1340 u82 82) 90) u122 122)⟩,⟨Z2326,(R (R Z6912 u44 44) u82 82),Z2326,Z2326⟩,⟨(R u127 Z3166 127),Z7733,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u15 Z525 15),(R (R Z5144 u32 32) u96 96),(R u15 Z525 15),(R u15 Z525 15)⟩,⟨(R (R Z1525 u22 22) u26 26),Z6414,(R (R Z1525 u22 22) u26 26),(R (R Z1525 u22 22) u26 26)⟩,⟨Z2492,(R Z7077 u44 44),Z2492,Z2492⟩,Z3341⟩,⟨⟨Z702,(R (R Z5723 u32 32) u96 96),Z702,Z702⟩,⟨(R u100 Z1868 100),Z6591,(R u100 Z1868 100),(R u100 Z1868 100)⟩,⟨Z2658,(R Z7239 u82 82),Z2658,Z2658⟩,Z3585⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3866,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1023,Z6051,Z1023,Z1023⟩,⟨Z2122,Z6818,Z2122,Z2122⟩,⟨(R u58 (R u42 Z2977 42) 58),(R Z7624 u44 44),(R u58 (R u42 Z2977 42) 58),(R u58 (R u42 Z2977 42) 58)⟩⟩,⟨⟨(R u15 Z320 15),(R (R Z4550 u32 32) u96 96),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1382,(R Z6204 u82 82),Z1382,Z1382⟩,⟨Z2352,(R Z6977 u44 44),Z2352,Z2352⟩,⟨(R Z3225 u122 122),(R Z7761 u44 44),(R Z3225 u122 122),(R Z3225 u122 122)⟩⟩,⟨⟨Z579,(R Z5435 u87 87),Z579,Z579⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z6474 u44 44),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2526 113),Z7128,(R u113 Z2526 113),(R u113 Z2526 113)⟩,Z3399⟩,⟨⟨Z723,(R (R (R Z5751 u32 32) u96 96) u120 120),Z723,Z723⟩,⟨Z1912,Z6658,Z1912,Z1912⟩,⟨(R u49 Z2707 49),(R Z7263 u82 82),(R u49 Z2707 49),(R u49 Z2707 49)⟩,Z3642⟩⟩,⟨⟨⟨Z152,(R (R (R Z4006 u32 32) u72 72) u96 96),Z152,Z152⟩,⟨(R u88 (R u86 Z1117 86) 88),(R Z6083 u44 44),(R u88 (R u86 Z1117 86) 88),(R u88 (R u86 Z1117 86) 88)⟩,⟨(R (R u42 Z2158 42) u44 44),Z6845,(R (R u42 Z2158 42) u44 44),(R (R u42 Z2158 42) u44 44)⟩,⟨(R u127 Z3062 127),(R Z7655 u44 44),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u1 Z424 1),(R (R (R (R Z4856 u32 32) u72 72) u96 96) u120 120),(R u1 Z424 1),(R u1 Z424 1)⟩,⟨(R u84 Z1428 84),Z6250,(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨Z2368,Z6999,Z2368,Z2368⟩,⟨(R u127 Z3254 127),(R Z7808 u44 44),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z613,(R Z5482 u87 87),Z613,Z613⟩,⟨(R Z1763 u106 106),Z6538,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u49 Z2544 49),Z7160,(R u49 Z2544 49),(R u49 Z2544 49)⟩,Z3465⟩,⟨⟨(R u79 Z751 79),(R Z5887 u82 82),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1943,(R Z6683 u44 44),Z1943,Z1943⟩,⟨Z2755,Z7353,Z2755,Z2755⟩,Z3707⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3719,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u79 Z757 79),Z5955,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R Z1948 u40 40),Z6702,(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨(R Z2775 u22 22),Z7360,(R Z2775 u22 22),(R Z2775 u22 22)⟩⟩,⟨⟨(R u84 Z175 84),(R (R Z4038 u72 72) u120 120),(R u84 Z175 84),(R u84 Z175 84)⟩,⟨(R Z1150 u24 24),Z6095,(R Z1150 u24 24),(R Z1150 u24 24)⟩,⟨Z2219,(R Z6858 u44 44),Z2219,Z2219⟩,⟨Z3080,(R Z7673 u44 44),Z3080,Z3080⟩⟩,⟨⟨(R u65 Z441 65),(R (R Z4880 u72 72) u120 120),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u90 Z1436 90),Z6260,(R u90 Z1436 90),(R u90 Z1436 90)⟩,⟨Z2383,(R Z7011 u44 44),Z2383,Z2383⟩,⟨(R u127 Z3259 127),Z7815,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨Z618,(R (R Z5506 u87 87) u120 120),Z618,Z618⟩,⟨(R Z1788 u36 36),Z6548,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u58 (R u49 Z2549 49) 58),Z7170,(R u58 (R u49 Z2549 49) 58),(R u58 (R u49 Z2549 49) 58)⟩,Z3493⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3765,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u49 (R u1 Z831 1) 49),Z5996,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u104 Z1965 104),Z6733,(R u104 Z1965 104),(R u104 Z1965 104)⟩,⟨(R u63 Z2820 63),(R Z7448 u44 44),(R u63 Z2820 63),(R u63 Z2820 63)⟩⟩,⟨⟨(R u65 Z225 65),(R Z4339 u87 87),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u90 Z1271 90),Z6138,(R u90 Z1271 90),(R u90 Z1271 90)⟩,⟨Z2278,Z6893,Z2278,Z2278⟩,⟨(R u63 Z3136 63),Z7708,(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩,⟨⟨Z496,(R (R Z5011 u32 32) u96 96),Z496,Z496⟩,⟨Z1490,Z6316,Z1490,Z1490⟩,⟨(R u127 (R u79 Z2437 79) 127),(R Z7044 u82 82),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,Z3318⟩,⟨⟨(R u79 Z660 79),(R (R Z5659 u32 32) u96 96),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u104 (R u100 Z1851 100) 104),Z6572,(R u104 (R u100 Z1851 100) 104),(R u104 (R u100 Z1851 100) 104)⟩,⟨(R u113 Z2622 113),(R Z7223 u82 82),(R u113 Z2622 113),(R u113 Z2622 113)⟩,Z3540⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3826,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u84 Z952 84),Z6030,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z2029,Z6769,Z2029,Z2029⟩,⟨(R u58 (R u49 Z2921 49) 58),(R Z7592 u44 44),(R u58 (R u49 Z2921 49) 58),(R u58 (R u49 Z2921 49) 58)⟩⟩,⟨⟨(R u86 Z281 86),(R (R Z4532 u32 32) u96 96),(R u86 Z281 86),(R u86 Z281 86)⟩,⟨Z1349,(R Z6174 u82 82),Z1349,Z1349⟩,⟨Z2338,(R Z6927 u44 44),Z2338,Z2338⟩,⟨(R u58 Z3188 58),Z7739,(R u58 Z3188 58),(R u58 Z3188 58)⟩⟩,⟨⟨(R u79 Z545 79),Z5161,(R u79 Z545 79),(R u79 Z545 79)⟩,⟨(R u86 Z1534 86),Z6434,(R u86 Z1534 86),(R u86 Z1534 86)⟩,⟨(R u104 Z2498 104),(R Z7113 u44 44),(R u104 Z2498 104),(R u104 Z2498 104)⟩,Z3357⟩,⟨⟨Z712,(R (R Z5731 u32 32) u96 96),Z712,Z712⟩,⟨Z1886,(R Z6610 u44 44),Z1886,Z1886⟩,⟨(R u100 Z2681 100),(R Z7248 u82 82),(R u100 Z2681 100),(R u100 Z2681 100)⟩,Z3598⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3880,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u86 Z1057 86),Z6063,(R u86 Z1057 86),(R u86 Z1057 86)⟩,⟨(R Z2134 u106 106),Z6827,(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨(R u63 Z3030 63),Z7637,(R u63 Z3030 63),(R u63 Z3030 63)⟩⟩,⟨⟨Z364,(R (R (R Z4740 u32 32) u72 72) u96 96),Z364,Z364⟩,⟨Z1392,(R (R Z6216 u44 44) u82 82),Z1392,Z1392⟩,⟨Z2357,Z6984,Z2357,Z2357⟩,⟨(R u63 Z3234 63),Z7774,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨Z594,(R Z5453 u87 87),Z594,Z594⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6487,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2531 113),Z7134,(R u113 Z2531 113),(R u113 Z2531 113)⟩,Z3436⟩,⟨⟨(R u15 Z735 15),Z5810,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1922,Z6666,Z1922,Z1922⟩,⟨(R u113 Z2727 113),(R (R Z7278 u44 44) u82 82),(R u113 Z2727 113),(R u113 Z2727 113)⟩,Z3661⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3733,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u15 Z762 15),Z5960,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R u104 Z1953 104),Z6718,(R u104 Z1953 104),(R u104 Z1953 104)⟩,⟨(R Z2779 u22 22),Z7368,(R Z2779 u22 22),(R Z2779 u22 22)⟩⟩,⟨⟨(R u100 Z182 100),(R (R Z4079 u32 32) u96 96),(R u100 Z182 100),(R u100 Z182 100)⟩,⟨Z1235,Z6108,Z1235,Z1235⟩,⟨Z2230,Z6870,Z2230,Z2230⟩,⟨Z3114,Z7683,Z3114,Z3114⟩⟩,⟨⟨(R u65 Z450 65),(R (R Z4901 u72 72) u120 120),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1454,Z6272,Z1454,Z1454⟩,⟨Z2390,(R Z7022 u44 44),Z2390,Z2390⟩,⟨Z3264,Z7837,Z3264,Z3264⟩⟩,⟨⟨(R u15 Z622 15),(R (R Z5600 u32 32) u96 96),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R u100 Z1797 100),Z6554,(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨(R u113 Z2570 113),(R (R Z7183 u44 44) u82 82),(R u113 Z2570 113),(R u113 Z2570 113)⟩,Z3500⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3774,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R (R (R Z885 u20 20) u22 22) u26 26),Z6007,(R (R (R Z885 u20 20) u22 22) u26 26),(R (R (R Z885 u20 20) u22 22) u26 26)⟩,⟨Z1969,Z6742,Z1969,Z1969⟩,⟨(R u127 Z2849 127),Z7453,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u65 Z233 65),(R (R Z4426 u32 32) u96 96),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u90 Z1317 90),Z6147,(R u90 Z1317 90),(R u90 Z1317 90)⟩,⟨(R Z2291 u106 106),Z6899,(R Z2291 u106 106),(R Z2291 u106 106)⟩,⟨(R u127 Z3152 127),Z7720,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R Z507 u106 106),(R Z5098 u87 87),(R Z507 u106 106),(R Z507 u106 106)⟩,⟨Z1496,(R Z6330 u44 44),Z1496,Z1496⟩,⟨Z2454,(R Z7051 u82 82),Z2454,Z2454⟩,Z3323⟩,⟨⟨Z685,Z5698,Z685,Z685⟩,⟨(R u104 (R u100 Z1856 100) 104),(R Z6582 u44 44),(R u104 (R u100 Z1856 100) 104),(R u104 (R u100 Z1856 100) 104)⟩,⟨(R u113 Z2633 113),(R Z7230 u82 82),(R u113 Z2633 113),(R u113 Z2633 113)⟩,Z3557⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3831,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u88 (R u84 Z1002 84) 88),(R Z6035 u82 82),(R u88 (R u84 Z1002 84) 88),(R u88 (R u84 Z1002 84) 88)⟩,⟨(R u104 (R u100 Z2067 100) 104),Z6785,(R u104 (R u100 Z2067 100) 104),(R u104 (R u100 Z2067 100) 104)⟩,⟨(R u113 Z2952 113),Z7597,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u86 Z293 86),(R (R Z4540 u32 32) u96 96),(R u86 Z293 86),(R u86 Z293 86)⟩,⟨Z1356,(R Z6190 u82 82),Z1356,Z1356⟩,⟨Z2344,Z6961,Z2344,Z2344⟩,⟨(R u58 Z3196 58),Z7746,(R u58 Z3196 58),(R u58 Z3196 58)⟩⟩,⟨⟨(R u79 Z556 79),Z5183,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R u90 (R u86 Z1544 86) 90),Z6454,(R u90 (R u86 Z1544 86) 90),(R u90 (R u86 Z1544 86) 90)⟩,⟨(R u49 Z2511 49),Z7119,(R u49 Z2511 49),(R u49 Z2511 49)⟩,Z3378⟩,⟨⟨Z716,(R (R Z5743 u32 32) u96 96),Z716,Z716⟩,⟨Z1896,Z6618,Z1896,Z1896⟩,⟨(R u84 Z2688 84),(R Z7253 u82 82),(R u84 Z2688 84),(R u84 Z2688 84)⟩,Z3613⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3884,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u88 (R u86 Z1104 86) 88),Z6069,(R u88 (R u86 Z1104 86) 88),(R u88 (R u86 Z1104 86) 88)⟩,⟨(R u58 (R u42 Z2144 42) 58),Z6835,(R u58 (R u42 Z2144 42) 58),(R u58 (R u42 Z2144 42) 58)⟩,⟨(R u127 Z3045 127),Z7643,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),(R (R Z4811 u72 72) u87 87),(R (R Z378 u24 24) u40 40),(R (R Z378 u24 24) u40 40)⟩,⟨(R (R (R Z1415 u20 20) u26 26) u32 32),(R Z6222 u82 82),(R (R (R Z1415 u20 20) u26 26) u32 32),(R (R (R Z1415 u20 20) u26 26) u32 32)⟩,⟨(R u42 Z2361 42),Z6990,(R u42 Z2361 42),(R u42 Z2361 42)⟩,⟨(R u63 Z3247 63),(R Z7787 u44 44),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨Z603,(R (R (R Z5459 u32 32) u87 87) u96 96),Z603,Z603⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6504,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2536 113),Z7141,(R u113 Z2536 113),(R u113 Z2536 113)⟩,Z3454⟩,⟨⟨(R u79 Z744 79),(R Z5814 u120 120),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1930,(R Z6675 u44 44),Z1930,Z1930⟩,⟨(R u113 Z2738 113),(R (R Z7285 u44 44) u82 82),(R u113 Z2738 113),(R u113 Z2738 113)⟩,Z3670⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3756,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u79 Z785 79),Z5968,(R u79 Z785 79),(R u79 Z785 79)⟩,⟨Z1957,Z6723,Z1957,Z1957⟩,⟨(R u86 Z2798 86),(R Z7390 u44 44),(R u86 Z2798 86),(R u86 Z2798 86)⟩⟩,⟨⟨(R u1 Z195 1),Z4154,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R Z1257 u26 26),Z6120,(R Z1257 u26 26),(R Z1257 u26 26)⟩,⟨Z2238,(R Z6876 u44 44),Z2238,Z2238⟩,⟨(R Z3119 u122 122),Z7691,(R Z3119 u122 122),(R Z3119 u122 122)⟩⟩,⟨⟨(R u42 Z463 42),(R (R Z4980 u32 32) u96 96),(R u42 Z463 42),(R u42 Z463 42)⟩,⟨Z1464,Z6282,Z1464,Z1464⟩,⟨(R Z2397 u106 106),(R Z7029 u44 44),(R Z2397 u106 106),(R Z2397 u106 106)⟩,⟨(R u63 Z3269 63),(R Z7846 u44 44),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u79 Z645 79),(R (R Z5606 u32 32) u96 96),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1808,Z6559,Z1808,Z1808⟩,⟨(R u49 Z2595 49),(R Z7194 u82 82),(R u49 Z2595 49),(R u49 Z2595 49)⟩,Z3506⟩⟩,⟨⟨⟨Z35,Z3799,Z35,Z35⟩,⟨(R (R Z889 u22 22) u26 26),(R Z6012 u44 44),(R (R Z889 u22 22) u26 26),(R (R Z889 u22 22) u26 26)⟩,⟨(R Z2001 u40 40),(R Z6752 u82 82),(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R Z2880 u40 40),(R Z7474 u44 44),(R Z2880 u40 40),(R Z2880 u40 40)⟩⟩,⟨⟨Z244,Z4511,Z244,Z244⟩,⟨(R (R u90 (R Z1336 u82 82) 90) u122 122),Z6156,(R (R u90 (R Z1336 u82 82) 90) u122 122),(R (R u90 (R Z1336 u82 82) 90) u122 122)⟩,⟨Z2304,(R Z6908 u82 82),Z2304,Z2304⟩,⟨(R u127 Z3163 127),Z7727,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u15 Z518 15),Z5126,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1510,Z6344,Z1510,Z1510⟩,⟨(R Z2478 u40 40),(R Z7063 u44 44),(R Z2478 u40 40),(R Z2478 u40 40)⟩,Z3327⟩,⟨⟨Z693,(R (R Z5720 u32 32) u96 96),Z693,Z693⟩,⟨(R u104 (R u100 Z1862 100) 104),Z6587,(R u104 (R u100 Z1862 100) 104),(R u104 (R u100 Z1862 100) 104)⟩,⟨Z2645,(R Z7235 u82 82),Z2645,Z2645⟩,Z3577⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3854,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u88 (R u84 Z1014 84) 88),Z6042,(R u88 (R u84 Z1014 84) 88),(R u88 (R u84 Z1014 84) 88)⟩,⟨(R u42 Z2086 42),Z6810,(R u42 Z2086 42),(R u42 Z2086 42)⟩,⟨(R u113 Z2958 113),Z7609,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u15 Z308 15),(R (R Z4546 u32 32) u96 96),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1370,(R Z6198 u82 82),Z1370,Z1370⟩,⟨(R u42 Z2349 42),Z6972,(R u42 Z2349 42),(R u42 Z2349 42)⟩,⟨Z3217,Z7757,Z3217,Z3217⟩⟩,⟨⟨Z567,(R Z5190 u120 120),Z567,Z567⟩,⟨(R u63 (R u15 Z1569 15) 63),Z6470,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u49 Z2522 49),Z7124,(R u49 Z2522 49),(R u49 Z2522 49)⟩,Z3394⟩,⟨⟨Z720,(R (R Z5748 u32 32) u96 96),Z720,Z720⟩,⟨Z1906,(R Z6654 u44 44),Z1906,Z1906⟩,⟨(R u49 Z2701 49),(R Z7259 u82 82),(R u49 Z2701 49),(R u49 Z2701 49)⟩,Z3635⟩⟩,⟨⟨⟨Z139,(R (R Z3931 u32 32) u96 96),Z139,Z139⟩,⟨(R u86 Z1111 86),Z6079,(R u86 Z1111 86),(R u86 Z1111 86)⟩,⟨(R u42 Z2154 42),Z6842,(R u42 Z2154 42),(R u42 Z2154 42)⟩,⟨(R u127 Z3056 127),Z7648,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u1 Z415 1),(R (R (R Z4850 u32 32) u72 72) u96 96),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u90 (R u84 Z1422 84) 90),Z6242,(R u90 (R u84 Z1422 84) 90),(R u90 (R u84 Z1422 84) 90)⟩,⟨(R u42 Z2365 42),(R Z6996 u44 44),(R u42 Z2365 42),(R u42 Z2365 42)⟩,⟨(R u127 Z3251 127),Z7794,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨Z607,(R (R (R Z5463 u32 32) u87 87) u96 96),Z607,Z607⟩,⟨(R u100 Z1750 100),Z6534,(R u100 Z1750 100),(R u100 Z1750 100)⟩,⟨Z2541,Z7150,Z2541,Z2541⟩,Z3460⟩,⟨⟨(R u79 Z748 79),(R Z5869 u120 120),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1934,(R Z6680 u44 44),Z1934,Z1934⟩,⟨(R u113 Z2745 113),Z7297,(R u113 Z2745 113),(R u113 Z2745 113)⟩,Z3684⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3761,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z811,Z5990,Z811,Z811⟩,⟨(R u104 Z1961 104),Z6728,(R u104 Z1961 104),(R u104 Z1961 104)⟩,⟨(R u63 Z2808 63),(R Z7429 u44 44),(R u63 Z2808 63),(R u63 Z2808 63)⟩⟩,⟨⟨(R u1 Z211 1),(R (R (R Z4326 u32 32) u87 87) u96 96),(R u1 Z211 1),(R u1 Z211 1)⟩,⟨(R u90 Z1264 90),Z6132,(R u90 Z1264 90),(R u90 Z1264 90)⟩,⟨Z2274,(R Z6884 u82 82),Z2274,Z2274⟩,⟨(R Z3123 u122 122),Z7695,(R Z3123 u122 122),(R Z3123 u122 122)⟩⟩,⟨⟨(R Z480 u26 26),(R (R Z5007 u32 32) u96 96),(R Z480 u26 26),(R Z480 u26 26)⟩,⟨Z1471,Z6310,Z1471,Z1471⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z7037 u82 82),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,(R u127 Z3293 127)⟩,⟨⟨(R u79 Z656 79),(R Z5640 u120 120),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u104 (R u100 Z1845 100) 104),Z6563,(R u104 (R u100 Z1845 100) 104),(R u104 (R u100 Z1845 100) 104)⟩,⟨(R u49 Z2607 49),(R Z7215 u82 82),(R u49 Z2607 49),(R u49 Z2607 49)⟩,Z3525⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3814,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z938 u20 20),Z6019,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R u104 Z2007 104),(R Z6756 u82 82),(R u104 Z2007 104),(R u104 Z2007 104)⟩,⟨(R (R Z2885 u24 24) u40 40),Z7584,(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩⟩,⟨⟨Z258,(R (R Z4520 u32 32) u96 96),Z258,Z258⟩,⟨Z1341,Z6163,Z1341,Z1341⟩,⟨Z2327,(R Z6913 u82 82),Z2327,Z2327⟩,⟨Z3175,Z7735,Z3175,Z3175⟩⟩,⟨⟨(R u15 Z531 15),(R (R (R Z5145 u32 32) u96 96) u120 120),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R (R (R Z1526 u22 22) u26 26) u32 32),Z6416,(R (R (R Z1526 u22 22) u26 26) u32 32),(R (R (R Z1526 u22 22) u26 26) u32 32)⟩,⟨Z2493,(R Z7102 u44 44),Z2493,Z2493⟩,Z3351⟩,⟨⟨Z704,(R (R Z5724 u32 32) u96 96),Z704,Z704⟩,⟨Z1871,Z6594,Z1871,Z1871⟩,⟨(R (R Z2670 u20 20) u36 36),(R (R Z7243 u44 44) u82 82),(R (R Z2670 u20 20) u36 36),(R (R Z2670 u20 20) u36 36)⟩,Z3589⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3868,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1038,Z6054,Z1038,Z1038⟩,⟨Z2125,Z6819,Z2125,Z2125⟩,⟨(R u58 (R u42 Z2979 42) 58),(R Z7625 u44 44),(R u58 (R u42 Z2979 42) 58),(R u58 (R u42 Z2979 42) 58)⟩⟩,⟨⟨(R u79 Z341 79),(R (R Z4551 u32 32) u96 96),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1383,(R Z6210 u82 82),Z1383,Z1383⟩,⟨(R u42 Z2353 42),Z6978,(R u42 Z2353 42),(R u42 Z2353 42)⟩,⟨(R Z3226 u122 122),Z7763,(R Z3226 u122 122),(R Z3226 u122 122)⟩⟩,⟨⟨Z582,(R Z5437 u87 87),Z582,Z582⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z6476 u44 44),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2527 113),Z7129,(R u113 Z2527 113),(R u113 Z2527 113)⟩,Z3417⟩,⟨⟨(R u15 Z726 15),(R (R Z5752 u32 32) u96 96),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1917,Z6660,Z1917,Z1917⟩,⟨(R u49 Z2713 49),(R Z7266 u82 82),(R u49 Z2713 49),(R u49 Z2713 49)⟩,Z3644⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),(R (R (R Z4007 u32 32) u72 72) u96 96),(R (R Z164 u20 20) u36 36),(R (R Z164 u20 20) u36 36)⟩,⟨(R u88 (R u86 Z1118 86) 88),(R Z6084 u44 44),(R u88 (R u86 Z1118 86) 88),(R u88 (R u86 Z1118 86) 88)⟩,⟨Z2189,Z6846,Z2189,Z2189⟩,⟨(R u127 Z3063 127),Z7658,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u1 Z426 1),(R (R (R Z4857 u32 32) u72 72) u96 96),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R u84 Z1429 84),Z6254,(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨Z2376,Z7001,Z2376,Z2376⟩,⟨(R u127 Z3255 127),(R Z7809 u44 44),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨Z614,(R Z5483 u87 87),Z614,Z614⟩,⟨Z1765,Z6539,Z1765,Z1765⟩,⟨(R u49 Z2545 49),(R Z7163 u44 44),(R u49 Z2545 49),(R u49 Z2545 49)⟩,Z3467⟩,⟨⟨(R u79 Z752 79),Z5891,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1944,(R Z6684 u44 44),Z1944,Z1944⟩,⟨Z2756,Z7356,Z2756,Z2756⟩,Z3710⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3721,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z758,Z5956,Z758,Z758⟩,⟨(R Z1950 u40 40),Z6703,(R Z1950 u40 40),(R Z1950 u40 40)⟩,⟨(R Z2776 u22 22),Z7362,(R Z2776 u22 22),(R Z2776 u22 22)⟩⟩,⟨⟨(R u100 Z176 100),(R Z4047 u72 72),(R u100 Z176 100),(R u100 Z176 100)⟩,⟨(R Z1151 u24 24),(R Z6102 u82 82),(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨Z2223,Z6860,Z2223,Z2223⟩,⟨(R u58 Z3082 58),(R Z7678 u44 44),(R u58 Z3082 58),(R u58 Z3082 58)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4894 u72 72),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u84 Z1440 84),Z6262,(R u84 Z1440 84),(R u84 Z1440 84)⟩,⟨Z2384,Z7012,Z2384,Z2384⟩,⟨(R u127 Z3260 127),(R Z7833 u44 44),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u15 Z619 15),(R (R Z5587 u32 32) u96 96),(R u15 Z619 15),(R u15 Z619 15)⟩,⟨(R Z1789 u36 36),(R Z6550 u44 44),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u58 (R u49 Z2550 49) 58),(R Z7178 u82 82),(R u58 (R u49 Z2550 49) 58),(R u58 (R u49 Z2550 49) 58)⟩,Z3495⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3767,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u113 (R u65 Z853 65) 113),Z5998,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u104 Z1966 104),Z6735,(R u104 Z1966 104),(R u104 Z1966 104)⟩,⟨(R u63 Z2824 63),Z7449,(R u63 Z2824 63),(R u63 Z2824 63)⟩⟩,⟨⟨(R u65 Z226 65),(R (R Z4357 u87 87) u120 120),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1280,Z6139,Z1280,Z1280⟩,⟨(R u100 Z2285 100),(R Z6896 u44 44),(R u100 Z2285 100),(R u100 Z2285 100)⟩,⟨(R u63 Z3137 63),Z7710,(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨(R u90 Z497 90),(R (R (R Z5091 u32 32) u87 87) u96 96),(R u90 Z497 90),(R u90 Z497 90)⟩,⟨Z1491,Z6318,Z1491,Z1491⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z7047 u82 82),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,Z3319⟩,⟨⟨Z669,(R (R (R Z5660 u32 32) u96 96) u120 120),Z669,Z669⟩,⟨(R u100 Z1852 100),Z6578,(R u100 Z1852 100),(R u100 Z1852 100)⟩,⟨(R u113 Z2623 113),(R Z7227 u82 82),(R u113 Z2623 113),(R u113 Z2623 113)⟩,Z3542⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3827,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u84 Z953 84),Z6031,(R u84 Z953 84),(R u84 Z953 84)⟩,⟨(R u104 (R u100 Z2057 100) 104),Z6770,(R u104 (R u100 Z2057 100) 104),(R u104 (R u100 Z2057 100) 104)⟩,⟨(R u49 Z2927 49),Z7593,(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨(R u86 Z283 86),(R (R Z4534 u32 32) u96 96),(R u86 Z283 86),(R u86 Z283 86)⟩,⟨Z1350,(R Z6176 u82 82),Z1350,Z1350⟩,⟨Z2340,Z6928,Z2340,Z2340⟩,⟨(R u58 Z3190 58),(R Z7743 u44 44),(R u58 Z3190 58),(R u58 Z3190 58)⟩⟩,⟨⟨(R u79 Z550 79),Z5163,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u86 Z1535 86),Z6438,(R u86 Z1535 86),(R u86 Z1535 86)⟩,⟨Z2503,Z7114,Z2503,Z2503⟩,Z3359⟩,⟨⟨Z713,(R (R Z5739 u32 32) u96 96),Z713,Z713⟩,⟨Z1892,(R Z6611 u44 44),Z1892,Z1892⟩,⟨(R u84 Z2682 84),(R Z7249 u82 82),(R u84 Z2682 84),(R u84 Z2682 84)⟩,Z3602⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3881,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u86 Z1058 86),Z6064,(R u86 Z1058 86),(R u86 Z1058 86)⟩,⟨Z2135,Z6829,Z2135,Z2135⟩,⟨(R u63 Z3031 63),(R Z7638 u44 44),(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨(R Z375 u40 40),(R (R (R Z4757 u32 32) u72 72) u96 96),(R Z375 u40 40),(R Z375 u40 40)⟩,⟨Z1393,(R Z6218 u82 82),Z1393,Z1393⟩,⟨Z2358,(R Z6987 u44 44),Z2358,Z2358⟩,⟨(R u63 Z3237 63),(R Z7782 u44 44),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨Z595,(R (R (R Z5455 u32 32) u87 87) u96 96),Z595,Z595⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6488,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2532 113),Z7135,(R u113 Z2532 113),(R u113 Z2532 113)⟩,Z3437⟩,⟨⟨(R u15 Z741 15),(R Z5811 u120 120),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1923,Z6667,Z1923,Z1923⟩,⟨(R u113 Z2731 113),(R Z7279 u82 82),(R u113 Z2731 113),(R u113 Z2731 113)⟩,Z3663⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3735,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u15 Z763 15),(R Z5962 u82 82),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R u104 Z1954 104),Z6719,(R u104 Z1954 104),(R u104 Z1954 104)⟩,⟨(R u86 Z2788 86),(R Z7383 u44 44),(R u86 Z2788 86),(R u86 Z2788 86)⟩⟩,⟨⟨(R u100 (R u84 Z183 84) 100),(R (R Z4080 u32 32) u96 96),(R u100 (R u84 Z183 84) 100),(R u100 (R u84 Z183 84) 100)⟩,⟨Z1247,Z6110,Z1247,Z1247⟩,⟨Z2231,Z6872,Z2231,Z2231⟩,⟨Z3116,Z7685,Z3116,Z3116⟩⟩,⟨⟨(R u65 Z452 65),(R (R Z4910 u32 32) u96 96),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1455,(R Z6274 u44 44),Z1455,Z1455⟩,⟨Z2394,Z7023,Z2394,Z2394⟩,⟨(R u63 Z3265 63),Z7840,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u15 Z630 15),(R (R Z5603 u32 32) u96 96),(R u15 Z630 15),(R u15 Z630 15)⟩,⟨(R u100 Z1798 100),Z6555,(R u100 Z1798 100),(R u100 Z1798 100)⟩,⟨(R u113 Z2573 113),(R Z7186 u82 82),(R u113 Z2573 113),(R u113 Z2573 113)⟩,Z3501⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3793,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R (R (R Z886 u20 20) u22 22) u26 26),Z6008,(R (R (R Z886 u20 20) u22 22) u26 26),(R (R (R Z886 u20 20) u22 22) u26 26)⟩,⟨Z1975,(R Z6743 u44 44),Z1975,Z1975⟩,⟨(R (R Z2855 u87 87) u120 120),(R Z7456 u44 44),(R (R Z2855 u87 87) u120 120),(R (R Z2855 u87 87) u120 120)⟩⟩,⟨⟨(R u65 Z237 65),(R (R Z4428 u32 32) u96 96),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u90 Z1320 90),Z6148,(R u90 Z1320 90),(R u90 Z1320 90)⟩,⟨Z2295,(R Z6901 u82 82),Z2295,Z2295⟩,⟨(R u127 Z3153 127),(R Z7723 u44 44),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨Z512,(R (R Z5099 u87 87) u120 120),Z512,Z512⟩,⟨Z1497,Z6336,Z1497,Z1497⟩,⟨(R (R Z2475 u40 40) u44 44),Z7057,(R (R Z2475 u40 40) u44 44),(R (R Z2475 u40 40) u44 44)⟩,Z3324⟩,⟨⟨Z688,(R Z5705 u120 120),Z688,Z688⟩,⟨(R u104 (R u100 Z1857 100) 104),(R Z6583 u44 44),(R u104 (R u100 Z1857 100) 104),(R u104 (R u100 Z1857 100) 104)⟩,⟨(R u113 Z2634 113),(R Z7232 u82 82),(R u113 Z2634 113),(R u113 Z2634 113)⟩,Z3559⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3832,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u88 (R u84 Z1003 84) 88),(R Z6036 u82 82),(R u88 (R u84 Z1003 84) 88),(R u88 (R u84 Z1003 84) 88)⟩,⟨(R (R u104 (R Z2080 u72 72) 104) u120 120),(R Z6788 u44 44),(R (R u104 (R Z2080 u72 72) 104) u120 120),(R (R u104 (R Z2080 u72 72) 104) u120 120)⟩,⟨(R u113 Z2953 113),(R Z7600 u44 44),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R Z295 u72 72),(R (R (R Z4542 u32 32) u96 96) u120 120),(R Z295 u72 72),(R Z295 u72 72)⟩,⟨Z1364,(R Z6194 u82 82),Z1364,Z1364⟩,⟨Z2345,(R Z6966 u44 44),Z2345,Z2345⟩,⟨Z3197,(R Z7754 u44 44),Z3197,Z3197⟩⟩,⟨⟨(R u79 Z557 79),Z5186,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u90 Z1545 90),Z6456,(R u90 Z1545 90),(R u90 Z1545 90)⟩,⟨(R u49 Z2514 49),Z7120,(R u49 Z2514 49),(R u49 Z2514 49)⟩,Z3380⟩,⟨⟨Z717,(R (R (R Z5744 u32 32) u96 96) u120 120),Z717,Z717⟩,⟨Z1897,Z6622,Z1897,Z1897⟩,⟨(R u100 (R u84 Z2689 84) 100),(R Z7254 u82 82),(R u100 (R u84 Z2689 84) 100),(R u100 (R u84 Z2689 84) 100)⟩,Z3620⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3885,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u88 (R u86 Z1105 86) 88),Z6070,(R u88 (R u86 Z1105 86) 88),(R u88 (R u86 Z1105 86) 88)⟩,⟨(R u42 Z2145 42),Z6837,(R u42 Z2145 42),(R u42 Z2145 42)⟩,⟨(R u127 Z3049 127),Z7644,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),(R (R (R Z4827 u32 32) u72 72) u96 96),(R (R Z379 u24 24) u40 40),(R (R Z379 u24 24) u40 40)⟩,⟨(R (R (R Z1416 u20 20) u26 26) u32 32),(R Z6226 u82 82),(R (R (R Z1416 u20 20) u26 26) u32 32),(R (R (R Z1416 u20 20) u26 26) u32 32)⟩,⟨Z2362,Z6992,Z2362,Z2362⟩,⟨(R u127 Z3248 127),(R Z7788 u44 44),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨Z604,(R (R (R Z5460 u32 32) u87 87) u96 96),Z604,Z604⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6510,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2537 113),Z7143,(R u113 Z2537 113),(R u113 Z2537 113)⟩,Z3455⟩,⟨⟨(R u79 Z745 79),(R Z5815 u120 120),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1931,(R Z6676 u44 44),Z1931,Z1931⟩,⟨(R u113 Z2739 113),(R Z7287 u82 82),(R u113 Z2739 113),(R u113 Z2739 113)⟩,Z3671⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3758,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u79 Z788 79),Z5970,(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z1958,Z6725,Z1958,Z1958⟩,⟨(R u86 Z2799 86),Z7393,(R u86 Z2799 86),(R u86 Z2799 86)⟩⟩,⟨⟨(R u1 Z199 1),(R Z4179 u120 120),(R u1 Z199 1),(R u1 Z199 1)⟩,⟨(R Z1259 u26 26),Z6124,(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨Z2240,Z6878,Z2240,Z2240⟩,⟨(R Z3120 u122 122),(R Z7692 u44 44),(R Z3120 u122 122),(R Z3120 u122 122)⟩⟩,⟨⟨(R u42 Z466 42),(R (R Z4991 u32 32) u96 96),(R u42 Z466 42),(R u42 Z466 42)⟩,⟨Z1465,Z6286,Z1465,Z1465⟩,⟨Z2398,Z7031,Z2398,Z2398⟩,⟨(R u63 Z3270 63),Z7849,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u79 Z646 79),(R (R Z5607 u32 32) u96 96),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1809,Z6560,Z1809,Z1809⟩,⟨(R u49 Z2596 49),(R Z7196 u82 82),(R u49 Z2596 49),(R u49 Z2596 49)⟩,Z3517⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3800,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z917,Z6014,Z917,Z917⟩,⟨(R Z2002 u40 40),(R Z6753 u82 82),(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R (R Z2882 u24 24) u40 40),(R Z7479 u44 44),(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩⟩,⟨⟨Z247,(R (R Z4517 u32 32) u96 96),Z247,Z247⟩,⟨(R (R u90 (R Z1338 u82 82) 90) u122 122),Z6158,(R (R u90 (R Z1338 u82 82) 90) u122 122),(R (R u90 (R Z1338 u82 82) 90) u122 122)⟩,⟨Z2318,(R Z6909 u82 82),Z2318,Z2318⟩,⟨(R u127 Z3164 127),Z7728,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u15 Z519 15),(R (R Z5139 u32 32) u96 96),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R (R (R Z1521 u22 22) u26 26) u32 32),Z6410,(R (R (R Z1521 u22 22) u26 26) u32 32),(R (R (R Z1521 u22 22) u26 26) u32 32)⟩,⟨(R (R Z2479 u40 40) u44 44),Z7071,(R (R Z2479 u40 40) u44 44),(R (R Z2479 u40 40) u44 44)⟩,Z3328⟩,⟨⟨Z694,(R (R Z5721 u32 32) u96 96),Z694,Z694⟩,⟨(R u104 (R u100 Z1863 100) 104),Z6588,(R u104 (R u100 Z1863 100) 104),(R u104 (R u100 Z1863 100) 104)⟩,⟨Z2647,(R Z7236 u82 82),Z2647,Z2647⟩,Z3578⟩⟩,⟨⟨⟨(R Z87 u82 82),Z3860,(R Z87 u82 82),(R Z87 u82 82)⟩,⟨(R u88 (R u84 Z1015 84) 88),Z6043,(R u88 (R u84 Z1015 84) 88),(R u88 (R u84 Z1015 84) 88)⟩,⟨Z2099,(R Z6813 u44 44),Z2099,Z2099⟩,⟨(R Z2961 u122 122),(R Z7618 u44 44),(R Z2961 u122 122),(R Z2961 u122 122)⟩⟩,⟨⟨(R u15 Z309 15),(R (R Z4547 u32 32) u96 96),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1371,(R Z6200 u82 82),Z1371,Z1371⟩,⟨Z2350,Z6974,Z2350,Z2350⟩,⟨Z3223,(R Z7759 u44 44),Z3223,Z3223⟩⟩,⟨⟨Z573,Z5192,Z573,Z573⟩,⟨(R u63 (R u15 Z1572 15) 63),Z6472,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u49 Z2524 49),Z7125,(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3395⟩,⟨⟨Z721,(R (R Z5749 u32 32) u96 96),Z721,Z721⟩,⟨Z1907,(R Z6655 u44 44),Z1907,Z1907⟩,⟨(R u49 Z2705 49),(R (R Z7260 u44 44) u82 82),(R u49 Z2705 49),(R u49 Z2705 49)⟩,Z3639⟩⟩,⟨⟨⟨Z141,(R Z3978 u72 72),Z141,Z141⟩,⟨(R u86 Z1112 86),(R Z6081 u44 44),(R u86 Z1112 86),(R u86 Z1112 86)⟩,⟨(R u58 (R u42 Z2155 42) 58),(R Z6843 u44 44),(R u58 (R u42 Z2155 42) 58),(R u58 (R u42 Z2155 42) 58)⟩,⟨(R u127 Z3057 127),Z7649,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u1 Z420 1),(R (R (R Z4851 u32 32) u72 72) u96 96),(R u1 Z420 1),(R u1 Z420 1)⟩,⟨(R u90 Z1423 90),Z6244,(R u90 Z1423 90),(R u90 Z1423 90)⟩,⟨(R u42 Z2366 42),Z6997,(R u42 Z2366 42),(R u42 Z2366 42)⟩,⟨(R u127 Z3252 127),(R Z7803 u44 44),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨Z610,(R Z5477 u87 87),Z610,Z610⟩,⟨(R u100 Z1751 100),Z6535,(R u100 Z1751 100),(R u100 Z1751 100)⟩,⟨(R u49 Z2542 49),(R Z7158 u44 44),(R u49 Z2542 49),(R u49 Z2542 49)⟩,Z3463⟩,⟨⟨(R u79 Z749 79),Z5871,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1941,(R Z6681 u44 44),Z1941,Z1941⟩,⟨Z2750,Z7322,Z2750,Z2750⟩,Z3686⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3762,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u49 (R u1 Z821 1) 49),Z5991,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R u104 Z1962 104),Z6729,(R u104 Z1962 104),(R u104 Z1962 104)⟩,⟨(R u63 Z2811 63),Z7434,(R u63 Z2811 63),(R u63 Z2811 63)⟩⟩,⟨⟨(R u1 Z212 1),(R (R (R Z4327 u32 32) u87 87) u96 96),(R u1 Z212 1),(R u1 Z212 1)⟩,⟨(R u90 Z1265 90),Z6134,(R u90 Z1265 90),(R u90 Z1265 90)⟩,⟨Z2275,Z6889,Z2275,Z2275⟩,⟨Z3124,(R Z7700 u44 44),Z3124,Z3124⟩⟩,⟨⟨Z486,(R (R Z5008 u32 32) u96 96),Z486,Z486⟩,⟨Z1473,Z6311,Z1473,Z1473⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z7041 u82 82),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,(R u127 Z3296 127)⟩,⟨⟨(R u79 Z657 79),Z5642,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u100 Z1846 100),Z6564,(R u100 Z1846 100),(R u100 Z1846 100)⟩,⟨(R u49 Z2609 49),(R Z7217 u82 82),(R u49 Z2609 49),(R u49 Z2609 49)⟩,Z3536⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3816,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z940 u20 20),Z6022,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R u104 Z2009 104),(R Z6758 u82 82),(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨Z2912,Z7586,Z2912,Z2912⟩⟩,⟨⟨Z262,(R (R Z4522 u32 32) u96 96),Z262,Z262⟩,⟨Z1343,Z6164,Z1343,Z1343⟩,⟨Z2328,(R Z6915 u82 82),Z2328,Z2328⟩,⟨Z3177,(R Z7736 u44 44),Z3177,Z3177⟩⟩,⟨⟨(R u79 Z539 79),(R (R Z5146 u32 32) u96 96),(R u79 Z539 79),(R u79 Z539 79)⟩,⟨(R u90 (R u86 Z1531 86) 90),Z6418,(R u90 (R u86 Z1531 86) 90),(R u90 (R u86 Z1531 86) 90)⟩,⟨(R u104 Z2494 104),Z7108,(R u104 Z2494 104),(R u104 Z2494 104)⟩,Z3352⟩,⟨⟨Z706,(R (R Z5728 u32 32) u96 96),Z706,Z706⟩,⟨Z1873,Z6595,Z1873,Z1873⟩,⟨(R (R Z2671 u20 20) u36 36),(R Z7244 u82 82),(R (R Z2671 u20 20) u36 36),(R (R Z2671 u20 20) u36 36)⟩,Z3591⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3874,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R Z1044 u22 22),Z6056,(R Z1044 u22 22),(R Z1044 u22 22)⟩,⟨(R Z2130 u106 106),Z6823,(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨(R u58 (R Z2987 u26 26) 58),Z7627,(R u58 (R Z2987 u26 26) 58),(R u58 (R Z2987 u26 26) 58)⟩⟩,⟨⟨(R u79 Z344 79),(R (R Z4552 u32 32) u96 96),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1388,(R Z6212 u82 82),Z1388,Z1388⟩,⟨(R u42 Z2354 42),Z6979,(R u42 Z2354 42),(R u42 Z2354 42)⟩,⟨Z3227,Z7764,Z3227,Z3227⟩⟩,⟨⟨(R Z587 u44 44),(R (R (R Z5443 u32 32) u87 87) u96 96),(R Z587 u44 44),(R Z587 u44 44)⟩,⟨Z1659,Z6478,Z1659,Z1659⟩,⟨(R u113 Z2528 113),Z7131,(R u113 Z2528 113),(R u113 Z2528 113)⟩,Z3418⟩,⟨⟨(R u15 Z728 15),Z5791,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1918,Z6662,Z1918,Z1918⟩,⟨(R u49 Z2717 49),(R (R Z7267 u44 44) u82 82),(R u49 Z2717 49),(R u49 Z2717 49)⟩,Z3645⟩⟩,⟨⟨⟨(R (R Z165 u20 20) u36 36),(R (R (R Z4008 u32 32) u72 72) u96 96),(R (R Z165 u20 20) u36 36),(R (R Z165 u20 20) u36 36)⟩,⟨(R u86 (R Z1127 u82 82) 86),Z6086,(R u86 (R Z1127 u82 82) 86),(R u86 (R Z1127 u82 82) 86)⟩,⟨(R Z2212 u44 44),Z6848,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3068,(R Z7662 u44 44),Z3068,Z3068⟩⟩,⟨⟨(R u65 Z434 65),(R (R (R Z4858 u32 32) u72 72) u96 96),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1430,Z6255,Z1430,Z1430⟩,⟨Z2377,(R Z7004 u44 44),Z2377,Z2377⟩,⟨(R u127 Z3256 127),(R Z7810 u44 44),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨Z615,(R Z5484 u87 87),Z615,Z615⟩,⟨Z1782,Z6540,Z1782,Z1782⟩,⟨(R u58 (R u49 Z2546 49) 58),(R Z7164 u44 44),(R u58 (R u49 Z2546 49) 58),(R u58 (R u49 Z2546 49) 58)⟩,Z3488⟩,⟨⟨(R u79 Z753 79),Z5915,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R Z1945 u40 40),Z6690,(R Z1945 u40 40),(R Z1945 u40 40)⟩,⟨Z2764,(R Z7357 u44 44),Z2764,Z2764⟩,Z3715⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3722,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u15 Z759 15),Z5958,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R u104 Z1951 104),Z6713,(R u104 Z1951 104),(R u104 Z1951 104)⟩,⟨(R Z2777 u22 22),(R Z7365 u44 44),(R Z2777 u22 22),(R Z2777 u22 22)⟩⟩,⟨⟨(R u100 (R u84 Z177 84) 100),(R (R Z4077 u32 32) u96 96),(R u100 (R u84 Z177 84) 100),(R u100 (R u84 Z177 84) 100)⟩,⟨(R Z1153 u24 24),(R Z6104 u82 82),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2224,Z6861,Z2224,Z2224⟩,⟨(R u58 Z3086 58),(R Z7679 u44 44),(R u58 Z3086 58),(R u58 Z3086 58)⟩⟩,⟨⟨(R u65 Z447 65),(R Z4897 u72 72),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1447,Z6264,Z1447,Z1447⟩,⟨Z2388,Z7013,Z2388,Z2388⟩,⟨(R u127 Z3261 127),(R Z7834 u44 44),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u15 Z620 15),Z5596,(R u15 Z620 15),(R u15 Z620 15)⟩,⟨Z1791,(R Z6551 u44 44),Z1791,Z1791⟩,⟨(R u49 Z2551 49),(R Z7179 u82 82),(R u49 Z2551 49),(R u49 Z2551 49)⟩,Z3496⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3769,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u113 (R u65 Z856 65) 113),Z6000,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1967,Z6737,Z1967,Z1967⟩,⟨(R u63 Z2826 63),Z7450,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u65 Z227 65),(R (R Z4359 u87 87) u120 120),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1287,Z6140,Z1287,Z1287⟩,⟨(R u100 Z2286 100),Z6897,(R u100 Z2286 100),(R u100 Z2286 100)⟩,⟨(R u63 Z3140 63),(R Z7718 u44 44),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u90 Z499 90),(R Z5093 u87 87),(R u90 Z499 90),(R u90 Z499 90)⟩,⟨Z1494,Z6320,Z1494,Z1494⟩,⟨(R u127 (R u79 Z2446 79) 127),(R (R Z7048 u44 44) u82 82),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,Z3320⟩,⟨⟨Z671,(R (R Z5661 u32 32) u96 96),Z671,Z671⟩,⟨(R u100 Z1853 100),Z6579,(R u100 Z1853 100),(R u100 Z1853 100)⟩,⟨(R u113 Z2624 113),(R Z7228 u82 82),(R u113 Z2624 113),(R u113 Z2624 113)⟩,Z3543⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3829,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z969 u87 87),Z6032,(R Z969 u87 87),(R Z969 u87 87)⟩,⟨(R u104 Z2058 104),(R Z6774 u44 44),(R u104 Z2058 104),(R u104 Z2058 104)⟩,⟨(R u49 Z2930 49),Z7594,(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R u86 Z290 86),(R (R Z4536 u32 32) u96 96),(R u86 Z290 86),(R u86 Z290 86)⟩,⟨Z1351,(R Z6182 u82 82),Z1351,Z1351⟩,⟨Z2342,Z6936,Z2342,Z2342⟩,⟨(R u58 Z3194 58),Z7744,(R u58 Z3194 58),(R u58 Z3194 58)⟩⟩,⟨⟨(R u79 Z551 79),Z5164,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1536,Z6442,Z1536,Z1536⟩,⟨(R u49 Z2509 49),Z7116,(R u49 Z2509 49),(R u49 Z2509 49)⟩,Z3372⟩,⟨⟨Z714,(R (R (R Z5740 u32 32) u96 96) u120 120),Z714,Z714⟩,⟨Z1893,(R Z6612 u44 44),Z1893,Z1893⟩,⟨(R u100 (R u84 Z2683 84) 100),(R Z7251 u82 82),(R u100 (R u84 Z2683 84) 100),(R u100 (R u84 Z2683 84) 100)⟩,Z3603⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3882,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u86 Z1059 86),Z6066,(R u86 Z1059 86),(R u86 Z1059 86)⟩,⟨(R u42 Z2141 42),Z6830,(R u42 Z2141 42),(R u42 Z2141 42)⟩,⟨(R u63 Z3036 63),Z7639,(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨(R (R Z376 u24 24) u40 40),(R (R (R (R Z4802 u32 32) u72 72) u87 87) u96 96),(R (R Z376 u24 24) u40 40),(R (R Z376 u24 24) u40 40)⟩,⟨Z1394,(R Z6219 u82 82),Z1394,Z1394⟩,⟨(R u42 Z2359 42),Z6988,(R u42 Z2359 42),(R u42 Z2359 42)⟩,⟨(R u63 Z3238 63),Z7783,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨Z601,(R (R (R Z5456 u32 32) u87 87) u96 96),Z601,Z601⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6494,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2534 113),Z7139,(R u113 Z2534 113),(R u113 Z2534 113)⟩,Z3451⟩,⟨⟨(R u79 Z742 79),Z5812,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1924,Z6668,Z1924,Z1924⟩,⟨(R u113 Z2732 113),(R (R Z7283 u44 44) u82 82),(R u113 Z2732 113),(R u113 Z2732 113)⟩,Z3665⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3737,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u15 Z765 15),(R Z5964 u82 82),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z1955,Z6720,Z1955,Z1955⟩,⟨(R u86 Z2789 86),(R Z7388 u44 44),(R u86 Z2789 86),(R u86 Z2789 86)⟩⟩,⟨⟨(R u100 (R u84 Z187 84) 100),(R (R Z4146 u32 32) u96 96),(R u100 (R u84 Z187 84) 100),(R u100 (R u84 Z187 84) 100)⟩,⟨Z1254,Z6112,Z1254,Z1254⟩,⟨Z2236,(R Z6874 u44 44),Z2236,Z2236⟩,⟨Z3117,Z7688,Z3117,Z3117⟩⟩,⟨⟨Z459,(R (R (R Z4955 u32 32) u87 87) u96 96),Z459,Z459⟩,⟨Z1456,(R Z6276 u44 44),Z1456,Z1456⟩,⟨(R Z2395 u106 106),(R Z7027 u44 44),(R Z2395 u106 106),(R Z2395 u106 106)⟩,⟨(R u63 Z3266 63),(R Z7843 u44 44),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u15 Z632 15),(R (R Z5604 u32 32) u96 96),(R u15 Z632 15),(R u15 Z632 15)⟩,⟨(R u100 Z1799 100),Z6556,(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨(R (R Z2593 u82 82) u122 122),(R Z7190 u82 82),(R (R Z2593 u82 82) u122 122),(R (R Z2593 u82 82) u122 122)⟩,Z3503⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3794,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R (R Z887 u20 20) u22 22),(R Z6010 u44 44),(R (R Z887 u20 20) u22 22),(R (R Z887 u20 20) u22 22)⟩,⟨Z1977,Z6744,Z1977,Z1977⟩,⟨Z2860,Z7457,Z2860,Z2860⟩⟩,⟨⟨(R u65 Z238 65),(R (R Z4470 u32 32) u96 96),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R u90 Z1326 90),(R Z6150 u44 44),(R u90 Z1326 90),(R u90 Z1326 90)⟩,⟨Z2300,(R Z6905 u82 82),Z2300,Z2300⟩,⟨(R u127 Z3154 127),(R Z7724 u44 44),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u15 Z513 15),(R (R Z5116 u32 32) u96 96),(R u15 Z513 15),(R u15 Z513 15)⟩,⟨Z1499,Z6338,Z1499,Z1499⟩,⟨(R (R Z2476 u40 40) u44 44),Z7058,(R (R Z2476 u40 40) u44 44),(R (R Z2476 u40 40) u44 44)⟩,Z3325⟩,⟨⟨Z689,(R (R Z5717 u32 32) u96 96),Z689,Z689⟩,⟨(R u100 Z1858 100),(R Z6584 u44 44),(R u100 Z1858 100),(R u100 Z1858 100)⟩,⟨(R u113 Z2635 113),(R (R Z7233 u44 44) u82 82),(R u113 Z2635 113),(R u113 Z2635 113)⟩,Z3561⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3847,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u84 Z1004 84),Z6038,(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨Z2083,Z6791,Z2083,Z2083⟩,⟨(R u113 Z2955 113),Z7601,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨Z300,(R (R (R Z4544 u32 32) u96 96) u120 120),Z300,Z300⟩,⟨Z1366,(R Z6195 u82 82),Z1366,Z1366⟩,⟨Z2347,Z6967,Z2347,Z2347⟩,⟨Z3201,Z7755,Z3201,Z3201⟩⟩,⟨⟨Z562,Z5188,Z562,Z562⟩,⟨(R u86 Z1546 86),Z6458,(R u86 Z1546 86),(R u86 Z1546 86)⟩,⟨(R u49 Z2515 49),Z7122,(R u49 Z2515 49),(R u49 Z2515 49)⟩,Z3392⟩,⟨⟨Z718,(R (R Z5746 u32 32) u96 96),Z718,Z718⟩,⟨Z1899,Z6623,Z1899,Z1899⟩,⟨(R u100 (R u84 Z2693 84) 100),(R Z7255 u82 82),(R u100 (R u84 Z2693 84) 100),(R u100 (R u84 Z2693 84) 100)⟩,Z3632⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3886,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u88 (R u86 Z1106 86) 88),Z6071,(R u88 (R u86 Z1106 86) 88),(R u88 (R u86 Z1106 86) 88)⟩,⟨(R u58 (R u42 Z2146 42) 58),Z6839,(R u58 (R u42 Z2146 42) 58),(R u58 (R u42 Z2146 42) 58)⟩,⟨(R u127 Z3050 127),Z7646,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨Z406,(R Z4837 u72 72),Z406,Z406⟩,⟨(R (R Z1418 u20 20) u26 26),(R Z6228 u82 82),(R (R Z1418 u20 20) u26 26),(R (R Z1418 u20 20) u26 26)⟩,⟨Z2363,Z6993,Z2363,Z2363⟩,⟨(R u127 Z3249 127),(R Z7789 u44 44),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨Z605,(R (R (R (R Z5461 u32 32) u87 87) u96 96) u120 120),Z605,Z605⟩,⟨Z1712,(R Z6514 u44 44),Z1712,Z1712⟩,⟨(R u113 Z2538 113),(R Z7147 u44 44),(R u113 Z2538 113),(R u113 Z2538 113)⟩,Z3456⟩,⟨⟨(R u79 Z746 79),Z5816,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1932,(R Z6678 u44 44),Z1932,Z1932⟩,⟨(R u113 Z2743 113),(R Z7288 u82 82),(R u113 Z2743 113),(R u113 Z2743 113)⟩,Z3672⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3759,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u79 Z791 79),Z5978,(R u79 Z791 79),(R u79 Z791 79)⟩,⟨Z1959,(R Z6726 u44 44),Z1959,Z1959⟩,⟨(R Z2800 u120 120),Z7395,(R Z2800 u120 120),(R Z2800 u120 120)⟩⟩,⟨⟨(R u1 Z200 1),Z4187,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R Z1260 u26 26),Z6130,(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨Z2241,Z6879,Z2241,Z2241⟩,⟨(R Z3121 u122 122),Z7693,(R Z3121 u122 122),(R Z3121 u122 122)⟩⟩,⟨⟨Z470,(R (R Z5003 u32 32) u96 96),Z470,Z470⟩,⟨Z1466,Z6288,Z1466,Z1466⟩,⟨(R Z2399 u106 106),Z7032,(R Z2399 u106 106),(R Z2399 u106 106)⟩,(R u63 Z3272 63)⟩,⟨⟨(R u79 Z647 79),Z5619,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1811,Z6561,Z1811,Z1811⟩,⟨(R u49 Z2597 49),(R (R Z7197 u44 44) u82 82),(R u49 Z2597 49),(R u49 Z2597 49)⟩,Z3521⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3810,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z934,Z6015,Z934,Z934⟩,⟨(R u104 Z2004 104),(R Z6754 u82 82),(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨(R (R Z2883 u24 24) u40 40),(R Z7480 u44 44),(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩⟩,⟨⟨Z249,(R (R Z4518 u32 32) u96 96),Z249,Z249⟩,⟨(R (R u90 (R Z1339 u82 82) 90) u122 122),Z6160,(R (R u90 (R Z1339 u82 82) 90) u122 122),(R (R u90 (R Z1339 u82 82) 90) u122 122)⟩,⟨Z2319,(R Z6911 u82 82),Z2319,Z2319⟩,⟨(R u127 Z3165 127),Z7730,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u15 Z524 15),(R (R Z5140 u32 32) u96 96),(R u15 Z524 15),(R u15 Z524 15)⟩,⟨(R (R (R Z1522 u22 22) u26 26) u32 32),Z6412,(R (R (R Z1522 u22 22) u26 26) u32 32),(R (R (R Z1522 u22 22) u26 26) u32 32)⟩,⟨(R u104 Z2491 104),Z7072,(R u104 Z2491 104),(R u104 Z2491 104)⟩,Z3335⟩,⟨⟨Z695,(R (R (R Z5722 u32 32) u96 96) u120 120),Z695,Z695⟩,⟨(R u100 Z1864 100),Z6590,(R u100 Z1864 100),(R u100 Z1864 100)⟩,⟨Z2652,(R Z7238 u82 82),Z2652,Z2652⟩,Z3579⟩⟩,⟨⟨⟨Z88,Z3861,Z88,Z88⟩,⟨(R u84 (R Z1020 u82 82) 84),Z6050,(R u84 (R Z1020 u82 82) 84),(R u84 (R Z1020 u82 82) 84)⟩,⟨Z2121,Z6816,Z2121,Z2121⟩,⟨(R u58 (R u42 Z2968 42) 58),(R Z7623 u44 44),(R u58 (R u42 Z2968 42) 58),(R u58 (R u42 Z2968 42) 58)⟩⟩,⟨⟨(R u15 Z314 15),(R (R Z4548 u32 32) u96 96),(R u15 Z314 15),(R u15 Z314 15)⟩,⟨Z1381,(R Z6202 u82 82),Z1381,Z1381⟩,⟨Z2351,Z6976,Z2351,Z2351⟩,⟨(R Z3224 u122 122),(R Z7760 u44 44),(R Z3224 u122 122),(R Z3224 u122 122)⟩⟩,⟨⟨Z576,(R (R (R Z5432 u32 32) u87 87) u96 96),Z576,Z576⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z6473 u44 44),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2525 113),Z7126,(R u113 Z2525 113),(R u113 Z2525 113)⟩,Z3397⟩,⟨⟨Z722,(R (R (R Z5750 u32 32) u96 96) u120 120),Z722,Z722⟩,⟨Z1911,(R Z6656 u44 44),Z1911,Z1911⟩,⟨(R u49 Z2706 49),(R Z7261 u82 82),(R u49 Z2706 49),(R u49 Z2706 49)⟩,Z3641⟩⟩,⟨⟨⟨Z146,(R Z4002 u72 72),Z146,Z146⟩,⟨(R u88 (R u86 Z1116 86) 88),(R Z6082 u44 44),(R u88 (R u86 Z1116 86) 88),(R u88 (R u86 Z1116 86) 88)⟩,⟨(R u58 (R u42 Z2156 42) 58),Z6844,(R u58 (R u42 Z2156 42) 58),(R u58 (R u42 Z2156 42) 58)⟩,⟨(R u127 Z3061 127),Z7650,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u1 Z423 1),(R (R (R Z4855 u32 32) u72 72) u96 96),(R u1 Z423 1),(R u1 Z423 1)⟩,⟨(R u90 Z1424 90),Z6246,(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨(R u42 Z2367 42),Z6998,(R u42 Z2367 42),(R u42 Z2367 42)⟩,⟨(R u127 Z3253 127),Z7804,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨Z612,(R Z5480 u87 87),Z612,Z612⟩,⟨(R u100 Z1754 100),Z6536,(R u100 Z1754 100),(R u100 Z1754 100)⟩,⟨(R u58 (R u49 Z2543 49) 58),Z7159,(R u58 (R u49 Z2543 49) 58),(R u58 (R u49 Z2543 49) 58)⟩,Z3464⟩,⟨⟨(R u79 Z750 79),(R Z5872 u120 120),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1942,(R Z6682 u44 44),Z1942,Z1942⟩,⟨Z2753,Z7349,Z2753,Z2753⟩,Z3688⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3763,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u49 (R u1 Z827 1) 49),Z5992,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u104 Z1963 104),(R Z6731 u82 82),(R u104 Z1963 104),(R u104 Z1963 104)⟩,⟨(R u63 Z2814 63),Z7444,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u1 Z213 1),(R (R (R Z4328 u32 32) u87 87) u96 96),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R u90 Z1267 90),Z6135,(R u90 Z1267 90),(R u90 Z1267 90)⟩,⟨(R u100 Z2276 100),Z6890,(R u100 Z2276 100),(R u100 Z2276 100)⟩,⟨(R u63 Z3127 63),Z7701,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u90 Z488 90),(R (R (R Z5009 u32 32) u96 96) u120 120),(R u90 Z488 90),(R u90 Z488 90)⟩,⟨Z1479,Z6312,Z1479,Z1479⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z7042 u82 82),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,(R (R Z3316 u96 96) u120 120)⟩,⟨⟨(R u79 Z658 79),(R (R Z5654 u32 32) u96 96),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R u104 (R u100 Z1849 100) 104),Z6570,(R u104 (R u100 Z1849 100) 104),(R u104 (R u100 Z1849 100) 104)⟩,⟨(R u49 Z2610 49),(R Z7219 u82 82),(R u49 Z2610 49),(R u49 Z2610 49)⟩,Z3538⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3817,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z941 u20 20),Z6023,(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R u104 Z2010 104),(R (R Z6759 u44 44) u82 82),(R u104 Z2010 104),(R u104 Z2010 104)⟩,⟨(R u58 (R u49 Z2917 49) 58),Z7588,(R u58 (R u49 Z2917 49) 58),(R u58 (R u49 Z2917 49) 58)⟩⟩,⟨⟨(R Z270 u22 22),(R (R Z4524 u32 32) u96 96),(R Z270 u22 22),(R Z270 u22 22)⟩,⟨Z1344,(R Z6170 u82 82),Z1344,Z1344⟩,⟨Z2329,Z6922,Z2329,Z2329⟩,⟨(R u58 Z3182 58),Z7737,(R u58 Z3182 58),(R u58 Z3182 58)⟩⟩,⟨⟨(R u79 Z543 79),(R (R Z5147 u32 32) u96 96),(R u79 Z543 79),(R u79 Z543 79)⟩,⟨(R u90 Z1532 90),Z6426,(R u90 Z1532 90),(R u90 Z1532 90)⟩,⟨(R u104 Z2495 104),Z7110,(R u104 Z2495 104),(R u104 Z2495 104)⟩,Z3353⟩,⟨⟨Z708,(R (R (R Z5729 u32 32) u96 96) u120 120),Z708,Z708⟩,⟨Z1874,Z6596,Z1874,Z1874⟩,⟨(R (R Z2672 u20 20) u36 36),(R Z7245 u82 82),(R (R Z2672 u20 20) u36 36),(R (R Z2672 u20 20) u36 36)⟩,Z3595⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3875,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R Z1046 u22 22),Z6059,(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨(R Z2131 u106 106),(R Z6824 u44 44),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u63 Z3024 63),Z7633,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R (R Z349 u72 72) u87 87),Z4617,(R (R Z349 u72 72) u87 87),(R (R Z349 u72 72) u87 87)⟩,⟨Z1389,(R (R Z6214 u44 44) u82 82),Z1389,Z1389⟩,⟨(R u42 Z2355 42),Z6980,(R u42 Z2355 42),(R u42 Z2355 42)⟩,⟨(R Z3228 u122 122),Z7766,(R Z3228 u122 122),(R Z3228 u122 122)⟩⟩,⟨⟨(R Z588 u44 44),(R Z5445 u87 87),(R Z588 u44 44),(R Z588 u44 44)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6482,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2529 113),(R Z7132 u44 44),(R u113 Z2529 113),(R u113 Z2529 113)⟩,Z3432⟩,⟨⟨(R u15 Z731 15),Z5807,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1919,Z6663,Z1919,Z1919⟩,⟨(R u49 Z2718 49),(R Z7268 u82 82),(R u49 Z2718 49),(R u49 Z2718 49)⟩,Z3649⟩⟩,⟨⟨⟨(R (R Z166 u20 20) u36 36),(R Z4014 u72 72),(R (R Z166 u20 20) u36 36),(R (R Z166 u20 20) u36 36)⟩,⟨Z1141,Z6090,Z1141,Z1141⟩,⟨Z2217,(R Z6851 u44 44),Z2217,Z2217⟩,⟨Z3071,Z7663,Z3071,Z3071⟩⟩,⟨⟨(R u65 Z437 65),(R Z4868 u72 72),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u90 (R u84 Z1434 84) 90),Z6256,(R u90 (R u84 Z1434 84) 90),(R u90 (R u84 Z1434 84) 90)⟩,⟨Z2378,Z7005,Z2378,Z2378⟩,⟨(R u127 Z3257 127),Z7812,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z616,(R Z5486 u87 87),Z616,Z616⟩,⟨(R Z1786 u36 36),Z6546,(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u49 Z2547 49),(R Z7165 u44 44),(R u49 Z2547 49),(R u49 Z2547 49)⟩,Z3489⟩,⟨⟨(R u79 Z754 79),(R Z5935 u44 44),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R Z1946 u40 40),Z6694,(R Z1946 u40 40),(R Z1946 u40 40)⟩,⟨Z2765,Z7358,Z2765,Z2765⟩,Z3716⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29403 ok29403)
