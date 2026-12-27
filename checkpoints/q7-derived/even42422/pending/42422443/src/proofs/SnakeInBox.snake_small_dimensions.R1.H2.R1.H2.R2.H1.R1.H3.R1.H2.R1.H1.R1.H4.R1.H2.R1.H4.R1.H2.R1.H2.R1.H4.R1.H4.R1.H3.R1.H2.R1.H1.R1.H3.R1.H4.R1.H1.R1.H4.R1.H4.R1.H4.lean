import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H4_R1_H4_R1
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
private def s32606 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 107212047581200) (lf 57349) (lf 57349)) (node (lf 11745435783) (lf 7822176177757792567324) (lf 11745435783) (lf 11745435783)) (node (lf 133605361361107) (lf 945830694914506760) (lf 133605361361107) (lf 133605361361107)) (node (lf 8121147447) (lf 828739301008605196) (lf 8121147447) (lf 8121147447))) (node (node (lf 1138699) (lf 107214598111286) (lf 1138699) (lf 1138699)) (node (lf 1466419) (lf 8264961092519480180776) (lf 1466419) (lf 1466419)) (node (lf 745557) (lf 105015977410596) (lf 745557) (lf 745557)) (node (lf 1056879) (lf 9002956945263654748180) (lf 1056879) (lf 1056879))) (node (node (lf 5570207763) (lf 1116971880478343184) (lf 5570207763) (lf 5570207763)) (node (lf 9224227824150620029082) (lf 7822347324439237607470) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 7047274567) (lf 891820491177246788) (lf 7047274567) (lf 7047274567)) (node (lf 3375389) (lf 1098993765584617520) (lf 3375389) (lf 3375389))) (node (node (lf 15944730714125) (lf 756690501989793816) (lf 15944730714125) (lf 15944730714125)) (node (lf 963883583311200390) (lf 1117015860944044104) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 7449960527) (lf 1044909887320260616) (lf 7449960527) (lf 7449960527)) (lf 3539277))) (node (node (node (lf 1597587) (lf 107213658325016) (lf 1597587) (lf 1597587)) (node (lf 26940786647049) (lf 7822239228152575868956) (lf 26940786647049) (lf 26940786647049)) (node (lf 5704818709) (lf 828739303625916428) (lf 5704818709) (lf 5704818709)) (node (lf 113643749955258445950943288) (lf 9002839847275296391180) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 1140957195) (lf 1116999922454822970) (lf 1140957195) (lf 1140957195)) (node (lf 16443138197) (lf 1116985074618269736) (lf 16443138197) (lf 16443138197)) (node (lf 12839492374438240485404) (lf 134153237332004) (lf 12839492374438240485404) (lf 12839492374438240485404)) (node (lf 1958111) (lf 909828284765110308) (lf 1958111) (lf 1958111))) (node (node (lf 10182981044251920580612) (lf 7600815242275805528080) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 16980091037) (lf 9298239972726016966702) (lf 16980091037) (lf 16980091037)) (node (lf 66527500754985) (lf 1004413780866187334) (lf 66527500754985) (lf 66527500754985)) (node (lf 3260715) (lf 7748515317645549535288) (lf 3260715) (lf 3260715))) (node (node (lf 846764701413228684) (lf 963862685005709336) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 58829979639883) (lf 9298167932724164952142) (lf 58829979639883) (lf 58829979639883)) (node (lf 1657386792662138928) (lf 7231925392399170682888) (lf 1657386792662138928) (lf 1657386792662138928)) (lf 3342685))) (node (node (node (lf 10000375941) (lf 107212853280796) (lf 10000375941) (lf 10000375941)) (node (lf 10994736881380318601250) (lf 1116978477548503068) (lf 10994736881380318601250) (lf 10994736881380318601250)) (node (lf 14430134471) (lf 1098983321835044876) (lf 14430134471) (lf 14430134471)) (node (lf 17249018089) (lf 882786895388770324) (lf 17249018089) (lf 17249018089))) (node (node (lf 5301985295) (lf 1080977173353726030) (lf 5301985295) (lf 5301985295)) (node (lf 12416639127) (lf 8855401018067335692328) (lf 12416639127) (lf 12416639127)) (node (lf 942181) (lf 122608700391472) (lf 942181) (lf 942181)) (node (lf 17249018097) (lf 1098993765584617508) (lf 17249018097) (lf 17249018097))) (node (node (lf 5838921751) (lf 9150368766067990708240) (lf 5838921751) (lf 5838921751)) (node (lf 565315) (lf 9150666024534118629430) (lf 565315) (lf 565315)) (node (lf 136905372803301) (lf 1099005860212703327) (lf 136905372803301) (lf 136905372803301)) (node (lf 3391803) (lf 7748524331441874059332) (lf 3391803) (lf 3391803))) (node (node (lf 1269911) (lf 954863182198259736) (lf 1269911) (lf 1269911)) (node (lf 182523896823820) (lf 9298167939321234718810) (lf 182523896823820) (lf 182523896823820)) (node (lf 16443662547) (lf 7453367386077380771848) (lf 16443662547) (lf 16443662547)) (lf 3539307))) (node (node (node (lf 13745036271623) (lf 981891932425502760) (lf 13745036271623) (lf 13745036271623)) (node (lf 26941189349391) (lf 9150593952646429409308) (lf 26941189349391) (lf 26941189349391)) (node (lf 16644833492) (lf 1004413777510744084) (lf 16644833492) (lf 16644833492)) (node (lf 16846315739) (lf 7453313349478921994260) (lf 16846315739) (lf 16846315739))) (node (node (lf 10035172900632860393480) (lf 1117012567442522202) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 16711622825) (lf 8855256906177794457646) (lf 16711622825) (lf 16711622825)) (node (lf 1876069) (lf 909832140035276850) (lf 1876069) (lf 1876069)) (node (lf 3244301) (lf 945857082320945200) (lf 3244301) (lf 3244301))) (node (node (lf 10330428900450345582600) (lf 1134986279256653840) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 1026937276495052932) (lf 981897974504865864) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 16040943819) (lf 6789068426640514777096) (lf 16040943819) (lf 16040943819)) (node (lf 3342661) (lf 9003056058540317540434) (lf 3342661) (lf 3342661))) (node (node (lf 270353) (lf 1117009263874179096) (lf 270353) (lf 270353)) (node (lf 15034073232) (lf 74773166424072) (lf 15034073232) (lf 15034073232)) (node (lf 139104933028083) (lf 6936642381429482881036) (lf 139104933028083) (lf 139104933028083)) (lf 3449251)))) (node (node (node (node (lf 155655) (lf 878301992559493136) (lf 155655) (lf 155655)) (node (lf 15503532167) (lf 8855193845887406506012) (lf 15503532167) (lf 15503532167)) (node (lf 8043744303020015894674) (lf 1098953083654496264) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 16712130791) (lf 909804095509233676) (lf 16712130791) (lf 16712130791))) (node (node (lf 80396297311661228071944203) (lf 981891933365026870) (lf 80396297311661228071944203) (lf 80396297311661228071944203)) (node (lf 12282388627) (lf 7822257249148155150376) (lf 12282388627) (lf 12282388627)) (node (lf 745501) (lf 122608700391460) (lf 745501) (lf 745501)) (node (lf 14093889000144529899614) (lf 101158828245028) (lf 14093889000144529899614) (lf 14093889000144529899614))) (node (node (lf 12013707411) (lf 6715317483540607893520) (lf 12013707411) (lf 12013707411)) (node (lf 8389107771) (lf 8855392014166615818286) (lf 8389107771) (lf 8389107771)) (node (lf 16577798375) (lf 909834883244310596) (lf 16577798375) (lf 16577798375)) (node (lf 3473695) (lf 7305793456577180106802) (lf 3473695) (lf 3473695))) (node (node (lf 1946329101) (lf 85766739034136) (lf 1946329101) (lf 1946329101)) (node (lf 57729259987013) (lf 1135043453861691464) (lf 57729259987013) (lf 57729259987013)) (node (lf 16175194319) (lf 7305676339897124077576) (lf 16175194319) (lf 16175194319)) (lf 3490127))) (node (node (node (lf 1409359877) (lf 113262784528408) (lf 1409359877) (lf 1409359877)) (node (lf 57727112224777) (lf 9297978754052024352796) (lf 57727112224777) (lf 57727112224777)) (node (lf 16443416787) (lf 1004410478438940684) (lf 16443416787) (lf 16443416787)) (node (lf 13872528070710125199416) (lf 9002857861673805905932) (lf 13872528070710125199416) (lf 13872528070710125199416))) (node (node (lf 86321394720907) (lf 117660831105096) (lf 86321394720907) (lf 86321394720907)) (node (lf 16443220117) (lf 8043708250025619996712) (lf 16443220117) (lf 16443220117)) (node (lf 778327) (lf 882798991828877354) (lf 778327) (lf 778327)) (node (lf 8658067577) (lf 882808885621522468) (lf 8658067577) (lf 8658067577))) (node (node (lf 117108525670547) (lf 8264898028930557345808) (lf 117108525670547) (lf 117108525670547)) (node (lf 1564847) (lf 954863182198407222) (lf 1564847) (lf 1564847)) (node (lf 66528037642313) (lf 1044943972181205062) (lf 66528037642313) (lf 66528037642313)) (node (lf 3506479) (lf 7748524324844804292664) (lf 3506479) (lf 3506479))) (node (node (lf 270351) (lf 1116985074618007576) (lf 270351) (lf 270351)) (node (lf 129207314800843) (lf 9298140914424935563348) (lf 129207314800843) (lf 129207314800843)) (node (lf 16175194345) (lf 7231952413996934955016) (lf 16175194345) (lf 16175194345)) (lf 3473761))) (node (node (node (lf 1105927) (lf 981891931620196380) (lf 1105927) (lf 1105927)) (node (lf 11745452171) (lf 8855364982673246896156) (lf 11745452171) (lf 11745452171)) (node (lf 14430036119) (lf 105013292957716) (lf 14430036119) (lf 14430036119)) (node (lf 9445854497302812360888) (lf 1098959680723779604) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 13892722831) (lf 981901280086278228) (lf 13892722831) (lf 13892722831)) (node (lf 16577388695) (lf 8855419032465845207080) (lf 16577388695) (lf 16577388695)) (node (lf 106994141370981130044981282) (lf 111057050353712) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3162371) (lf 1044928579018031146) (lf 3162371) (lf 3162371))) (node (node (lf 14429642887) (lf 8855256889685120040976) (lf 14429642887) (lf 14429642887)) (node (lf 1614019) (lf 1008908577555415098) (lf 1614019) (lf 1614019)) (node (lf 1080992019110461608) (lf 630578717843881992) (lf 1080992019110461608) (lf 1080992019110461608)) (node (lf 3350935) (lf 8560199085085080240196) (lf 3350935) (lf 3350935))) (node (node (lf 1237135) (lf 1135007169977434136) (lf 1237135) (lf 1237135)) (node (lf 12322920488879339913230) (lf 9298276029010826690656) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 16846315731) (lf 7453376393276635529224) (lf 16846315731) (lf 16846315731)) (lf 3457393))) (node (node (node (lf 40134926016521) (lf 1135014319756378152) (lf 40134926016521) (lf 40134926016521)) (node (lf 16040452267) (lf 9298275991627431346204) (lf 16040452267) (lf 16040452267)) (node (lf 120410684874907) (lf 1044916484390510612) (lf 120410684874907) (lf 120410684874907)) (node (lf 16846119099) (lf 7231970434992514236436) (lf 16846119099) (lf 16846119099))) (node (node (lf 10035244966473436856328) (lf 1135030264486920288) (lf 10035244966473436856328) (lf 10035244966473436856328)) (node (lf 33539064487963) (lf 7822257252446690033710) (lf 33539064487963) (lf 33539064487963)) (node (lf 7852564549) (lf 891813887665029176) (lf 7852564549) (lf 7852564549)) (node (lf 3490065) (lf 909830483788398640) (lf 3490065) (lf 3490065))) (node (node (lf 6107389979) (lf 8265096187314162008080) (lf 6107389979) (lf 6107389979)) (node (lf 56630687899719) (lf 963886874261880904) (lf 56630687899719) (lf 56630687899719)) (node (lf 15772246187) (lf 7453151213295266594824) (lf 15772246187) (lf 15772246187)) (lf 3260743)) (node (node (lf 15100813469) (lf 1080983764853276696) (lf 15100813469) (lf 15100813469)) (node (lf 1728595) (lf 828737104602660872) (lf 1728595) (lf 1728595)) (node (lf 16443662549) (lf 9002677717688710758412) (lf 16443662549) (lf 16443662549)) (lf 3219847)))) (node (node (node (node (lf 1138821) (lf 954870333050617872) (lf 1138821) (lf 1138821)) (node (lf 15503646855) (lf 7600842270470639566876) (lf 15503646855) (lf 15503646855)) (node (lf 1744981) (lf 105012755988492) (lf 1744981) (lf 1744981)) (node (lf 16577880247) (lf 7748434228663000907788) (lf 16577880247) (lf 16577880247))) (node (node (lf 13624254603) (lf 1135014320695902262) (lf 13624254603) (lf 13624254603)) (node (lf 16308920467) (lf 9150422822457658785832) (lf 16308920467) (lf 16308920467)) (node (lf 6510256157) (lf 111063492804644) (lf 6510256157) (lf 6510256157)) (node (lf 2105567) (lf 111055640854564) (lf 2105567) (lf 2105567))) (node (node (lf 12013756563) (lf 8043483056850111528976) (lf 12013756563) (lf 12013756563)) (node (lf 1548475) (lf 8855401021365870575662) (lf 1548475) (lf 1548475)) (node (lf 1958119) (lf 1004418178778546244) (lf 1958119) (lf 1958119)) (node (lf 3195173) (lf 9002893911361545863218) (lf 3195173) (lf 3195173))) (node (node (lf 86322065875085) (lf 1116978477548142616) (lf 86322065875085) (lf 86322065875085)) (node (lf 1477237857281687620) (lf 8855392031758801862734) (lf 1477237857281687620) (lf 1477237857281687620)) (node (lf 16040911055) (lf 828737101985349640) (lf 16040911055) (lf 16040911055)) (lf 3277139))) (node (node (node (lf 2483134469) (lf 123158389325848) (lf 2483134469) (lf 2483134469)) (node (lf 57728185999369) (lf 8855274910680699322396) (lf 57728185999369) (lf 57728185999369)) (node (lf 14295802005) (lf 909832137485139980) (lf 14295802005) (lf 14295802005)) (node (lf 16712130793) (lf 8560181039900245147660) (lf 16712130793) (lf 16712130793))) (node (node (lf 9731940485) (lf 131948912115779) (lf 9731940485) (lf 9731940485)) (node (lf 134152768077972) (lf 7896161319033439420456) (lf 134152768077972) (lf 134152768077972)) (node (lf 1827031) (lf 909832139498405930) (lf 1827031) (lf 1827031)) (node (lf 8658034785) (lf 909834881834975268) (lf 8658034785) (lf 8658034785))) (node (node (lf 14295474325) (lf 6715398548333900709904) (lf 14295474325) (lf 14295474325)) (node (lf 3825606689) (lf 1135007169977581622) (lf 3825606689) (lf 3825606689)) (node (lf 108807751488355205487820840) (lf 945866978798223434) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (node (lf 3277107) (lf 7305793462074738245692) (lf 3277107) (lf 3277107))) (node (node (lf 778263) (lf 95662343831576) (lf 778263) (lf 778263)) (node (lf 981897982089117834) (lf 9298239993616737894484) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 2105585) (lf 8560117987306438590472) (lf 2105585) (lf 2105585)) (lf 3162467))) (node (node (node (lf 1122439) (lf 1135014318951071772) (lf 1122439) (lf 1122439)) (node (lf 102816082649227) (lf 9150539909450900865052) (lf 102816082649227) (lf 102816082649227)) (node (lf 16711868629) (lf 860290892853379092) (lf 16711868629) (lf 16711868629)) (node (lf 8389615707) (lf 882786895388868628) (lf 8389615707) (lf 8389615707))) (node (node (lf 13892706439) (lf 1135023667417153620) (lf 13892706439) (lf 13892706439)) (node (lf 3825655833) (lf 9150593959243499175976) (lf 3825655833) (lf 3825655833)) (node (lf 1876163) (lf 127556167467056) (lf 1876163) (lf 1876163)) (node (lf 3285391) (lf 8560172049193664806954) (lf 3285391) (lf 3285391))) (node (node (lf 31337759301641) (lf 8855274904083629555728) (lf 31337759301641) (lf 31337759301641)) (node (lf 1613893) (lf 9298113878533520130106) (lf 1613893) (lf 1613893)) (node (lf 1925227) (lf 7305541231908302716936) (lf 1925227) (lf 1925227)) (node (lf 3473729) (lf 9003056050843736145988) (lf 3473729) (lf 3473729))) (node (node (lf 8191210140627507527822) (lf 116553870278680) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 16040714439) (lf 630578720997998600) (lf 16040714439) (lf 16040714439)) (node (lf 2007157) (lf 8560199052099731406856) (lf 2007157) (lf 2007157)) (lf 3178869))) (node (node (node (lf 79791760605869319544422404) (lf 954870335063883822) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 3288719377) (lf 7822203205952626606120) (lf 3288719377) (lf 3288719377)) (node (lf 999919527894007962) (lf 6375735332) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 14020102025499227619388) (lf 7305793440084505690132) (lf 14020102025499227619388) (lf 14020102025499227619388))) (node (node (lf 88520417976457) (lf 702640708586242064) (lf 88520417976457) (lf 88520417976457)) (node (lf 11585104750433446215706) (lf 9297996778346138517550) (lf 11585104750433446215706) (lf 11585104750433446215706)) (node (lf 16443580645) (lf 1044940129259290680) (lf 16443580645) (lf 16443580645)) (node (lf 3277077) (lf 1044942872669356080) (lf 3277077) (lf 3277077))) (node (node (lf 14698127515) (lf 8265105194513416765456) (lf 14698127515) (lf 14698127515)) (node (lf 98530627489893313900199942) (lf 1117009263874179144) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 16980517093) (lf 765686706262540296) (lf 16980517093) (lf 16980517093)) (lf 3424585)) (node (node (lf 352291) (lf 1135030259721961496) (lf 352291) (lf 352291)) (node (lf 102158438020456222141603906) (lf 1004410478170505224) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 16712114405) (lf 882782497342259212) (lf 16712114405) (lf 16712114405)) (lf 3383707)))) (node (node (node (node (lf 1204359) (lf 1080971122617221136) (lf 1204359) (lf 1204359)) (node (lf 126456052383878) (lf 8855220867485170778140) (lf 126456052383878) (lf 126456052383878)) (node (lf 64327135158341) (lf 765688908842614796) (lf 64327135158341) (lf 64327135158341)) (node (lf 9150697582724241866934) (lf 7305739392490930634764) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 13624369291) (lf 963877535123947578) (lf 13624369291) (lf 13624369291)) (node (lf 12416606357) (lf 963862685005971496) (lf 12416606357) (lf 12416606357)) (node (lf 1024085) (lf 115455096930340) (lf 1024085) (lf 1024085)) (node (lf 2056383) (lf 945853783786012708) (lf 2056383) (lf 2056383))) (node (node (lf 1220629) (lf 9297861653864642740240) (lf 1220629) (lf 1220629)) (node (lf 16980091067) (lf 8855446057362144362542) (lf 16980091067) (lf 16980091067)) (node (lf 1908841) (lf 1098986074036666436) (lf 1908841) (lf 1908841)) (node (lf 3326245) (lf 8560136028093227171896) (lf 3326245) (lf 3326245))) (node (node (lf 103914386137229) (lf 837761893560287256) (lf 103914386137229) (lf 103914386137229)) (node (lf 1663051) (lf 9298122896727891165262) (lf 1663051) (lf 1663051)) (node (lf 1974385) (lf 909801896485978120) (lf 1974385) (lf 1974385)) (lf 3424599))) (node (node (node (lf 4630814725) (lf 878294296783290396) (lf 4630814725) (lf 4630814725)) (node (lf 15637749897) (lf 963856087936204828) (lf 15637749897) (lf 15637749897)) (node (lf 1761367) (lf 1004418175020449804) (lf 1761367) (lf 1761367)) (node (lf 17249018101) (lf 9003056020057410568204) (lf 17249018101) (lf 17249018101))) (node (node (lf 1171471) (lf 954876383787122766) (lf 1171471) (lf 1171471)) (node (lf 1396180759429439538) (lf 9150539916047970631720) (lf 1396180759429439538) (lf 1396180759429439538)) (node (lf 2105569) (lf 122607894986800) (lf 2105569) (lf 2105569)) (node (lf 1056865) (lf 1044943972181000228) (lf 1056865) (lf 1056865))) (node (node (lf 3691192343) (lf 7895990169053459496976) (lf 3691192343) (lf 3691192343)) (node (lf 1441222253529727008) (lf 8855401025763917086774) (lf 1441222253529727008) (lf 1441222253529727008)) (node (lf 108807751488355205353373736) (lf 1098989367538212938) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (node (lf 3424567) (lf 8560181066288524214332) (lf 3424567) (lf 3424567))) (node (node (lf 1319063) (lf 1080959575597105176) (lf 1319063) (lf 1319063)) (node (lf 614469) (lf 9150666042126304673878) (lf 614469) (lf 614469)) (node (lf 8255332435) (lf 7748479262460251439112) (lf 8255332435) (lf 8255332435)) (lf 3178857))) (node (node (node (lf 1237127) (lf 107213658587176) (lf 1237127) (lf 1237127)) (node (lf 1400973) (lf 8855419025868775440412) (lf 1400973) (lf 1400973)) (node (lf 15034138836) (lf 891817739512496148) (lf 15034138836) (lf 15034138836)) (node (lf 16980599027) (lf 1098959680723877908) (lf 16980599027) (lf 16980599027))) (node (node (lf 26939175854093) (lf 1117010368419266646) (lf 26939175854093) (lf 26939175854093)) (node (lf 8120639529) (lf 9298275998224501112872) (lf 8120639529) (lf 8120639529)) (node (lf 1990891) (lf 882810542271004722) (lf 1990891) (lf 1990891)) (node (lf 3260681) (lf 945853783786012720) (lf 3260681) (lf 3260681))) (node (node (lf 10330320810210796666888) (lf 981863889644355600) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 97926681115941660810297348) (lf 9298239979323086733370) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1958123) (lf 9002641686692668473352) (lf 1958123) (lf 1958123)) (node (lf 3178821) (lf 9002956972751445442630) (lf 3178821) (lf 3178821))) (node (node (lf 6509830173) (lf 138546787188760) (lf 6509830173) (lf 6509830173)) (node (lf 15101190289) (lf 105012487553032) (lf 15101190289) (lf 15101190289)) (node (lf 13724936103172250681428) (lf 9003056017858387312648) (lf 13724936103172250681428) (lf 13724936103172250681428)) (lf 3342709))) (node (node (node (lf 79174032212100) (lf 1080971124630487086) (lf 79174032212100) (lf 79174032212100)) (node (lf 7583703081) (lf 9150368779262130241576) (lf 7583703081) (lf 7583703081)) (node (lf 6510305365) (lf 122607492284452) (lf 6510305365) (lf 6510305365)) (node (lf 17249050813) (lf 8560181044298291658772) (lf 17249050813) (lf 17249050813))) (node (node (lf 720655664502898824) (lf 79169669234704) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 138001260109979) (lf 1008901980485648430) (lf 138001260109979) (lf 138001260109979)) (node (lf 16443547845) (lf 882808887433527356) (lf 16443547845) (lf 16443547845)) (node (lf 3424537) (lf 1044943972181000240) (lf 3424537) (lf 3424537))) (node (node (lf 14698111115) (lf 9298167898639304491024) (lf 14698111115) (lf 14698111115)) (node (lf 127008023109831) (lf 1080981565829988424) (lf 127008023109831) (lf 127008023109831)) (node (lf 138554573144292) (lf 882780298319003656) (lf 138554573144292) (lf 138554573144292)) (lf 3195211)) (node (node (lf 10773348921001831055364) (lf 6420223628153316507676) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 102158438020456222074355730) (lf 909832137216704520) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 16980549845) (lf 1098955282677268492) (lf 16980549845) (lf 16980549845)) (lf 107214597963811))))) (node (node (node (node (node (lf 155653) (lf 878287698908119056) (lf 155653) (lf 155653)) (node (lf 15503581353) (lf 7895963154052764991516) (lf 15503581353) (lf 15503581353)) (node (lf 120410819158163) (lf 1044940126038065160) (lf 120410819158163) (lf 120410819158163)) (node (lf 7986896983) (lf 846753699786522636) (lf 7986896983) (lf 7986896983))) (node (node (lf 2885787659) (lf 927848737836482614) (lf 2885787659) (lf 2885787659)) (node (lf 11289920813158002606098) (lf 8855256902879259574312) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 8389353557) (lf 122608163455012) (lf 8389353557) (lf 8389353557)) (node (lf 1007735) (lf 9003056024455457079316) (lf 1007735) (lf 1007735))) (node (node (lf 5570453523) (lf 1134986279256260624) (lf 5570453523) (lf 5570453523)) (node (lf 9224227824150619963546) (lf 9298086850338686091310) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 7449927751) (lf 891820484734795844) (lf 7449927751) (lf 7449927751)) (node (lf 3440925) (lf 1099005860212703280) (lf 3440925) (lf 3440925))) (node (node (lf 4093878299) (lf 783712100156669976) (lf 4093878299) (lf 4093878299)) (node (lf 1035941177349128326) (lf 1135030259721961544) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 7449731119) (lf 1098953083654012936) (lf 7449731119) (lf 7449731119)) (lf 3359055))) (node (node (node (lf 873778601320824964) (lf 107214061027352) (lf 873778601320824964) (lf 873778601320824964)) (node (lf 57727649128485) (lf 8264961085922410414108) (lf 57727649128485) (lf 57727649128485)) (node (lf 7852433429) (lf 846753702135431180) (lf 7852433429) (lf 7852433429)) (node (lf 13872528070710259515448) (lf 7231970430594467725324) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 1946263563) (lf 1135014320964337722) (lf 1946263563) (lf 1946263563)) (node (lf 12685090965) (lf 1134999473396187176) (lf 12685090965) (lf 12685090965)) (node (lf 1826911) (lf 134148203995172) (lf 1826911) (lf 1826911)) (node (lf 1958079) (lf 945857082320945188) (lf 1958079) (lf 1958079))) (node (node (lf 10182981046450943836164) (lf 7822176171160722800656) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 16980091037) (lf 9298276001523035996206) (lf 16980091037) (lf 16980091037)) (node (lf 57731273269289) (lf 945864779774967878) (lf 57731273269289) (lf 57731273269289)) (node (lf 3326251) (lf 8560172056890246201400) (lf 3326251) (lf 3326251))) (node (node (lf 846763051944411276) (lf 981877083783626776) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 58829174300683) (lf 8855401042256591503444) (lf 58829174300683) (lf 58829174300683)) (node (lf 1657395039200722992) (lf 7748434226463977652232) (lf 1657395039200722992) (lf 1657395039200722992)) (lf 3318163))) (node (node (node (lf 13221601413) (lf 927848736091652124) (lf 13221601413) (lf 13221601413)) (node (lf 10994736874783047434250) (lf 1134992876326420508) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 16577650899) (lf 1098955282677751820) (lf 16577650899) (lf 16577650899)) (node (lf 141303956185273) (lf 891794094777729044) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 9731956875) (lf 1117005970372755534) (lf 9731956875) (lf 9731956875)) (node (lf 16577405111) (lf 9150548923247225389096) (lf 16577405111) (lf 16577405111)) (node (lf 876647) (lf 108864469516336) (lf 876647) (lf 876647)) (node (lf 17249018081) (lf 1099005860212703268) (lf 17249018081) (lf 17249018081))) (node (node (lf 12282159251) (lf 9297942718657935556624) (lf 12282159251) (lf 12282159251)) (node (lf 581699) (lf 9298239977124063477814) (lf 581699) (lf 581699)) (node (lf 136904835899561) (lf 5460866824533992112136) (lf 136904835899561) (lf 136904835899561)) (node (lf 3440955) (lf 8560181070686570725444) (lf 3440955) (lf 3440955))) (node (node (lf 1269903) (lf 963870381587218456) (lf 1269903) (lf 1269903)) (node (lf 1695823) (lf 9150666044325327929434) (lf 1695823) (lf 1695823)) (node (lf 16443662515) (lf 7748515291257270468616) (lf 16443662515) (lf 16443662515)) (lf 3285391))) (node (node (node (lf 13745036271621) (lf 1008913530189774888) (lf 13745036271621) (lf 13745036271621)) (node (lf 1360113478899417102) (lf 9298167905236374257692) (lf 1360113478899417102) (lf 1360113478899417102)) (node (lf 1794139) (lf 945860935041040404) (lf 1794139) (lf 1794139)) (node (lf 16846315707) (lf 7748461254658811691028) (lf 16846315707) (lf 16846315707))) (node (node (lf 10035244958226898321416) (lf 1135026965952036954) (lf 10035244958226898321416) (lf 10035244958226898321416)) (node (lf 136351858475176) (lf 9150404811357684154414) (lf 136351858475176) (lf 136351858475176)) (node (lf 7852597349) (lf 882810542673657912) (lf 7852597349) (lf 7852597349)) (node (lf 3293453) (lf 1044936275599491120) (lf 3293453) (lf 3293453))) (node (node (lf 1269787) (lf 9150512881256066826256) (lf 1269787) (lf 1269787)) (node (lf 1026937276495052932) (lf 1008919572671742024) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 16040943787) (lf 6936642379230459625480) (lf 16040943787) (lf 16040943787)) (lf 3162439)) (node (node (lf 6509830161) (lf 1135023662652096536) (lf 6509830161) (lf 6509830161)) (node (lf 16107815056) (lf 860285394489851912) (lf 16107815056) (lf 16107815056)) (node (lf 16712114419) (lf 7231790286609372577804) (lf 16712114419) (lf 16712114419)) (lf 3506553)))) (node (node (node (node (lf 155659) (lf 878304191582781456) (lf 155659) (lf 155659)) (node (lf 12282355847) (lf 9150341751067296202780) (lf 12282355847) (lf 12282355847)) (node (lf 8929188018558074372242) (lf 860268902083624972) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 16712130775) (lf 945832893065068556) (lf 16712130775) (lf 16712130775))) (node (node (lf 9597722763) (lf 1008913531129298998) (lf 9597722763) (lf 9597722763)) (node (lf 16308953267) (lf 7896044225443127574568) (lf 16308953267) (lf 16308953267)) (node (lf 8389353501) (lf 108864469516324) (lf 8389353501) (lf 8389353501)) (node (lf 2105595) (lf 103358119936036) (lf 2105595) (lf 2105595))) (node (node (lf 14161191059) (lf 6862891436130552741904) (lf 14161191059) (lf 14161191059)) (node (lf 68723570860061) (lf 9150539919346505515054) (lf 68723570860061) (lf 68723570860061)) (node (lf 15638257863) (lf 1004413780731969604) (lf 15638257863) (lf 15638257863)) (node (lf 3490079) (lf 7453367409167124955186) (lf 3490079) (lf 3490079))) (node (node (lf 4093878293) (lf 954848888546885656) (lf 4093878293) (lf 4093878293)) (node (lf 40136939708425) (lf 7896161339924160348238) (lf 40136939708425) (lf 40136939708425)) (node (lf 16175194287) (lf 7453250292487068925960) (lf 16175194287) (lf 16175194287)) (lf 3539279))) (node (node (node (lf 2483101701) (lf 116561319460888) (lf 2483101701) (lf 2483101701)) (node (lf 31339370061833) (lf 837755297430192156) (lf 31339370061833) (lf 31339370061833)) (node (lf 14295916693) (lf 891817738975625228) (lf 14295916693) (lf 14295916693)) (node (lf 136905775554793) (lf 7305793435686459179020) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 9731940491) (lf 119859854393416) (lf 9731940491) (lf 9731940491)) (node (lf 103366442500244) (lf 8265069178910537269288) (lf 103366442500244) (lf 103366442500244)) (node (lf 778319) (lf 1004410480452206634) (lf 778319) (lf 778319)) (node (lf 8658067569) (lf 909830483788398628) (lf 8658067569) (lf 8658067569))) (node (node (lf 14295408787) (lf 8855193839290336739344) (lf 14295408787) (lf 14295408787)) (node (lf 4094107697) (lf 1008906378532159542) (lf 4094107697) (lf 4094107697)) (node (lf 66528037642281) (lf 1098987173548294214) (lf 66528037642281) (lf 66528037642281)) (node (lf 3244337) (lf 8560181064089500958776) (lf 3244337) (lf 3244337))) (node (node (lf 221207) (lf 1134999473395925016) (lf 221207) (lf 221207)) (node (lf 120410416439435) (lf 8855446078252865290324) (lf 120410416439435) (lf 120410416439435)) (node (lf 1974511) (lf 7305739390291907379208) (lf 1974511) (lf 1974511)) (lf 3490145))) (node (node (node (lf 4764803079) (lf 1008913529384468508) (lf 4764803079) (lf 4764803079)) (node (lf 15772016811) (lf 8043735265026314502172) (lf 15772016811) (lf 15772016811)) (node (lf 16577650839) (lf 81370236190740) (lf 16577650839) (lf 16577650839)) (node (lf 2056315) (lf 6936741465019331723284) (lf 2056315) (lf 2056315))) (node (node (lf 11745222795) (lf 1008922877850550356) (lf 11745222795) (lf 11745222795)) (node (lf 9076653869361651925142) (lf 9150566937645734903848) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1892581) (lf 122609103093808) (lf 1892581) (lf 1892581)) (node (lf 3187075) (lf 7231952432688632627242) (lf 3187075) (lf 3187075))) (node (node (lf 14429905047) (lf 9150404794865009737744) (lf 14429905047) (lf 14429905047)) (node (lf 1630403) (lf 1080966172667084858) (lf 1630403) (lf 1630403)) (node (lf 1117020816129425576) (lf 6789032397843495747592) (lf 1117020816129425576) (lf 1117020816129425576)) (node (lf 3375425) (lf 9002920942854914785348) (lf 3375425) (lf 3375425))) (node (node (lf 1826967) (lf 1080966172666970136) (lf 1826967) (lf 1826967)) (node (lf 13893198023) (lf 9298276037806919712880) (lf 13893198023) (lf 13893198023)) (node (lf 16846315699) (lf 7748524298456525225992) (lf 16846315699) (lf 16846315699)) (lf 3482023))) (node (node (node (lf 40134926082057) (lf 878301994572759086) (lf 40134926082057) (lf 40134926082057)) (node (lf 16040452239) (lf 6715398561528040243240) (lf 16040452239) (lf 16040452239)) (node (lf 138003407855771) (lf 1098983322371915796) (lf 138003407855771) (lf 138003407855771)) (node (lf 9298289549712696230074) (lf 7305757411287486660628) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 79724190736521) (lf 1117024662070427760) (lf 79724190736521) (lf 79724190736521)) (node (lf 33539064422427) (lf 8264979110216524578862) (lf 33539064422427) (lf 33539064422427)) (node (lf 7852564517) (lf 1004411580903374904) (lf 7852564517) (lf 7852564517)) (node (lf 3522833) (lf 891820483057057840) (lf 3522833) (lf 3522833))) (node (node (lf 10537361555) (lf 8855391997673941401616) (lf 10537361555) (lf 10537361555)) (node (lf 47833655336967) (lf 981901273039798344) (lf 47833655336967) (lf 47833655336967)) (node (lf 16980517099) (lf 7748299118475156291592) (lf 16980517099) (lf 16980517099)) (lf 3293511)) (node (node (lf 15100813457) (lf 1117012562409111576) (lf 15100813457) (lf 15100813457)) (node (lf 50033618231379) (lf 860290892048072712) (lf 50033618231379) (lf 50033618231379)) (node (lf 139104933028069) (lf 76969035464716) (lf 139104933028069) (lf 139104933028069)) (lf 3391869)))) (node (node (node (node (lf 1204357) (lf 963877532305375248) (lf 1204357) (lf 1204357)) (node (lf 100067236446342) (lf 7822203199355556839452) (lf 100067236446342) (lf 100067236446342)) (node (lf 5704933445) (lf 76972189581324) (lf 5704933445) (lf 5704933445)) (node (lf 16577781975) (lf 8560090967907697573900) (lf 16577781975) (lf 16577781975))) (node (node (lf 11476787339) (lf 107214866546746) (lf 11476787339) (lf 11476787339)) (node (lf 133602945163411) (lf 9297996775047603634216) (lf 133602945163411) (lf 133602945163411)) (node (lf 1024097) (lf 111057050353700) (lf 1024097) (lf 1024097)) (node (lf 2105535) (lf 115454224236580) (lf 2105535) (lf 2105535))) (node (node (lf 14161240211) (lf 8264843985735028801552) (lf 14161240211) (lf 14161240211)) (node (lf 12685107357) (lf 8265123225404600696878) (lf 12685107357) (lf 12685107357)) (node (lf 16577781959) (lf 1044942878508122180) (lf 16577781959) (lf 16577781959)) (node (lf 3227941) (lf 7231970454783723536440) (lf 3227941) (lf 3227941))) (node (node (lf 103914386186389) (lf 1134992876326060056) (lf 103914386186389) (lf 103914386186389)) (node (lf 1477220814650114056) (lf 9150539936938691559502) (lf 1477220814650114056) (lf 1477220814650114056)) (node (lf 16040911023) (lf 846751500763267080) (lf 16040911023) (lf 16040911023)) (lf 3293523))) (node (node (node (lf 4630618117) (lf 131954482479128) (lf 4630618117) (lf 4630618117)) (node (lf 10920940896786848227336) (lf 9150422815860589019164) (lf 10920940896786848227336) (lf 10920940896786848227336)) (node (lf 16443416725) (lf 909804096918732812) (lf 16443416725) (lf 16443416725)) (node (lf 136905775456441) (lf 8560199054298754662412) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 10537279629) (lf 131954482479176) (lf 10537279629) (lf 10537279629)) (node (lf 134153036513428) (lf 8043735271623384268840) (lf 134153036513428) (lf 134153036513428)) (node (lf 1827023) (lf 945849386612178986) (lf 1827023) (lf 1827023)) (node (lf 1056889) (lf 945863679390810148) (lf 1056889) (lf 1056889))) (node (node (lf 14295408773) (lf 6862972500923845558288) (lf 14295408773) (lf 14295408773)) (node (lf 8657510449) (lf 8855392018564662329398) (lf 8657510449) (lf 8657510449)) (node (lf 108807456308923179341512744) (lf 1044946177043005514) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3309875) (lf 7453367414664683094076) (lf 3309875) (lf 3309875))) (node (node (lf 778255) (lf 954858784151683096) (lf 778255) (lf 778255)) (node (lf 1053955576127045770) (lf 9298276022413756923988) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 1990771) (lf 9002839845076273135624) (lf 1990771) (lf 1990771)) (lf 3195235))) (node (node (node (lf 13355786375) (lf 878297596123529256) (lf 13355786375) (lf 13355786375)) (node (lf 1053944579064422538) (lf 9298113862040845713436) (lf 1053944579064422538) (lf 1053944579064422538)) (node (lf 16711950551) (lf 882810540257738772) (lf 16711950551) (lf 16711950551)) (node (lf 8389615675) (lf 891794094777827348) (lf 8389615675) (lf 8389615675))) (node (node (lf 13892968591) (lf 981902379597906006) (lf 13892968591) (lf 13892968591)) (node (lf 8120639543) (lf 9298167911833444024360) (lf 8120639543) (lf 8120639543)) (node (lf 1925351) (lf 127550328922160) (lf 1925351) (lf 1925351)) (node (lf 3293443) (lf 9002893906963499352106) (lf 3293443) (lf 3293443))) (node (node (lf 31337759285257) (lf 9297996761853464100880) (lf 31337759285257) (lf 31337759285257)) (node (lf 5704851525) (lf 8855446063959214129210) (lf 5704851525) (lf 5704851525)) (node (lf 7449960523) (lf 7453115184498247565320) (lf 7449960523) (lf 7449960523)) (node (lf 3506497) (lf 7748542346939895201862) (lf 3506497) (lf 3506497))) (node (node (lf 2214830105) (lf 123151745351704) (lf 2214830105) (lf 2214830105)) (node (lf 13893165199) (lf 1004379691844468744) (lf 13893165199) (lf 13893165199)) (node (lf 68727597867123) (lf 9002920909869565952008) (lf 68727597867123) (lf 68727597867123)) (lf 3195253))) (node (node (node (lf 92918464454791) (lf 963877534318641198) (lf 92918464454791) (lf 92918464454791)) (node (lf 7583703087) (lf 7895990182247599030312) (lf 7583703087) (lf 7583703087)) (node (lf 1126021967331868826) (lf 14965669924) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 16980599029) (lf 7748515297854340235284) (lf 16980599029) (lf 16980599029))) (node (node (lf 9731940489) (lf 756683904919994384) (lf 9731940489) (lf 9731940489)) (node (lf 138001394393243) (lf 954858784151896110) (lf 138001394393243) (lf 138001394393243)) (node (lf 15638241477) (lf 1044936275599810616) (lf 15638241477) (lf 15638241477)) (node (lf 3293461) (lf 1098986069003108400) (lf 3293461) (lf 3293461))) (node (node (lf 12550627475) (lf 8855401004873196158992) (lf 12550627475) (lf 12550627475)) (node (lf 98531217785703672605851654) (lf 1135023662652096584) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1974501) (lf 74770012209160) (lf 1974501) (lf 1974501)) (lf 3457353)) (node (node (lf 417827) (lf 1117024657037197336) (lf 417827) (lf 417827)) (node (lf 102157552558725185994768402) (lf 891817738707189768) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 16712114389) (lf 909804095509135372) (lf 16712114389) (lf 16712114389)) (lf 3441023)))) (node (node (node (node (lf 1597575) (lf 1116999919636250640) (lf 1597575) (lf 1597575)) (node (lf 126456052433030) (lf 9150368772665060474908) (lf 126456052433030) (lf 126456052433030)) (node (lf 46734814781461) (lf 76972189679628) (lf 46734814781461) (lf 46734814781461)) (node (lf 2039929) (lf 7453313345080875483148) (lf 2039929) (lf 2039929))) (node (node (lf 13624500363) (lf 981891933633462330) (lf 13624500363) (lf 13624500363)) (node (lf 16443187379) (lf 981877083783888936) (lf 16443187379) (lf 16443187379)) (node (lf 696349) (lf 122609640030244) (lf 696349) (lf 696349)) (node (lf 2023663) (lf 846777889042399268) (lf 2023663) (lf 2023663))) (node (node (lf 46731190542357) (lf 6420223621556246741008) (lf 46731190542357) (lf 46731190542357)) (node (lf 139100906021021) (lf 9150593962542034059310) (lf 139100906021021) (lf 139100906021021)) (node (lf 66528037642343) (lf 1098986069003329604) (lf 66528037642343) (lf 66528037642343)) (node (lf 3424553) (lf 9002857885863061717048) (lf 3424553) (lf 3424553))) (node (node (lf 6936696433977169445004) (lf 92363808899096) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 6107553867) (lf 8265123242996786741326) (lf 6107553867) (lf 6107553867)) (node (lf 62129856913457) (lf 945830694041813000) (lf 62129856913457) (lf 62129856913457)) (lf 3490135))) (node (node (node (lf 9463472261) (lf 878297595318222876) (lf 9463472261) (lf 9463472261)) (node (lf 127555698237576) (lf 981870486714122268) (lf 127555698237576) (lf 127555698237576)) (node (lf 12617996332616565440534) (lf 1044940126306500620) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 141303956283577) (lf 81367081975828) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 3154255887) (lf 963883583041880142) (lf 3154255887) (lf 3154255887)) (node (lf 11437512781245968695318) (lf 9298113868637915480104) (lf 11437512781245968695318) (lf 11437512781245968695318)) (node (lf 1843361) (lf 122608163455024) (lf 1843361) (lf 1843361)) (node (lf 17249050873) (lf 945866977925742628) (lf 17249050873) (lf 17249050873))) (node (node (lf 5838675991) (lf 8043564121643404345360) (lf 5838675991) (lf 5838675991)) (node (lf 1441222253529661472) (lf 8855446061760190873654) (lf 1441222253529661472) (lf 1441222253529661472)) (node (lf 136905372803303) (lf 1044950569250971730) (lf 136905372803303) (lf 136905372803303)) (node (lf 3506487) (lf 8560235109484052758588) (lf 3506487) (lf 3506487))) (node (node (lf 1319055) (lf 1116988373152940056) (lf 1319055) (lf 1319055)) (node (lf 5033730061) (lf 9298239994716249522262) (lf 5033730061) (lf 5033730061)) (node (lf 7718199347) (lf 8560136001704948105224) (lf 7718199347) (lf 7718199347)) (lf 3211625))) (node (node (node (lf 13355901063) (lf 927848736896958504) (lf 13355901063) (lf 13355901063)) (node (lf 1548429) (lf 9150566931048665137180) (lf 1548429) (lf 1548429)) (node (lf 136354475983060) (lf 891794096455729172) (lf 136354475983060) (lf 136354475983060)) (node (lf 16980599019) (lf 6936804515414115024916) (lf 16980599019) (lf 16980599019))) (node (node (lf 26939175854089) (lf 1135024766928781398) (lf 26939175854089) (lf 26939175854089)) (node (lf 8120639513) (lf 819750794525327406) (lf 8120639513) (lf 8120639513)) (node (lf 1925315) (lf 882803389875388466) (lf 1925315) (lf 1925315)) (node (lf 3293449) (lf 846777889042399280) (lf 3293449) (lf 3293449))) (node (node (lf 10330428900450345598996) (lf 1008885487811231760) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 125358554259650) (lf 9298276008120105762874) (lf 125358554259650) (lf 125358554259650)) (node (lf 2056427) (lf 666607514057605128) (lf 2056427) (lf 2056427)) (node (lf 3195205) (lf 9003056051943247773766) (lf 3195205) (lf 3195205))) (node (node (lf 2214797329) (lf 1008919572671741976) (lf 2214797329) (lf 2214797329)) (node (lf 16174932113) (lf 74773166325768) (lf 16174932113) (lf 16174932113)) (node (lf 13724918087124272316500) (lf 666609713080860684) (lf 13724918087124272316500) (lf 13724918087124272316500)) (lf 3252619))) (node (node (node (lf 92368171745412) (lf 1116999921649516590) (lf 92368171745412) (lf 92368171745412)) (node (lf 62125695639569) (lf 9297942731852075089960) (lf 62125695639569) (lf 62125695639569)) (node (lf 794715) (lf 105015708942372) (lf 794715) (lf 794715)) (node (lf 16980549821) (lf 9002902902068126203924) (lf 16980549821) (lf 16980549821))) (node (node (lf 1204243) (lf 954842291477086224) (lf 1204243) (lf 1204243)) (node (lf 138001260044443) (lf 1080959575597318190) (lf 138001260044443) (lf 138001260044443)) (node (lf 1892455) (lf 891817742196850748) (lf 1892455) (lf 1892455)) (node (lf 3473689) (lf 1098987168514752560) (lf 3473689) (lf 3473689))) (node (node (lf 14698373275) (lf 9150666003643397701648) (lf 14698373275) (lf 14698373275)) (node (lf 118211393151111) (lf 1008926169741606984) (lf 118211393151111) (lf 118211393151111)) (node (lf 1957999) (lf 891787497707962376) (lf 1957999) (lf 1957999)) (lf 3244363)) (node (node (lf 10773348921001831055364) (lf 6862945485923151052828) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 120410953392339) (lf 909801897895477256) (lf 120410953392339) (lf 120410953392339)) (node (lf 16443547861) (lf 765688905688498188) (lf 16443547861) (lf 16443547861)) (lf 13086818339))))) (node (node (node (node (node (lf 286725) (lf 878294295977984016) (lf 286725) (lf 286725)) (node (lf 12282306695) (lf 8043537106642709839900) (lf 12282306695) (lf 12282306695)) (node (lf 120410953375891) (lf 1044909887320743944) (lf 120410953375891) (lf 120410953375891)) (node (lf 7986667575) (lf 882782497342357516) (lf 7986667575) (lf 7986667575))) (node (node (lf 5033271307) (lf 954870335600754742) (lf 5033271307) (lf 5033271307)) (node (lf 11289920815357025861650) (lf 9150404808059149271080) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 6107602973) (lf 107764957872164) (lf 6107602973) (lf 6107602973)) (node (lf 1007727) (lf 93461709930532) (lf 1007727) (lf 1007727))) (node (node (lf 10134659219) (lf 6198808649475800924176) (lf 10134659219) (lf 10134659219)) (node (lf 1548349) (lf 7896161322331974303790) (lf 1548349) (lf 1548349)) (node (lf 7986798663) (lf 1004411581708681284) (lf 7986798663) (lf 7986798663)) (node (lf 3359007) (lf 7231952437086679138354) (lf 3359007) (lf 3359007))) (node (node (lf 18143888187405) (lf 819740897712504856) (lf 18143888187405) (lf 18143888187405)) (node (lf 1035945575395639430) (lf 1117024657037197384) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 16175194347) (lf 765686706665242632) (lf 16175194347) (lf 16175194347)) (lf 3440975))) (node (node (node (lf 1089541) (lf 107214597963800) (lf 1089541) (lf 1089541)) (node (lf 31338833158153) (lf 8855256896282189807644) (lf 31338833158153) (lf 31338833158153)) (node (lf 64327135043605) (lf 882810539720867852) (lf 64327135043605) (lf 64327135043605)) (node (lf 13872496543863466164280) (lf 7748479264659274694668) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 1946296333) (lf 113262784528456) (lf 1946296333) (lf 1946296333)) (node (lf 16443220153) (lf 7822347321140702724136) (lf 16443220153) (lf 16443220153)) (node (lf 794719) (lf 93464864096298) (lf 794719) (lf 794719)) (node (lf 9445859000902036996286) (lf 1044936275599491108) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 10182981046451145187332) (lf 7895963147455695224848) (lf 10182981046451145187332) (lf 10182981046451145187332)) (node (lf 1564859) (lf 8264979114614571089974) (lf 1564859) (lf 1564859)) (node (lf 62129454227529) (lf 1004418178912763974) (lf 62129454227529) (lf 62129454227529)) (node (lf 3359023) (lf 9002893914660080746552) (lf 3359023) (lf 3359023))) (node (node (lf 846764701413179532) (lf 1008898681950502936) (lf 846764701413179532) (lf 846764701413179532)) (node (lf 58829979607051) (lf 8265123246295321624660) (lf 58829979607051) (lf 58829979607051)) (node (lf 13577380161132323209264) (lf 9002812823478508863496) (lf 13577380161132323209264) (lf 13577380161132323209264)) (lf 3375457))) (node (node (node (lf 13221666949) (lf 954870333855924252) (lf 13221666949) (lf 13221666949)) (node (lf 10994736881380117200906) (lf 7896134290838605381660) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 14430134423) (lf 105013292859412) (lf 14430134423) (lf 14430134423)) (node (lf 17249018041) (lf 909808493555646484) (lf 17249018041) (lf 17249018041))) (node (node (lf 9731956871) (lf 1135020368882270286) (lf 9731956871) (lf 9731956871)) (node (lf 12282388631) (lf 9298122875837170237480) (lf 12282388631) (lf 12282388631)) (node (lf 942183) (lf 108858027065392) (lf 942183) (lf 942183)) (node (lf 17248952545) (lf 882798990016774186) (lf 17248952545) (lf 17248952545))) (node (node (lf 14429642899) (lf 819734301850910736) (lf 14429642899) (lf 14429642899)) (node (lf 614467) (lf 9298276005921082507318) (lf 614467) (lf 614467)) (node (lf 136905372803241) (lf 630578717038575624) (lf 136905372803241) (lf 136905372803241)) (node (lf 3506491) (lf 9002902928456405270596) (lf 3506491) (lf 3506491))) (node (node (lf 1564827) (lf 1008906378532012056) (lf 1564827) (lf 1564827)) (node (lf 61028197523471) (lf 9150666047623862812768) (lf 61028197523471) (lf 61028197523471)) (node (lf 16577880275) (lf 8560172030501967134728) (lf 16577880275) (lf 16577880275)) (lf 3375473))) (node (node (node (lf 22541666230281) (lf 1080971124227833896) (lf 22541666230281) (lf 22541666230281)) (node (lf 1360147563827027982) (lf 9150666010240467468316) (lf 1360147563827027982) (lf 1360147563827027982)) (node (lf 6107586635) (lf 945837291984273428) (lf 6107586635) (lf 6107586635)) (node (lf 16846250203) (lf 8560117993903508357140) (lf 16846250203) (lf 16846250203))) (node (node (lf 10035244966473436872716) (lf 1080987068958376032) (lf 10035244966473436872716) (lf 10035244966473436872716)) (node (lf 1531963) (lf 9297978763947629002798) (lf 1531963) (lf 1531963)) (node (lf 7047258181) (lf 882806688410271800) (lf 7047258181) (lf 7047258181)) (node (lf 3375377) (lf 1098979471933243440) (lf 3375377) (lf 3375377))) (node (node (lf 3959660571) (lf 7896161305839299887120) (lf 3959660571) (lf 3959660571)) (node (lf 1630279) (lf 1080977167783411784) (lf 1630279) (lf 1630279)) (node (lf 16846250187) (lf 7231790284410349322248) (lf 16846250187) (lf 16846250187)) (lf 3211591)) (node (node (lf 794657) (lf 1008923970718318616) (lf 794657) (lf 794657)) (node (lf 131956429406352) (lf 801715506838388744) (lf 131956429406352) (lf 131956429406352)) (node (lf 139104664576213) (lf 7748299120674179547148) (lf 139104664576213) (lf 139104664576213)) (lf 3539321)))) (node (node (node (node (lf 77978150488493595035746308) (lf 107212047974416) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 15503646895) (lf 9297915703657241051164) (lf 15503646895) (lf 15503646895)) (node (lf 8929206032956583854226) (lf 666609717040283660) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 16712130743) (lf 1044912086343614476) (lf 16712130743) (lf 16712130743))) (node (node (lf 10403029131) (lf 1080971125167358006) (lf 10403029131) (lf 10403029131)) (node (lf 12550824083) (lf 8264979106917989695528) (lf 12550824083) (lf 12550824083)) (node (lf 794709) (lf 108858027065380) (lf 794709) (lf 794709)) (node (lf 2105591) (lf 107756703318052) (lf 2105591) (lf 2105591))) (node (node (lf 12013723795) (lf 702640711539064848) (lf 12013723795) (lf 12013723795)) (node (lf 8389107741) (lf 9298113871936450363438) (lf 8389107741) (lf 8389107741)) (node (lf 1908967) (lf 945863686705791044) (lf 1908967) (lf 1908967)) (node (lf 3522847) (lf 7748515314347014651954) (lf 3522847) (lf 3522847))) (node (node (lf 4093878285) (lf 1008892084880637976) (lf 4093878285) (lf 4093878285)) (node (lf 57729259986953) (lf 8043735292514105196622) (lf 57729259986953) (lf 57729259986953)) (node (lf 16040943823) (lf 8560054936911655288840) (lf 16040943823) (lf 16040943823)) (lf 3162451))) (node (node (node (lf 4630585349) (lf 117660831105048) (lf 4630585349) (lf 4630585349)) (node (lf 57728186064937) (lf 7822257242551085383708) (lf 57728186064937) (lf 57728186064937)) (node (lf 134704470319253) (lf 891789698409218060) (lf 134704470319253) (lf 134704470319253)) (node (lf 16712130805) (lf 8560172032700990390284) (lf 16712130805) (lf 16712130805))) (node (node (lf 10537246859) (lf 123158389325896) (lf 10537246859) (lf 10537246859)) (node (lf 134153036562610) (lf 9150512894450206359592) (lf 134153036562610) (lf 134153036562610)) (node (lf 1843423) (lf 891817740988891178) (lf 1843423) (lf 1843423)) (node (lf 1056893) (lf 1044938474622779428) (lf 1056893) (lf 1056893))) (node (node (lf 10537312389) (lf 9150341744470226436112) (lf 10537312389) (lf 10537312389)) (node (lf 4094042145) (lf 1080963973643829302) (lf 4094042145) (lf 4094042145)) (node (lf 62129453998121) (lf 1098987168514957382) (lf 62129453998121) (lf 62129453998121)) (node (lf 3162419) (lf 9002902921859335503928) (lf 3162419) (lf 3162419))) (node (node (lf 221199) (lf 819750793317302296) (lf 221199) (lf 221199)) (node (lf 129206509461643) (lf 9298167936022699835476) (lf 129206509461643) (lf 129206509461643)) (node (lf 17248952553) (lf 7453313342881852227592) (lf 17248952553) (lf 17248952553)) (lf 3514795))) (node (node (node (lf 9597689991) (lf 1080971123422527516) (lf 9597689991) (lf 9597689991)) (node (lf 12550758539) (lf 8265096193911231774748) (lf 12550758539) (lf 12550758539)) (node (lf 9076798001593970114710) (lf 801722103908155412) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 8389615731) (lf 828743699055116308) (lf 8389615731) (lf 8389615731))) (node (node (lf 13892706443) (lf 1080980471888609364) (lf 13892706443) (lf 13892706443)) (node (lf 1515577) (lf 9298140890235679752232) (lf 1515577) (lf 1515577)) (node (lf 1925349) (lf 115455096930352) (lf 1925349) (lf 1925349)) (node (lf 3219847) (lf 7453313361573549899818) (lf 3219847) (lf 3219847))) (node (node (lf 963870385950048390) (lf 9297978747454954586128) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 1663171) (lf 1135009369000837178) (lf 1663171) (lf 1663171)) (node (lf 1117024664621465768) (lf 6936606350433440595976) (lf 1117024664621465768) (lf 1117024664621465768)) (node (lf 3408193) (lf 8560235113882099269700) (lf 3408193) (lf 3408193))) (node (node (lf 1564815) (lf 1116994970222805016) (lf 1564815) (lf 1564815)) (node (lf 16040714443) (lf 127556167467103) (lf 16040714443) (lf 16040714443)) (node (lf 16309182643) (lf 9002902895471056437256) (lf 16309182643) (lf 16309182643)) (lf 3506545))) (node (node (node (lf 79790579942186610048679940) (lf 107214061240366) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 1071961176664260750) (lf 6862972514117985091624) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 138003407790235) (lf 105014769303588) (lf 138003407790235) (lf 138003407790235)) (node (lf 2072701) (lf 7453331363877431509012) (lf 2072701) (lf 2072701))) (node (node (lf 9731956877) (lf 1135039060579942512) (lf 9731956877) (lf 9731956877)) (node (lf 67624059232299) (lf 8855274920576303972398) (lf 67624059232299) (lf 67624059232299)) (node (lf 6778560549) (lf 1004413779926663224) (lf 6778560549) (lf 6778560549)) (node (lf 3178773) (lf 909834881834975280) (lf 3178773) (lf 3178773))) (node (node (lf 10537361547) (lf 9150539902853831098384) (lf 10537361547) (lf 10537361547)) (node (lf 56630687883271) (lf 1008922871206674504) (lf 56630687883271) (lf 56630687883271)) (node (lf 1974507) (lf 8559955857719852957704) (lf 1974507) (lf 1974507)) (lf 3342663)) (node (node (lf 123156108116112) (lf 1080987063388209176) (lf 123156108116112) (lf 123156108116112)) (node (lf 63227757764691) (lf 882810539452432392) (lf 63227757764691) (lf 63227757764691)) (node (lf 139104933028053) (lf 828739301008506892) (lf 139104933028053) (lf 139104933028053)) (lf 3416479)))) (node (node (node (node (lf 1597573) (lf 981891930814890000) (lf 1597573) (lf 1597573)) (node (lf 126456052433064) (lf 7895990175650529263644) (lf 126456052433064) (lf 126456052433064)) (node (lf 7852433491) (lf 122604942032908) (lf 7852433491) (lf 7852433491)) (node (lf 16577781943) (lf 6936804511016068513804) (lf 16577781943) (lf 16577781943))) (node (node (lf 13624270987) (lf 927848738104918074) (lf 13624270987) (lf 13624270987)) (node (lf 1089973376620322962) (lf 927833887450136616) (lf 1089973376620322962) (lf 1089973376620322962)) (node (lf 794653) (lf 122609103093796) (lf 794653) (lf 794653)) (node (lf 2056439) (lf 127550328537124) (lf 2056439) (lf 2056439))) (node (node (lf 14161436819) (lf 8855139796094808195088) (lf 14161436819) (lf 14161436819)) (node (lf 16980091067) (lf 8855419035764380090414) (lf 16980091067) (lf 16980091067)) (node (lf 2023655) (lf 1044942872669577284) (lf 2023655) (lf 2023655)) (node (lf 3260709) (lf 7305757431078695960632) (lf 3260709) (lf 3260709))) (node (node (lf 88521223348365) (lf 783718697226534936) (lf 88521223348365) (lf 88521223348365)) (node (lf 1477237857281687560) (lf 8043744299713359953998) (lf 1477237857281687560) (lf 1477237857281687560)) (node (lf 16040714415) (lf 882780298319101960) (lf 16040714415) (lf 16040714415)) (lf 3342675))) (node (node (node (lf 2483200005) (lf 136352529055768) (lf 2483200005) (lf 2483200005)) (node (lf 12416524425) (lf 927827290380369948) (lf 12416524425) (lf 12416524425)) (node (lf 134704470204565) (lf 1004413776973873164) (lf 134704470204565) (lf 134704470204565)) (node (lf 16712130745) (lf 8560235083095773691916) (lf 16712130745) (lf 16712130745))) (node (node (lf 10537246853) (lf 136352529055816) (lf 10537246853) (lf 10537246853)) (node (lf 134153036562580) (lf 8265096200508301541416) (lf 134153036562580) (lf 134153036562580)) (node (lf 1843297) (lf 1044940128319766570) (lf 1843297) (lf 1843297)) (node (lf 8657969249) (lf 1044942872669356068) (lf 8657969249) (lf 8657969249))) (node (node (lf 954848892909928580) (lf 783705504831881232) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 1441184869865881632) (lf 9150539923744552026166) (lf 1441184869865881632) (lf 1441184869865881632)) (node (lf 108807751456828358694338600) (lf 1044946171204460618) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3326259) (lf 7748515319844572790844) (lf 3326259) (lf 3326259))) (node (node (lf 10551960966120767406094) (lf 981880382318559256) (lf 10551960966120767406094) (lf 10551960966120767406094)) (node (lf 1053962173196812426) (lf 8265123247394833252438) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 7852679251) (lf 7231970428395444469768) (lf 7852679251) (lf 7852679251)) (lf 3260771))) (node (node (node (lf 1171591) (lf 878301994170105896) (lf 1171591) (lf 1171591)) (node (lf 12684976269) (lf 8855401011470265925660) (lf 12684976269) (lf 12684976269)) (node (lf 16711950549) (lf 882786897200971796) (lf 16711950549) (lf 16711950549)) (node (lf 8255266907) (lf 945837291111579668) (lf 8255266907) (lf 8255266907))) (node (node (lf 7600842263877932630150) (lf 1008923977362178134) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 66524279136281) (lf 9150666016837537234984) (lf 66524279136281) (lf 66524279136281)) (node (lf 1990887) (lf 134153237332016) (lf 1990887) (lf 1990887)) (node (lf 3482023) (lf 8560181056392919564330) (lf 3482023) (lf 3482023))) (node (node (lf 31338296188937) (lf 954842291477479440) (lf 31338296188937) (lf 31338296188937)) (node (lf 4899512325) (lf 9150593969139103825978) (lf 4899512325) (lf 4899512325)) (node (lf 7181262891) (lf 7748263089678137262088) (lf 7181262891) (lf 7181262891)) (node (lf 3522881) (lf 8560199086184591867974) (lf 3522881) (lf 3522881))) (node (node (lf 2214830097) (lf 131948912115736) (lf 2214830097) (lf 2214830097)) (node (lf 8781650092016033906830) (lf 860268901815189512) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 68727597867093) (lf 8560235080896750436360) (lf 68727597867093) (lf 68727597867093)) (lf 3277173))) (node (node (node (lf 92918464454789) (lf 981891932828155950) (lf 92918464454789) (lf 92918464454789)) (node (lf 62125695688721) (lf 8264925063722461151272) (lf 62125695688721) (lf 62125695688721)) (node (lf 1126021967331803290) (lf 105015306240036) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 16980598973) (lf 8560172037099036901396) (lf 16980598973) (lf 16980598973))) (node (node (lf 10805715085) (lf 783705503086870544) (lf 10805715085) (lf 10805715085)) (node (lf 102816351084699) (lf 963865983540854830) (lf 102816351084699) (lf 102816351084699)) (node (lf 2007269) (lf 1098983324787834936) (lf 2007269) (lf 2007269)) (node (lf 3326229) (lf 909835981346619440) (lf 3326229) (lf 3326229))) (node (node (lf 14698111123) (lf 8265123208911926280208) (lf 14698111123) (lf 14698111123)) (node (lf 98531217821732469624815622) (lf 981902372551442504) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 2072817) (lf 828737101985251336) (lf 2072817) (lf 2072817)) (lf 3490121)) (node (node (lf 1315073083908046852) (lf 1135039055815114776) (lf 1315073083908046852) (lf 1315073083908046852)) (node (lf 102158438002440724053245970) (lf 891787499385962504) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 139104664461525) (lf 945832893064970252) (lf 139104664461525) (lf 139104664461525)) (lf 3506559)))) (node (node (node (node (lf 1204363) (lf 1135014318145765392) (lf 1204363) (lf 1204363)) (node (lf 1384489) (lf 9297942725255005323292) (lf 1384489) (lf 1384489)) (node (lf 64327135158293) (lf 122604942131212) (lf 64327135158293) (lf 64327135158293)) (node (lf 70926621122665) (lf 7748461250260765179916) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 7453250302387237781643) (lf 1008913531397734458) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 12685041813) (lf 1008898681950765096) (lf 12685041813) (lf 12685041813)) (node (lf 8389304349) (lf 127556167467044) (lf 8389304349) (lf 8389304349)) (node (lf 2023647) (lf 882806686598234148) (lf 2023647) (lf 2023647))) (node (node (lf 10182728842672787832836) (lf 6715371526736136437776) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 1548445) (lf 9298167915131978907694) (lf 1548445) (lf 1548445)) (node (lf 62129454243913) (lf 909835989198389318) (lf 62129454243913) (lf 62129454243913)) (node (lf 3162411) (lf 7305793459875714990136) (lf 3162411) (lf 3162411))) (node (node (lf 720662262378037388) (lf 927833887449874456) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 7181295691) (lf 9150566958536455831630) (lf 7181295691) (lf 7181295691)) (node (lf 1657395039200723048) (lf 1044909887320358920) (lf 1657395039200723048) (lf 1657395039200723048)) (lf 3539287))) (node (node (node (lf 10000343173) (lf 878301993364799516) (lf 10000343173) (lf 10000343173)) (node (lf 1400875) (lf 1008892084880998428) (lf 1400875) (lf 1400875)) (node (lf 12618104422856248672278) (lf 1044912086343999500) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 16712114409) (lf 828743699055018004) (lf 16712114409) (lf 16712114409))) (node (node (lf 5301739535) (lf 981897981551394894) (lf 5301739535) (lf 5301739535)) (node (lf 1396180759429439510) (lf 8043744278822639026216) (lf 1396180759429439510) (lf 1396180759429439510)) (node (lf 843877) (lf 107764957872176) (lf 843877) (lf 843877)) (node (lf 17249050865) (lf 1044946171204288548) (lf 17249050865) (lf 17249050865))) (node (node (lf 5838659603) (lf 8264925050528321617936) (lf 5838659603) (lf 5838659603)) (node (lf 1441222253261226016) (lf 9150593966940080570422) (lf 1441222253261226016) (lf 1441222253261226016)) (node (lf 132506789404841) (lf 1098993770618060882) (lf 132506789404841) (lf 132506789404841)) (node (lf 3522871) (lf 9003056046445689634876) (lf 3522871) (lf 3522871))) (node (node (lf 1564833) (lf 1135002771930857496) (lf 1564833) (lf 1564833)) (node (lf 614413) (lf 8855446081551400173658) (lf 614413) (lf 614413)) (node (lf 16577896691) (lf 9002857859474782650376) (lf 16577896691) (lf 16577896691)) (lf 3309929))) (node (node (node (lf 1630343) (lf 954870334661230632) (lf 1630343) (lf 1630343)) (node (lf 12617859212) (lf 9298140883638609985564) (lf 12617859212) (lf 12617859212)) (node (lf 16644751572) (lf 909832138022010900) (lf 16644751572) (lf 16644751572)) (node (lf 16980599003) (lf 7231952420594004721684) (lf 16980599003) (lf 16980599003))) (node (node (lf 26939175837705) (lf 1008926176385433690) (lf 26939175837705) (lf 26939175837705)) (node (lf 12416639145) (lf 7822239238048180518958) (lf 12416639145) (lf 12416639145)) (node (lf 1990851) (lf 891817741525762098) (lf 1990851) (lf 1990851)) (node (lf 3326217) (lf 882806686598234160) (lf 3326217) (lf 3326217))) (node (node (lf 10330428896601853558792) (lf 1080943082922901520) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 116561454579844) (lf 954876376337989704) (lf 116561454579844) (lf 116561454579844)) (node (lf 1925323) (lf 666607514862911496) (lf 1925323) (lf 1925323)) (node (lf 3260741) (lf 8560235117180634153034) (lf 3260741) (lf 3260741))) (node (node (lf 270361) (lf 1135020364117164056) (lf 270361) (lf 270361)) (node (lf 16175079569) (lf 860280996443275272) (lf 16175079569) (lf 16175079569)) (node (lf 13724936101522781798484) (lf 666609713886167052) (lf 13724936101522781798484) (lf 13724936101522781798484)) (lf 3375481))) (node (node (node (lf 92368641532038) (lf 1135014320159031342) (lf 92368641532038) (lf 92368641532038)) (node (lf 7583703057) (lf 819747495990444072) (lf 7583703057) (lf 7583703057)) (node (lf 8389402715) (lf 101161445556260) (lf 8389402715) (lf 8389402715)) (node (lf 1153060609606975676) (lf 7748542319452104507412) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 1812111379) (lf 1008885487810838544) (lf 1812111379) (lf 1812111379)) (node (lf 7010609527555859234970) (lf 1116988373153153070) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 7449944167) (lf 1004411581171810364) (lf 7449944167) (lf 7449944167)) (node (lf 3490073) (lf 945866977925742640) (lf 3490073) (lf 3490073))) (node (node (lf 8043618171440365453450) (lf 9298239956233342550032) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 127007486173319) (lf 1080983764853276744) (lf 127007486173319) (lf 127007486173319)) (node (lf 7584211023) (lf 909801896485879816) (lf 7584211023) (lf 7584211023)) (lf 3342667)) (node (node (lf 1315106069256880132) (lf 756690504137375772) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 133605092925651) (lf 1004413776705437704) (lf 133605092925651) (lf 133605092925651)) (node (lf 9298276040563618513108) (lf 7305676342096147333132) (lf 9298276040563618513108) (lf 9298276040563618513108)) (lf 123158389325859))))) (node (node (node (node (node (lf 548869) (lf 878297594512916496) (lf 548869) (lf 548869)) (node (lf 15503646889) (lf 8264898035527627112476) (lf 15503646889) (lf 15503646889)) (node (lf 8929206034056162730178) (lf 1098983321566609416) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 16712130803) (lf 891789696731316236) (lf 16712130803) (lf 16712130803))) (node (node (lf 5033517067) (lf 963877534855512118) (lf 5033517067) (lf 5033517067)) (node (lf 12550856883) (lf 9297978760649094119464) (lf 12550856883) (lf 12550856883)) (node (lf 1024091) (lf 107758515421220) (lf 1024091) (lf 1024091)) (node (lf 974959) (lf 97859890708516) (lf 974959) (lf 974959))) (node (node (lf 10403094675) (lf 6420169578360718196752) (lf 10403094675) (lf 10403094675)) (node (lf 4094124061) (lf 8265096203806836424750) (lf 4094124061) (lf 4094124061)) (node (lf 16040927463) (lf 909834889686761540) (lf 16040927463) (lf 16040927463)) (node (lf 3440927) (lf 7748461271151486107698) (lf 3440927) (lf 3440927))) (node (node (lf 33537050976269) (lf 837755296490422296) (lf 33537050976269) (lf 33537050976269)) (node (lf 8486466157489704943750) (lf 1135039055815114824) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16175194343) (lf 7231889363602151653384) (lf 16175194343) (lf 16175194343)) (lf 3457359))) (node (node (node (lf 872488965) (lf 13086818328) (lf 872488965) (lf 872488965)) (node (lf 57728185999397) (lf 9150404801462079504412) (lf 57728185999397) (lf 57728185999397)) (node (lf 14295916741) (lf 882782499154460684) (lf 14295916741) (lf 14295916741)) (node (lf 13872528070710259417144) (lf 8560136003903971360780) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 9887580933094851559428) (lf 116561319460936) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 16443187349) (lf 7896134297435675148328) (lf 16443187349) (lf 16443187349)) (node (lf 778331) (lf 882810541734133802) (lf 778331) (lf 778331)) (node (lf 2105473) (lf 1098979471933243428) (lf 2105473) (lf 2105473))) (node (node (lf 10537312403) (lf 8043537100045640073232) (lf 10537312403) (lf 10537312403)) (node (lf 1564855) (lf 9297996782744185028662) (lf 1564855) (lf 1564855)) (node (lf 66527500738633) (lf 1044943978019749958) (lf 66527500738633) (lf 66527500738633)) (node (lf 3440943) (lf 7453376419664914595896) (lf 3440943) (lf 3440943))) (node (node (lf 270359) (lf 1080956277062172696) (lf 270359) (lf 270359)) (node (lf 99740291233317385788735498) (lf 8855419056655101018196) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1657395039200673840) (lf 6936804508817045258248) (lf 1657395039200673840) (lf 1657395039200673840)) (lf 3440993))) (node (node (node (lf 882786900221427845) (lf 963877533110681628) (lf 882786900221427845) (lf 882786900221427845)) (node (lf 12550791339) (lf 8265069172313467502620) (lf 12550791339) (lf 12550791339)) (node (lf 16577650887) (lf 81370236092436) (lf 16577650887) (lf 16577650887)) (node (lf 16712016057) (lf 945837291111481364) (lf 16712016057) (lf 16712016057))) (node (node (lf 11745239183) (lf 963886881576763476) (lf 11745239183) (lf 11745239183)) (node (lf 16577388723) (lf 8265123222106065813544) (lf 16577388723) (lf 16577388723)) (node (lf 942187) (lf 122608834625584) (lf 942187) (lf 942187)) (node (lf 1157563659344281824) (lf 909820588183650346) (lf 1157563659344281824) (lf 1157563659344281824))) (node (node (lf 12282159239) (lf 7822239221555506102288) (lf 12282159239) (lf 12282159239)) (node (lf 680003) (lf 954865381221662778) (lf 680003) (lf 680003)) (node (lf 1117024664621465828) (lf 6272523563778688778248) (lf 1117024664621465828) (lf 1117024664621465828)) (node (lf 3277117) (lf 7748542345840383574084) (lf 3277117) (lf 3277117))) (node (node (lf 1826971) (lf 1116992771199516696) (lf 1826971) (lf 1826971)) (node (lf 12322920488879339945998) (lf 9298240000213807661152) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 16577880243) (lf 9002893888271801679880) (lf 16577880243) (lf 16577880243)) (lf 3441009))) (node (node (node (lf 40133852274697) (lf 1116999921246863400) (lf 40133852274697) (lf 40133852274697)) (node (lf 11745452175) (lf 9298239962830412316700) (lf 11745452175) (lf 11745452175)) (node (lf 138003407855819) (lf 1044940126843371540) (lf 138003407855819) (lf 138003407855819)) (node (lf 16846250171) (lf 9002839851673342902292) (lf 16846250171) (lf 16846250171))) (node (node (lf 10035244966473436872712) (lf 1117015865977405536) (lf 10035244966473436872712) (lf 10035244966473436872712)) (node (lf 33539064487979) (lf 837765193034842158) (lf 33539064487979) (lf 33539064487979)) (node (lf 7047258149) (lf 891817741928415288) (lf 7047258149) (lf 7047258149)) (node (lf 3457297) (lf 882808885621522480) (lf 3457297) (lf 3457297))) (node (node (lf 6107144219) (lf 8043735258429244735504) (lf 6107144219) (lf 6107144219)) (node (lf 47834058006599) (lf 1117005965339246664) (lf 47834058006599) (lf 47834058006599)) (node (lf 16846250155) (lf 7305577260705321746440) (lf 16846250155) (lf 16846250155)) (lf 3227975)) (node (node (lf 10805813393) (lf 1135024762163740696) (lf 10805813393) (lf 10805813393)) (node (lf 16107962512) (lf 860288693024784392) (lf 16107962512) (lf 16107962512)) (node (lf 16980549875) (lf 8559955859918876213260) (lf 16980549875) (lf 16980549875)) (lf 3187075)))) (node (node (node (node (lf 1106053) (lf 927848735286345744) (lf 1106053) (lf 1106053)) (node (lf 15503581319) (lf 783712101901647900) (lf 15503581319) (lf 15503581319)) (node (lf 8929206034056095482002) (lf 1004384090159480844) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16577880279) (lf 1098955282677366796) (lf 16577880279) (lf 16577880279))) (node (node (lf 11476770955) (lf 1116999922186387510) (lf 11476770955) (lf 11476770955)) (node (lf 16308986035) (lf 8855274917277769089064) (lf 16308986035) (lf 16308986035)) (node (lf 8389402709) (lf 122608834625572) (lf 8389402709) (lf 8389402709)) (node (lf 2105583) (lf 108856349163556) (lf 2105583) (lf 2105583))) (node (node (lf 14161207443) (lf 7822122127965194256400) (lf 14161207443) (lf 14161207443)) (node (lf 1423205656064114716) (lf 8265105211006091182126) (lf 1423205656064114716) (lf 1423205656064114716)) (node (lf 16040911047) (lf 945863680263340100) (lf 16040911047) (lf 16040911047)) (node (lf 3178789) (lf 8560172053591711318066) (lf 3178789) (lf 3178789))) (node (node (lf 85835946946058649289785356) (lf 1080949679992307736) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 57729259970569) (lf 8265096221399022469198) (lf 57729259970569) (lf 57729259970569)) (node (lf 16040943791) (lf 9002776794681489833992) (lf 16040943791) (lf 16040943791)) (lf 3195219))) (node (node (node (lf 1409392645) (lf 119859854393368) (lf 1409392645) (lf 1409392645)) (node (lf 57727649128457) (lf 8264979100320919928860) (lf 57727649128457) (lf 57727649128457)) (node (lf 16443416773) (lf 1004411577950584844) (lf 16443416773) (lf 16443416773)) (node (lf 136905775554745) (lf 7453376395475658784780) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 86321394720901) (lf 131948912115747) (lf 86321394720901) (lf 86321394720901)) (node (lf 1098981675520901268) (lf 9298086847040151207976) (lf 1098981675520901268) (lf 1098981675520901268)) (node (lf 1827035) (lf 1004411579963850794) (lf 1827035) (lf 1827035)) (node (lf 8658034801) (lf 891820483057057828) (lf 8658034801) (lf 8658034801))) (node (node (lf 117108525670533) (lf 9297915697060171284496) (lf 117108525670533) (lf 117108525670533)) (node (lf 8657543217) (lf 1116992771199664182) (lf 8657543217) (lf 8657543217)) (node (lf 66527500509225) (lf 1099000917913403462) (lf 66527500509225) (lf 66527500509225)) (node (lf 3227955) (lf 9002956965054864048184) (lf 3227955) (lf 3227955))) (node (node (lf 188431) (lf 837765192095219736) (lf 188431) (lf 188431)) (node (lf 1053962173398212802) (lf 9150666041026793046100) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 1974505) (lf 7748461248061741924360) (lf 1974505) (lf 1974505)) (lf 3539297))) (node (node (node (lf 10134560903) (lf 1116999920441557020) (lf 10134560903) (lf 10134560903)) (node (lf 15771984011) (lf 8855392004271011168284) (lf 15771984011) (lf 15771984011)) (node (lf 15101255893) (lf 860288693830090772) (lf 15101255893) (lf 15101255893)) (node (lf 8389615723) (lf 846758097833033748) (lf 8389615723) (lf 8389615723))) (node (node (lf 11745222791) (lf 1117009268907638868) (lf 11745222791) (lf 11745222791)) (node (lf 3825655849) (lf 8855446054063609479208) (lf 3825655849) (lf 3825655849)) (node (lf 1990885) (lf 122609640030256) (lf 1990885) (lf 1990885)) (node (lf 3260675) (lf 7305793452179133595690) (lf 3260675) (lf 3260675))) (node (node (lf 13745439023113) (lf 837748700360425488) (lf 13745439023113) (lf 13745439023113)) (node (lf 1728707) (lf 8855392020763685584954) (lf 1728707) (lf 1728707)) (node (lf 1117024664621449384) (lf 7231754255613330292744) (lf 1117024664621449384) (lf 1117024664621449384)) (node (lf 3440961) (lf 9002956971651933814852) (lf 3440961) (lf 3440961))) (node (node (lf 1826959) (lf 1135009369000722456) (lf 1826959) (lf 1826959)) (node (lf 13893197967) (lf 860264503768612872) (lf 13893197967) (lf 13893197967)) (node (lf 9224480056519836713138) (lf 7748542312855034740744) (lf 9224480056519836713138) (lf 9224480056519836713138)) (lf 3539313))) (node (node (node (lf 79791760605864921497911300) (lf 927848737299611694) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 3288719401) (lf 783718698971414568) (lf 3288719401) (lf 3288719401)) (node (lf 1126021967331868874) (lf 12818186276) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 8389566525) (lf 8560136008302017871892) (lf 8389566525) (lf 8389566525))) (node (node (lf 9731956873) (lf 1135043458626453624) (lf 9731956873) (lf 9731956873)) (node (lf 11585104750433446281242) (lf 9150422825756193669166) (lf 11585104750433446281242) (lf 11585104750433446281242)) (node (lf 1908965) (lf 1004418177973239864) (lf 1908965) (lf 1908965)) (node (lf 3195157) (lf 945863679390810160) (lf 3195157) (lf 3195157))) (node (node (lf 12550643867) (lf 9298113855443775946768) (lf 12550643867) (lf 12550643867)) (node (lf 98531217821735768226848834) (lf 1080980466318344264) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 2072811) (lf 9002677715489687502856) (lf 2072811) (lf 2072811)) (lf 3375433)) (node (node (lf 303139) (lf 1117015860944044056) (lf 303139) (lf 303139)) (node (lf 63228026216531) (lf 882780300131205128) (lf 63228026216531) (lf 63228026216531)) (node (lf 16980582645) (lf 846753699786424332) (lf 16980582645) (lf 16980582645)) (lf 3359103)))) (node (node (node (node (lf 1138823) (lf 1008913528579162128) (lf 1138823) (lf 1138823)) (node (lf 126455515512966) (lf 8264925057125391384604) (lf 126455515512966) (lf 126455515512966)) (node (lf 5704933397) (lf 860280996711710732) (lf 5704933397) (lf 5704933397)) (node (lf 16577650871) (lf 7231952416195958210572) (lf 16577650871) (lf 16577650871))) (node (node (lf 11476885643) (lf 954870335869190202) (lf 11476885643) (lf 11476885643)) (node (lf 12685090995) (lf 954855485617012776) (lf 12685090995) (lf 12685090995)) (node (lf 8389402653) (lf 115461539381284) (lf 8389402653) (lf 8389402653)) (node (lf 2056431) (lf 134148203610148) (lf 2056431) (lf 2056431))) (node (node (lf 7748434236364146507923) (lf 9150287701274697891856) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12685107357) (lf 9150566940944269787182) (lf 12685107357) (lf 12685107357)) (node (lf 1892551) (lf 1044957722250641476) (lf 1892551) (lf 1892551)) (node (lf 3309861) (lf 7453331383668640809016) (lf 3309861) (lf 3309861))) (node (node (lf 103914654638229) (lf 819747494782369816) (lf 103914654638229) (lf 103914654638229)) (node (lf 1477237857281671176) (lf 8265105228598277226574) (lf 1477237857281671176) (lf 1477237857281671176)) (node (lf 8855513644349823500462) (lf 891787497708060680) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 3359063))) (node (node (node (lf 4630683653) (lf 138551552344088) (lf 4630683653) (lf 4630683653)) (node (lf 15637881001) (lf 954848888547246108) (lf 15637881001) (lf 15637881001)) (node (lf 1098995421161226388) (lf 945832893937762316) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 141303956283625) (lf 9002956940865608237068) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 702640716170477700) (lf 138551552344136) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 1499191) (lf 8855392010868080934952) (lf 1499191) (lf 1499191)) (node (lf 1585337444088922144) (lf 1098971775352168490) (lf 1585337444088922144) (lf 1585337444088922144)) (node (lf 1056881) (lf 1098986069003108388) (lf 1056881) (lf 1056881))) (node (node (lf 1237015) (lf 7822203192758487072784) (lf 1237015) (lf 1237015)) (node (lf 1441222253529727024) (lf 9298113876334496874550) (lf 1441222253529727024) (lf 1441222253529727024)) (node (lf 108807751488355205487591464) (lf 1044957722653294666) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (node (lf 3359031) (lf 8560172059089269456956) (lf 3359031) (lf 3359031))) (node (node (lf 1319067) (lf 1008901980485435416) (lf 1319067) (lf 1319067)) (node (lf 8634058124478159274122) (lf 8855446079352376918102) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 7852679219) (lf 7305757404690416893960) (lf 7852679219) (lf 7852679219)) (lf 3342691))) (node (node (node (lf 13355835527) (lf 878304193193394216) (lf 13355835527) (lf 13355835527)) (node (lf 1548459) (lf 8265123215508996046876) (lf 1548459) (lf 1548459)) (node (lf 136354475983060) (lf 1004410478975811604) (lf 136354475983060) (lf 136354475983060)) (node (lf 8255266875) (lf 1044916484390125588) (lf 8255266875) (lf 8255266875))) (node (node (lf 1187857) (lf 1080981571400237142) (lf 1187857) (lf 1187857)) (node (lf 3825541145) (lf 9298239969427482083368) (lf 3825541145) (lf 3825541145)) (node (lf 1892547) (lf 134148203995184) (lf 1892547) (lf 1892547)) (node (lf 3211529) (lf 882803388063301680) (lf 3211529) (lf 3211529))) (node (node (lf 84626873552489231146975240) (lf 963849490866438160) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 5704818693) (lf 9298167921729048674362) (lf 5704818693) (lf 5704818693)) (node (lf 13355992209000575352874) (lf 8559919828922833928200) (lf 13355992209000575352874) (lf 13355992209000575352874)) (node (lf 3547567) (lf 8560235114981610897478) (lf 3547567) (lf 3547567))) (node (node (lf 270365) (lf 136347495497752) (lf 270365) (lf 270365)) (node (lf 16175079631) (lf 666607518017028104) (lf 16175079631) (lf 16175079631)) (node (lf 13724936103172250681444) (lf 9002956938666584981512) (lf 13724936103172250681444) (lf 13724936103172250681444)) (lf 3309941))) (node (node (node (lf 756683911430455428) (lf 1008913530592428078) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 3288670225) (lf 8855220874082240544808) (lf 3288670225) (lf 3288670225)) (node (lf 9224371956382669815962) (lf 97862910623780) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 17249050869) (lf 9002893894868871446548) (lf 17249050869) (lf 17249050869))) (node (node (lf 10805715081) (lf 819734300642705424) (lf 10805715081) (lf 10805715081)) (node (lf 138001260109995) (lf 981880382318772270) (lf 138001260109995) (lf 138001260109995)) (node (lf 1876165) (lf 882810542942093372) (lf 1876165) (lf 1876165)) (node (lf 3375385) (lf 945864778902454320) (lf 3375385) (lf 3375385))) (node (node (lf 12550627467) (lf 8855446040869469945872) (lf 12550627467) (lf 12550627467)) (node (lf 98531217821735768159698950) (lf 1008923970718318664) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 2072805) (lf 846751500763168776) (lf 2072805) (lf 2072805)) (lf 3162443)) (node (node (lf 1315106069458231330) (lf 1135043453861691416) (lf 1315106069458231330) (lf 1315106069458231330)) (node (lf 102158438020455122562727954) (lf 1004411577682149384) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 16980549861) (lf 1044912086343516172) (lf 16980549861) (lf 16980549861)) (lf 3539327)))) (node (node (node (node (lf 1597579) (lf 107212852920344) (lf 1597579) (lf 1597579)) (node (lf 31339370061861) (lf 819740898920677404) (lf 31339370061861) (lf 31339370061861)) (node (lf 7852433477) (lf 860285394758287372) (lf 7852433477) (lf 7852433477)) (node (lf 66528306077753) (lf 8560117989505461846028) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 1155085) (lf 1080971125435793466) (lf 1155085) (lf 1155085)) (node (lf 16443220147) (lf 1080956277062434856) (lf 16443220147) (lf 16443220147)) (node (lf 1024029) (lf 127550328922148) (lf 1024029) (lf 1024029)) (node (lf 2023615) (lf 891813885987192868) (lf 2023615) (lf 2023615))) (node (node (lf 10182981046451145187346) (lf 756683907067609104) (lf 10182981046451145187346) (lf 10182981046451145187346)) (node (lf 2072765) (lf 9150666020136072118318) (lf 2072765) (lf 2072765)) (node (lf 66527500755017) (lf 909835982755938374) (lf 66527500755017) (lf 66527500755017)) (node (lf 3244331) (lf 7453367412465659838520) (lf 3244331) (lf 3244331))) (node (node (lf 846764701413228692) (lf 954855485616750616) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 5302214667) (lf 9298140911126400680014) (lf 5302214667) (lf 5302214667)) (node (lf 13577380161132323209264) (lf 1098953083654111240) (lf 13577380161132323209264) (lf 13577380161132323209264)) (lf 3293533))) (node (node (node (lf 13221568645) (lf 878304192388087836) (lf 13221568645) (lf 13221568645)) (node (lf 58827831861259) (lf 1080949679992668188) (lf 58827831861259) (lf 58827831861259)) (node (lf 12618104422856248573974) (lf 1044957718492545036) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 16712114361) (lf 846758097832935444) (lf 16712114361) (lf 16712114361))) (node (node (lf 3154239495) (lf 1008919579315667022) (lf 3154239495) (lf 3154239495)) (node (lf 12416639155) (lf 8265105207707556298792) (lf 12416639155) (lf 12416639155)) (node (lf 876645) (lf 107758515421232) (lf 876645) (lf 876645)) (node (lf 17249050849) (lf 1098989367538040868) (lf 17249050849) (lf 17249050849))) (node (node (lf 5838659591) (lf 8855220860888101011472) (lf 5838659591) (lf 5838659591)) (node (lf 1597507) (lf 9298167919530025418806) (lf 1597507) (lf 1597507)) (node (lf 136904835915945) (lf 1098993765584724050) (lf 136904835915945) (lf 136904835915945)) (node (lf 3359035) (lf 7453376426261984362564) (lf 3359035) (lf 3359035))) (node (node (lf 1826977) (lf 100060390408216) (lf 1826977) (lf 1826977)) (node (lf 565261) (lf 9150593986731289870426) (lf 565261) (lf 565261)) (node (lf 16846332147) (lf 7305793433487435923464) (lf 16846332147) (lf 16846332147)) (lf 3342697))) (node (node (node (lf 1122313) (lf 963877533915988008) (lf 1122313) (lf 1122313)) (node (lf 1433647) (lf 8855446047466539712540) (lf 1433647) (lf 1433647)) (node (lf 16644833494) (lf 909808494965243924) (lf 16644833494) (lf 16644833494)) (node (lf 16980598971) (lf 7305739396888977145876) (lf 16980598971) (lf 16980598971))) (node (node (lf 26940249612297) (lf 1080983770423492698) (lf 26940249612297) (lf 26940249612297)) (node (lf 16711622839) (lf 8264961095818015064110) (lf 16711622839) (lf 16711622839)) (node (lf 1089999768121016514) (lf 1004411580500721714) (lf 1089999768121016514) (lf 1089999768121016514)) (node (lf 3522827) (lf 891813885987192880) (lf 3522827) (lf 3522827))) (node (node (lf 10330428900450345598984) (lf 1116971880478736400) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 125357547602052) (lf 963883575726948424) (lf 125357547602052) (lf 125357547602052)) (node (lf 1925291) (lf 6567707497755597504520) (lf 1925291) (lf 1925291)) (node (lf 3293509) (lf 9003056054142271029322) (lf 3293509) (lf 3293509))) (node (node (lf 6509830169) (lf 1080980466318344216) (lf 6509830169) (lf 6509830169)) (node (lf 16107962574) (lf 105012487651336) (lf 16107962574) (lf 16107962574)) (node (lf 13724936103172250566740) (lf 6789068428839538032652) (lf 13724936103172250566740) (lf 13724936103172250566740)) (lf 3424633))) (node (node (node (lf 92368641532036) (lf 878304194132918326) (lf 92368641532036) (lf 92368641532036)) (node (lf 11216124826914795094032) (lf 7822239234749645635624) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 6510305309) (lf 122607894986788) (lf 6510305309) (lf 6510305309)) (node (lf 1056887) (lf 9002920916466635718676) (lf 1056887) (lf 1056887))) (node (node (lf 3422724115) (lf 1080943082922508304) (lf 3422724115) (lf 3422724115)) (node (lf 9224227824150620029098) (lf 1135002771931070510) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 7986815079) (lf 1044940129527726140) (lf 7986815079) (lf 7986815079)) (node (lf 3522841) (lf 1044946171204288560) (lf 3522841) (lf 3522841))) (node (node (lf 1286173) (lf 9298275985030361579536) (lf 1286173) (lf 1286173)) (node (lf 1035945575865442498) (lf 1080987063388209224) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 7584210991) (lf 945830694041714696) (lf 7584210991) (lf 7584210991)) (lf 3440973)) (node (node (lf 12282355881) (lf 7600815248872875294748) (lf 12282355881) (lf 12282355881)) (node (lf 118211795902611) (lf 945860934235734024) (lf 118211795902611) (lf 118211795902611)) (node (lf 8121147479) (lf 8560054939110678544396) (lf 8121147479) (lf 8121147479)) (lf 131954482479139))))))
set_option maxRecDepth 524288 in
private def p32606 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1fc43d846d38fe21b4a3cbc7f10f2d1e0e3f887828e7f1fc439f47378fe21cda3dbc7c30fa91d1e3e187468ef71f6c3bd472b8fb61caa370c7db0dc11c2e3f3870a8d931f9c364478d8fce1e32344c7f70d111ed63fa86888f671fcc34447b18fde1a222abc7c10aad13263da84c88e1b1ecc264470b8f621322384c7b7099106d638581b48e0f1c240da47058e1a06d236fc70703691b4e38281b481131b7c044400d8da60032367c6cf00191b26364800c887b12a421e443b895210ea21fc4a9087d0f2625583c887ef0d1c1fb5055895e4152824c32520910d861a4836080ff12bc03f436386920d8a812c325204940ce1a790329fd3145c7f44fd58d723f52803c555200d3f9e1a68fe69fd717347f54fdb869a3f6a7efc34d1fbd0d7e1a4835e9fb312bc7ec506d80861cba7c6c4f31f193e6e1928f9a9f2301147c843d589660f52237c4af08dd0d761a4835c86b70d241ad43b7869a0eda1d8c34d07610ebe1a683ae880f0d3c20342ff864a0bfa17ec32505f9103e1a7840e88130d3c204438586960e12226c4b108990b2e19382ca87070d2c1c1437f86960dfa1c0c34b07010ece1a683b2876b0d341da440d869e103223bc4af08ed11ce257847288e312bc2384475895e11d27bcc34d1ef10e1e1a58386a05b0d3c8164fbd864e3ef2835c0431f1d10d602284349feb03fc1418ff5024541a60ad90678f4e1be63f086f8a0cb00dc1ac50038246400c1ac471b8fc21c6a831c73b0f371eb43cd47398fc21ce2830c24705f9417e0328d90a0bb176c1ac875f0fad416e37987d6a0b314542868648a0af15ac2b884dea0ab05e403f426b8d4a09ac0e8438780ba145c1c350538cbe196414a5051819e032c011435986820d62827c4d70036085a810d02113360b4453e502185ae4082826c65d0cf9102e1a7840aa097030c0e850498cbe0bfa25bc4a5096d0d8601f8360a08f14342a550458b0e161426f504382d6008a820c7a70fbf1f843ef499785b20b6c1698996a07f0b6416d8820a06b02cc0d1440b8b9a102a4e3d035138d2286450884ea07b05b4056819aa0773bcc72c841b1e01102e08a840aa073219c16b883491430c1c450503789ae006c10c4301864a0c02391c7490e4540d616b82d11509271e4e382cf135140ce085840c80ef005400d8076a06312c4256845aa05f014410c502d895e12c4203502b8a2a14443525029848e0bfa141c1f30505409e1a7810b0815409632f8300a0470d3c2055021859e26fa80fc501009614d403887bd0db71e8c36d501d90b60b5c414501b8ab2137a80cc03d00f51dde28682148e4b1ddc392501781760992181c32506054056192865f0605404e0b781a0a023139429a500f8b26163c26f500d83e2020c122500b871e13941ac500995fa09c44af500783e2021c122475f8f461d7a802c101006a10747da86f102411bce3d186f2a0071d8437ac7490de9400626984d50cd53ffe26684cf0cd53e0628b8f809ffb13bc2868fe08dab1ad42bf86d49ff71ab419c4ff9816602b47b4805500453fde38e870e9feb1cb43764ff39fc21aec3524643869612cc25883868c6718cc32186a49fe3021c1214fef8492092c1da472d8fce1cb27f6c4df0bc215e27f5c115081d1b5e36b875a9fd30afc7c0429380463e1c14982ca9fcf02441d84fe58e963f8e3f887249fc3196c32c84de9fbf02441d94fdd8aca0ebc33084de9fb702441da4fd98cc210042394fd78ea61eae3d687aa9fab079419e4fd3864a199c2c286a49fa312bc19286690d490d7e022835e834b17b433e41a3834606dc0d241fb89ce07ea7e7c1f91f9b01bc3f4c7110daf1fa436b4fcb81e602da7e4c7970fe21bda7e3c22903f13f1636587589f87088c0fc4fc189a2132c1c141fd83de00c40fe4fbf83de07f2368c6d10faa17727dec61702960b2a7ddc59907c53ee607980788b5b16b42d486a49f6f107408081229f6b13ac0fe4fb3868e16d408083f69f63048c378c7150c6f1f0c378462b8c5618dc3524faf827617fc0af8fad8c4e3eae37e87ad0fc53ea609c8601057a189c39b87f10fb901fe32e847280fb01fc007807c9f4f151c7d2c6310c821a927cec34d1f393e8e28682371f430b047cfc05904313e762b4809b07653e6e33382fe9f33137c2cb85bf0d493e5e083810503a109b6194826c9f2b12cc2ca83d49ed306440ca80ad03a2041405b8023032206547b4476b8f461daa3bbc7f10f891d8e3f387768d971b2c3b14f938ec61f9c3dc4435869210d238ec7e70e391de63b287788f231b443c84007800e00043ddc50106e51b3636687ba8e631b4439847658d9a1d927c8c34908620d7221ac4f908693e3e1a484f306bd10d621a83609f1b10c47c5c34906c11cbe1a4835e8e3f1cbc3ed871e9f131ea4373c7cb0dcd05160a2814900453e1e0a3814300453e1632e817108e53e0e05d827101cd3e0602e82188dab1ea436a87c90b453dfe039807500453df60dc81c103413dee1de83bf1e3d3de60b6817107693dde00d84d704353dd60dd81c303413dce20f84131e5d07e60f781f89ee31a4c345816f06013db67b6887904e220627b7c27304fa24ca7b6c27304fa201a7b5c0551ed301640e84f6784e609f44a0436380860d8a7b2cf651ece009c0158dda9ecf3d946ad80311a853d96014802f006a35127b1c1e50671) (ReplayFast.packedGroup 6 0xca48d9c51700ba086a8d8c03502a6463a8d7c01704353f6e2ae8fdaa35b01e48d5c017016d46a62f78460a34f0f2c7ce51a5a16e3efa8d1c50106dd468622080530709467e27c835aa33b13d42fe519b80a63ee22ebc7150f6e175a8ccc5c10bf9465e1928327232b04542e68294a32715742bc4f8d808a3e32370c6e10e2546468c081f8a31f048437881faa31b0e34280804b06e90d8627c8360a31700d409086f103f146261c485012021461e2858384a30b13e42178360a3073efc8c0c5db22ff1edc38a517d807e1cba8bdc5b70bb5418e831843ea2f3170481951778eae3e248ab5175864e0ca48b9c051042544562bf91148f63194c3d851718e6e1d2a84ec6b703c209f484e45c78b96171a882c02320a244128b7c03503e945b627c906ca2d717942fa900ea2d309b4125820309bd459e2af8578a1c7030487151658bfe04ec21f47e980e21fa40fc516382f619a4239516181860314011515fa0fe0cf28aec16522b7194c1775015863240528acc6b922af078c25b51558c0a050415e5153827617fc21e51518e321c2277ccef907163bc28a7c2251d2945362768358a297452c8a68ea504423b8a8a6c22f04523a228a5cd911b62088c6ba51498f4e1ea43ef87c3228f189c343859c8e7b12dc89f873d0f5d45167c3802305120b2a310c60105aa18828a1c48b090a2eb289ecbc713e22cfc89e8b82a2830b54891513f85aa04e430082bca27b14a43f8513b8a522b6289cc14b089944de2ff8622a24704e4891513582d6066a087c113021e0742899c3fb08bd44c6249849508f62972897c493092a264a896c3d507bd44ae098819aa253124c893c495091a294a892c011002e01ea891c6b1217b077c85e512182de0c4c0cd511f864a05bc0e8511d82de0c0a878c06721d543a617887418e821d322a7c1e9202515362a684cb0a9d1f2e0b790f08e07165480280d30f960804101838507a91c060a08605036a1cec15d418fa1d20392027c4a50276013c25b40d982ca0754380818f01b2037436f86f902ad1c0638187010df21b4c06d8156a237095c88cd00507c5445e033815ea22b09d42d151138dfa1cea888c493093e2982887c03d00f11e1e3c387a8a21b103c21b510b869e0d34238510982de067a862d0c50f09441e382878aa05340a40735105849209b2881c73f0da60bbc09b828105954406123900581a6401287fc6ad21fb42b419e50fb8df21d3c19e50f9895e05c40e850f782e2068285bd0b706b143d634b9096a1e73dfc0b58f97033505b60b5816d1efd43c61239014a1df04640ad50cb82ca432a876c16b02da008a865c30b219543ae09c815ea1d31b9c3834fef8a5a01a47f7506782d604a40cf5043896e419c0b04f69815a02d41948f690402410c0cf4e099c0a0ee470450e78c1e1a92872c39b21c7160c1e345c78b8e1a92870c53521bf1b3438850d382de434a86ec3bf077a3bb286dc70f1f7d3ed605d857f1f69436612390970386405286bc30d0d5a0cea86ac0bb04e2039236ac2750da9434e12390d1a12e433e34b8302a19b0594865c65305e143263e0874ca18f1ecc862c799087d430e03380e6a18302e40d685a6a17f078c03390bd896e419c0af50bb80860d7284ac6b7212942e60fc90b78e321d8285ac06701d242ce7c484b6a1633f8c37250af867242b681f815ea15703041e450a98cd211da853c57309bd429605880ab0045428e0a0843ea14302f41e4838d0b49427e02080b6a13b0cec83f80e4a13715fc1399094a133031c84bc24704d942568429093a0e2168a848c051042d423e27b835aa11b04ec0af508b82e211d2844c5170709418683085a2a10f05ec340c66908e9169e178823d04d916862d386810b4142160eb9080a0f741ec841c7530f5612da840c6b7067541fe3748752a0fb031c136507b8d720cea83cc0c72015152e278854aa0ef1f0c2d250758cba11d2839c57d06ce0f22838c7550f9d41be3648758a0c340e425b503f8dfa1d4a1cac367072940e63d587cca0531e0c372501f818e091c805c58b04d940162ca826c9ff3160c1324ff189e60d6a7f7c0e70dd616927f6c7910eb93f7600990228e471c8c384404f8da61e92026c04d009e07427e1c1b50f693ed607285a30dd71bac3e74fa989d241727c1c0bd01cd271e74684e91d2d265e20c8e508fef01047fc426b865209aa149c32705251fd627a8fec8fe70e3480f47f185aa3ea23f7c32520c11fb6016900a8fd740fc81c47e7865240a23f0c997138d1f6e0f790048fab15547f847cb869a3fba3ddc3430f751f2601a8fb48f5b13ac7df41fb83de07ea3d1c34d1fb9069635d81a48f13139c7e141f583de07d2120c1f1048109160f88244848707c412143a7868a0e9a3abc1e11f050dbe1a1836e86eb0d0c1ba41f783de07da142c1f305090fd61a383f486e30d0c1b8437386860dca1bbc34306ed0fc61a383f087f30d1c1fc43f3868e0fca1e3c4ab078d1c163ab870481131d5c04447558eae1d5239ec7570e791bfe3ab86fe8dd71d5c37541b58f5a06d23bac7ad0f111ba63d686e88e931eb43ba46fd8f5a1bf238cc7490e311b763a486dc8e6b1d2439a400d8f4600323cfc7a30f3d1b8e3d186e28f271e8c3c947c38f961f223c3c7cb0f0d1dce3e587728f331f843cc47718fc21dc23e0c7ed0fd51d063f687408f63)) (q (ReplayFast.packedGroup 6 0x1b34298803502020b6c0904c518cf6313e1958cf6874746d4193832907120e3c6958bf309ea01448ec8cc30436339c26a83a323c217f21d1c699038a10a423983bf077230ac7ed8d1c801b305c000800d08220e8c01c91a48747305c68c84f50bf204f41cfc21d045245d45f6413da36a305c680850103de0c9c19481f70e1e1c5c388871d0db61b3429a85330b321abc2bc84d30aba157c10d8d07194e012402887d517da15fc015800700dd003660b8001027a00341bac7bf047f1c640fb413d864e0874113822922ea0b8c5f3400d982e00048da813d1a02140429a8533047e2fb4015800c847f305c68c859905d219ec67b91d9197a0cac671400d982e00040fb87170db61c3c36586af236a340428081ef009601bc1b9857d000e003408c823e801b34642cc82e90cf633dc0de81c50652314c0cf818b001a284a174c4f50bfa13642bc400d8232346427a91b51a020d0c20b8d0d232e17042fe867b05560b348ec8bed0096003211fcc171a32314c15382a919c633dc60b832b197904f660b8001236a00e40fc87170e2a1d7c3a38359027a34ac8ee8cad0842316415082a919ba33ec173849b09320c3a09ecc17000200e40fc87170ebe0d642808533084208fa006c6af06e60dd42be85ff226e1f8c3cd8775087a06bc09e83c7073e003211fc599182e00048e98501007207e438b86db0e1e1b2c1938329047e0ba45ea8c6b00a2476427a8c490436313c26985790cf60cac62842e985d247641538c0685d31664193832905d2014410d84cb09a615e418f8051074530c619283270fe7042414a43a387720efc1d180f3221d0e8e61891c704b90ba61dc823b239508fe357804b23c601bc1ba81db05b607ce09d913701133eac0ad400784ea44543929016800346d46428c9d19160e24044800700021db436586dd0eb20e8c62281f30fe632820f9c1f3236a322c1c48501043a4624299861f18f647645ec8c6f005a3242000cc850112327411f8007236a322c1c485010002311401b83a30ec21bd436e842103e6087429982e91942317463d91d917b231bc648c04b04fa01ba174c599188a0c94193832909ea324410d84d309aa15e433d8c8103160ba40914c91843a31148da8c8b037a0714194804900a22f648f1806f02a631ec1528c81033e31bc0c58275142500066428089193a001c000475d88721172000c23f236a322c1c480010fe6328420f83590eba1edc62e8c7b05320a8c63a8c810b6e31b633785dc98bb0c9c30f9189059e2cd23f9c2a7055231ec2abcc81065631ba000d1b519160e240004007a36a322c64e83890f721ef4365875f074631142ab8ca1083e0d640198007077230441e18c910caf15747ef4557a36a322c19383291eee13d4000835908260ee41df8c97192230442e0810b0aba024402084df004601248e64001a36a322c1938329000200cc0168c1117b201442ab821a874700dc2108358847f46d46458389064e0ca420881f3043a08fc5ec805123b2086c63d84cb09a60e8c3dc87bd0d961d7c1ac8001006630442abd1cd077232421d1c3890a024624299861f0b3232842fc857885d303ec07f829518e908fe280804b071210441a087ed0eb21b2c1b983c30eb61b343b086dd005a01bc7dd853283e70c9c3f082e318f502268da8c8b193a0e2419383290c3602248ec82e117b2084c10a91b9005a005c00c84d309aa31d40f984110be60d64650875d0b6e1edc2ed41f3864a0ca41298c6d03e6012c1c48501068208fc3ac86cb06e60dd41e184390766408c6488c970aaa317211fc3410fda107c31f8ca08113186c8da8c8b193a0e242808693064e1a7c1948c7b0c9213d42f985ef0bc602245ec917500a2087410d918909a61ee43de85790d961d7c11f8025006601e40798c10847f0d6411f845908720dbc1e183e101e60efc608423f87ba01e4210803d188902261c48501068200b402582310fe646240a987b90f7a3114365872d0db60a84154837306ea01bc63a8c81017a10e40f99027192e16ec081870b050a1b242c0823f0746195c17480a10112155a8e9c03923a607e28f1c04b00e1478633d91df865633ea3f4c03502a608943f451dd84b2471c61583bb1a39476e2e0810b085a408a8ecc23522e9475e0fb91d5a1be14c28e9c7110d9a46228e8d0b703f146e619283270652084c10a80192371473e025815300e1473626984fb1fbe0f0c1b951cba36a0c9c1948213042a45d4024801709a62fcc5fc83b307120f0c3dd51c9a36a0c9c19484fb0a02086c0288bf2a38f0c9419491c58ad2026c12951c3805607ea60bc4f7182d4706385870f03ed46fe86f8532a37b004c7c551bb89a60eca8dcc4d50529305e1ad8c170e5d46de27390e103f5463e25580c1036923de16988f6983f03fc8c74c17a36a0c941938329001e00440098025008a00fc02182130436087426984d50a1a0a5460f8c169f77035c7dd4ce18312048a60fc325064e0a541948253236e0ed41de8c1e81471c3c38b86c90de6028c0914c17864a0ca41298c3b18562f3c6088c17071a012c1d981fb07861c3c36587ba99631e4c38b4c5d8b761c2a60fcc5d1a3a32c45fc8c9119c20d0c0f88083009603fc8dc916e982f30ec6058c2b183e30c45e78c11182e0d0c0f980ff0096021c0fd91b9801a1c5a8dbc699038a109c23951b5864e) (ReplayFast.packedGroup 6 0x26b627782408fb716bc2bc477785a60b6c4d646e38c3e176a36cc0f300f91b5e01d919a8747135410d41998a0214ca08ec051221d01c62e09022801b0c94194850280030c9c1948c1700021ddc11c83a3023a003436b8071007200b45ec407180e231bc65082a906563202038c4ed064e0ca4286821b00921ddc10e8239236a07e438b86db0332330c5ef8cd5071601c431e84c385a20b6c597419989da0c9c1948777043a07e438b875f0db60c9c194850d043601243bb821d236a0664261807107160bb469544c3864e0ca43bb82390985066619383290eee08e40cc84c3980e0aa419383290eee08e41958bea83330c9c194850d04360064024800f0eee087411b91b50db234ac1c5806f06b203742088c41026a0664156841309851b668da86d907160aa48ef46d9864e0ca4286821b00921ddc10e806f064e0ca4168827105b618f457146d7801a04741d18cbd1a320aa4627455789b2094a006c11d0746143400682ed1a3101b631e8546801b0c9c1948777047206f4286821b0032005c024800f043a46d40e2855709da00e40368bd518b231241c581f90e2e1b6c03780d701ba003405b831d033d01b601c84ed03f21c5c37986db08421b5c090812501fe04040bf84c300da2f8a36bc15305da301a261c325064e465c14a85c31a7901b6261806d01ae02da2abc32706521ddc11c821d236a322c5ec8c45071600b40a991e30db218dc2ab84210241155e07f810118ea465c64b411d87460c9c194850d0436005c024800f0eee087411b8239236a155c08e84e90dc6322c5ec8c45071600b40a9842523c61b5c1ac46e389d2174401c81f90e2e1d7c3718bcf02a631641c5835908321f6c6314bcd8c36176a3edd19705611b8e274803903f21c5c36d86f30dc6035c0368bd5084a048407f810117c6465c5ff46e389d200e40fc87170db61bcc5e7807109860e2c05b8c5902fe1094092411d990a2fb465e8c5309d600ac0a981f90e2e1bcc36d806d01ae037461280b702fe1f6c08e8d0d01fe465c66c455787460c9c194850d04361ddc10e82390aae32142758bed005607e438a87b70e2e1b6c65e8019002e012400786e3179a01b406b8bdd016d2f362758bcd17bb06646274bcd826a104409a842b1a1a16d416d85da8dc713ac5f6802b03f21c543db87170dc632f400c800f184a03745e68bdd014e05fc24f81350bba10ac2da8d0c97bb020c0428ca7238e341a5e6c019001e06f40e28411026a1a6618e81a08aaf0c9c194850d0436005c024800f0eee087411c91b5083e13a45e7802d0d320d64368876101ae1c642ab81f918de03746084557816e06640fc85568d33174434c869307160efc1dc8c2b179a34725e7c5d10d321a4c1df83b9179e2fe45e6c55d09de16bc2bc825b0cf91da6277861b0a8d1b4601683590dae01ba282c2d1128d140e12e855f04a5130e038806d0716330c06e8c2a87470c9c1948777043a08dc11c91b518f6338c5f38ce709da00e41c581f90e2e1d7c1ac832f083e33d2197c50d05db13c431e82418b5e151a09ec6d10ed1003660591cf1855000660b8001001a139c2728c84801b344c2768c9c8003305c8da800103de00346898d27007204f48ec8c0300960e2c1d181f90e1e1c5c36d807100de3344365871d236a349c60b8d1323b2300c1c5804b01b6037461d825904b632d467f81db179a09c419787d51a6615747ef83c306e60dc426185030a0a04ec12082ed05d63f0a298c7390dbd0e8e601822119a104f667891b51a4e1a4c34f813d1806012c1c587e918ce0e8c32482a919fe0cac66843a399e20c9c11d87e0827b014409e439f889a117a09ec13d077e30ea09ec03b1f71003660b8001236a1a4c193869f0652003430d8bdd0c9213d42f78c31073e340409e83a3071a134c5f6805104350e7e61891b5064e0ca401c81f923a61c44366853100be0e7c27d823b042914c68da8327065247245f9853100a2166410d8c5189a615e2618c21d044e08a48ba8be697bb305c5ee861b236a0c9c19491d905c2085427d8c31073e08a431f8c06873f00e41cf4c3186520c9c17082150996476460b91b51a0234645f685ef04520e3409e4bdd8c3646d434983270d3e0ca42e8864923b20b8410a84fb17ba34045f68229071a43848e14bdda36a00e45ee839f83f2474c3888bf30d9a0e3c808400d982e0004006839f068200e45ee81f90e2e1d7c618841f0fd930c6000803917ba07e438886cd0ba246d419383292392314402891d90436132c26984d5186231742cc8c91863e15e262ec5310a66187c1c48ce698a300e40fc87170ebe46d45f98389083e0d625eec039068207bc1928327065208741148213042a45d48dc91c9002e134c5f182530b6e2f747df870f0d961c2c2aa91ca873f305c1cf81f7236a305c68085010e221b3462885310a66187c1c68ce323b22fb2628c7110d9a46d460b8d010a02174419383290b32314429a838d17da01448ec821b0996134c26a8579063e30c615a8c310559314638b86db236a340430f852919c647645f6802b009601bc13e8cbc847f08fc3ec43a3a36a340428081f70af21c442cc86cd0a61003660b8001236a0c9c194800d0746340468c8501071a13d45f6917500a2476410e8cbd0436338c26984d518a217f40fb8579082210cc21487170e2216646298d0d0de6))) (q (q (ReplayFast.packedGroup 6 0x16ec692840f002601ea251d00d181d048625884b31a4d00fe36f843e80531404348852120ee00fc866802921b6303a01fc03f1fcd00a628085231a5e148483b84ff09fa12f426284b1094612bc01487931f8e1c3c38b87150f1a1bcc3db81211a1a3492090c101083a0fd409083f70bb6177409d861d0ca2431a661c18b0cde3382291c52120ee1a442178d008a43140429185210822109420d8d2f19863492290c6910a0214846978fb98c7e3ee266fc2b7057e337c07f82828a43148c01b8793097a131429045238a021a4425e84c5181e1e4c3df84570072349469784190a43148c82e83590a4242e2291c4bd098a147c2919190a2ff45fc0fc4d5f846a01446294cfd806a04821c3c38719f9349e1c38cde9a4b12c425983871a491a4634884ad09621a7428c8d5f1a4d469611381f8a33717cc22c50dd885e344e348869d06c2344a866c4b109660e1c5fb4ced88661162675c4b109660e1c67546ed896212cc3764cc1846a40ba630c03923a11e4e25884b321b90dd66078d8f095e0dd460a8fdb086a32541dc8c8888af18fc22b46dd8dba1db21bacc0f1a2e31843c9861b09ce10d483b8cc104460dd429a479398c2186c6c78d17095e1e4c7ed90cd044e12bc7ed863f077233b2866c03909ce07e438886cd0a6a0ee48664c61981e115e25684b10866115a62bc7931851303e6c78c0f1a7a315c2578fdb077231828cbc4af096602441db51758852330a870c5b50bb5363e6208d8e8f1300c43c450dd8a0242261c38c8e9b1f42246c74d0d884e3432844d08921b710c46955089877e4222866c4b1096614041c38d20a193441c1e35089877a342a83bc4b10966140482dc3871a0940c61118cc0a01b00f47f3c2351f77014403d4d2f896212cc1c38d2e9f7312b4258845e9c1301141ae4dd3864606826c7c3bd18c1360e27381fc9ae3089c0fd4d6988ca2fe26afcd2b095a12c42f9845e9a6f12bc2598fe69a2f34f468b8c41077234da670c5b519c23eda6adc0f307c134f625684b3037f06fc1f046cf8f221b3a699c4111a5712b425884589a4f192422f46df8f321b7a68ec5b70bb9346625684b117991efe21587be8c87014c3214d138c9240c2686c409205a341e26791bc9a0318fc8184a4b896212cc5254cff89ee41b267dcbb104e62c3267bc4af0966026c2b483b6979b2f3422f4cf58fbe189a668c27d19a133c6864867099cf12b4258861b08bd338e25884af1969338682d85dc99bb04c40cf4cd985960a2c10384de99ab32d421b41bf839e06fc27b917d20da03e2668c6b70afa0784642cc85067932b681c85a4994f1adc19b4ca1a0e21672642d0770ea130fe1c0837f17a7003c265872e8f7f12c42578cbc8f27321461f8cad17a613943c98ca706b11e4e61f84e5082240c430d879319421efa661c5c12059116e30d845a997b042c2044cb5869e3faa656cc1504463072653c76119431c640fc8c14990b00e460a4c41895e12cc617c55d075d2f4e25884b3071e0e245e98c2f1497014c1c04793896212cc8c486ed870e30ba2dcc43f071a189a1b6ca5308fa292a177c66902f60c0a0c2d0dd1c1104fe02e9088817f0c5481240a3a11e02fc051813f007e01146ad81010b6a10440128011077a35f41da846307ee1e5437a8184827f009405f813f03de1f2438b86f3030b06247db413f827e02fc27580a30b6a423c208803f008a00940088fbf0e1e1e341fb8463076a11946b4413f814602fc84784eb0b6a10440128fbf0e2a1edc2ee866f082216d42758025008a00fc0808fbf0e2a1edc2ee866d0bb613dc09f8d610c3e1f6c6b6413f808a00fc08081031abe0a5c6b140a3807e01142ae80a302020ef46b440a3a11e02fc2ae85b5082200fc0228025001e028c6ad8d6903de13ac04290db09a615441a3878d0e161b241fa843906da1e4a051c0bf211e00fc0c2813f188204fc275803f030a15442da8411004a0d1c3ca870907ea0bbc1b680a30f910bbe00784d308720e142ae803f077a372209fc03f0aba04fa0c2c1ef03e2157c6b8413f877a35f205fc03f077a374c6c181ef008a35bc0808c09211e104427b802500220d241a3855d076a118c2dc871d0f1a0fdc1f984c7098216cc64084df1b7a095c6c78083201a090c36480bf0a1a04fc6ec8c850e2e1bcc0918185030206d43a282ee8b73423c01f80451ade040401286ed08223382177c5b90b760bba319c5af0af2134c2ad85590c6626b264ec12307ee1e343764793870a359a399c7930e65325e11191be991719742374c8589ce3efa640c1871f623efa63dc55d076531d62b483b498df0b842304c6788c2182c22c4c638452470a62ec22903f53166280838d00960dca629c2bf0431313e280838d0a6931261ec8382988b433435687410671310638c87c89877186c22e4c318c2e44e2615c4cd09960f2c1c18c25802e0eca2a7c31b0a9d302e018802b1a9d1cc6126817705f91c86081828518163efa122c03505ce03fc12287210e3a1cc4387828509823efa60bc7dd0c4d304627585b703f20a0c605c72d0e1d301e00e82529807435c369874a97f3040c5fc4bff89da00e47df4bf98b760fda5f9c6b30c460cf45f6c7550fc91cd639a870897d71d5419e4be78d660cf25f1c10b02692f7e23283f697bb0c7415a4bd9807646b25eac013003a02da5e7c64705c5) (ReplayFast.packedGroup 6 0x3fae73a841f1d053f9e0f583de9f971ac47e3c1df096d35a674e8d691ae93ee609c90bc9f6b0f4402e838299ef004467b4f8580961b427b1c367072a10fc3cb876e9b1f44fc8b883389ad30e2c74f4d5f884e30c26adc68f0d3617c42a1864899eb0ce467a874e9a6f07746394d338eaa0ce2697d069096d34ae1b3843e9a4f07946394d25839203e2639c6b9210631ca690c10f081d346630086269a270a640cd4d1182de0c02686c6af0c0216743138d078fbe1f1a682c7a90f861672680c6470a9933f6134859699ef005c03c4cef836e070c07c4ced83ce066a675c3cd1fbd339e029838299c7079c07c4ce181fe115a629c4cf09960afc629801905291c862dd872099bf403c8b4470189521c02667c1df2085013e0ef804e998f09d47da4cc383b642d2149c4dd05251b8e27186e29983105c6614c8180623202003c57f000d32ee27291d29973076c8784caf8d6e426a416c507105932ae01881f8993700d40fc4375882e0dd2204c4e50811325623f9142991f03048724c83862e434a63fc1e121a9307e11c8c1e8d3b185c34e4c0b8072302a185c30b22b91f2e18c87ca98f3075c86b47ed83d243da1a0c3410fd91f560f887d48f9307bc3e44c738d723d8a216c42d22f131762578f8498af02f40f08ffb20fe0382620d14b043e08b46c04c3989ca00e48d24c1f89e218f48234c1d8a0e142435242bb8c020aea60ac317181f091c177408f811e022c1364bdf82e211ca5e6c4d709a2151a525c1c103720672416c55909de137a3f4c50f07051efe02b81d08f27452c3b5c22b0462453a3b0c2df05c2085237ac4b301920742376c1dd02b51b7e1a585171fc11a7621491388d2320b426f465183ae07840ee88f08c8707940ee89ee8c3b15f405e87530ea21ba43ba87c32142039a2c6c58d09bd169e05e857d079115462e185fc8a6b058c0e185a68a470b4c16889ee88b71ac489b44578b6e0a0a204c38920c90dd60808bde839712b4258845b06ea072c64484e722ea34442048d330202115c61485218312128e01a8fb103f1115e0e58375191245d46888035020207bc2518bf108ae1c3c62e44578242012c2578fdb1a160d0c364808704b232aa1b6c36d149910260e58375206232221bac42f1a55072e290840906ea072c090838909ca34cc01b810106b21d8437a871903f2115a290c4ad0962116e6768c0e881310241138375039604841c484e5182a363c0178d3302020d643b086f508af115c09144098a420a94204445783123052204c3750a42115c60781011a6610240e58121071200dc27283590ec21bd42918223183a116c65d4523982a116c641452198fe10241118cb88813102401c81210712139469991d08813072c2048c1488b7061c091440982420e2401484e51b1e00bc69983590eb61b34673853486eb072c090838909ca45d461c8d8f005e34cc1ac87610e320dd464d4387a26e1e5c3ee43758f12333a0e5c12122ea0dd40e58d33006e0e1c667838909ca0d643ad86cd005212b4259822d0a660e862cc83de870f0dd48ba8fb919dd072e27284ad0962303c3df84570866072c64d437582420e2428c837502420e2427284af1a6600dc08083590eb21d843c686f50e32048c7ed83a103f232541c38d69053e31e21d0c3a118e60e1c11682a518fd0e8611182271972062c1528cba870f062c64141cf83de1f247fb87d4839733bc113845b23a5053e3b587168243048425884b32111048669584091a4a048469785b503964334015822909ce12b4258841103f21c543db8bcc8243102469281cb219a08a427380290a3204846c78c0f1a661bb41a390cd005607bc25884af096610cc22b8ceb04762acc5528ab103f20aa41f7870f070e1c2c19585510742465c66541219a66073c2048d2503964334015822909ce46c42918121183e07e40a7870f0e5a1e3429045238396433411481cf23620a6c6754409881245d46974409896212bc1a78feb024218743218411084a10248168d070a45190e0e590cd0452470c38a87b70b6e139c68c461d8f7e303a291c4b10966416a1b1c4f906c514862dd828307ea45543029062839f040407f81cf1a4a17340904387896212cc1c344ff8de233f227ec22909ce46c400487e88397292c0e584d3099612bc25984fd01e61bb41d7917d1a420eec68244fd895a12cc1f041cf896212bc07d8101081e34920e5c643191e072c0908d5f19d6089c27381ef19c634941a38643005214640e78caf09fa341427f86ed1a6e34842aa90dd1a5e16d48e044ff8c8613f468281cb0242357c675822709ce338c6928519006207e438a87b721ba344c69784110c3e438227ec64309461bb41dd8c411a41128e25684b31ab5073e0e581210c8601440e78d8f181e1bb401e8109011e008c1a48d0519ee0ee469041cf8c8633dc69081cb0242357c675822709ce338c6928519006a04040fc87170de6073c682841b024605fc25183bb18ad128e01d808f1f95073e0e5812119c634946af8ceb0a32073c86e85b51a5d073e1a4822709ce00d40fc87150f6e1c3c0f78ce31a4a0d1c014870b0aa213dc26f85c31a5e187c20e85da8397014435081cf03961a7414084a30596086c13684fd0232095c15544fd9b1e096437644a38c86330464784a3046a014425884af09ce00d4663822303f21c3c3968cdf0b66)) (q (ReplayFast.packedGroup 6 0x494c09c815f20d21bdc183873716a645a483b902496731cf402f874916820b3416e91230d6615dc02f8fb507be0f4485e86291671448e93981392246297c8f08bc6a2831bdc39b913e96831d2439e8a65178a01cc02f8b4111d61564926922509222ebc24b8bcb0aee0c7c2fc92710b193f3618882870e612d065e286b9059a0b747dc8b409f6b04dc85e47498e7a01cc34b874903ce02cc18e825d244a480c689d1d903412b7e0b78d1306011d2639e855900e6017c2bd869b245e1d242bb831f15be4934912922301e649e412e4adf859a0b748a092588e9348bc16d87488deb09741568097058a1bd23a4c73d00e648fc56f92250ab249342c880f3245e1a6c7da83cd0af213dc27a845f08c2052c7e68749060a34dc91685291ef6387a56fc73d245e017c2bd82cd05ba450493a82732472478c56f5259a45a343492c514183ca34148a0925aa4b309cc56f523d89ea15e2917d22f247a49649335279a4c6007c2c692778bce49c614582aca4b30c7c34b868f0922482c92c5267a4ce48ba935c6a30d42043486b504b8d461a8493191d9209541de0bb9076a46b1adc19c51d9812e498a89ec6b306711cf62ac85ab0e7a44ce1ec924c9a0f14a43578d068e7b117c89985ab247e34942ac857b249a08ec06483d124c218a42bb82cd05ba1cf2899c25b0166156435186970d421a3c2bd85ab01da03d4926923f0b220f641e8823b08be118416691d908520d3c087867d214a081439ec73d245e48e4359913d061a49c491a473d8e7a1ad493c925524ee44cc92d473d83ca49ac93986b30e7a49ee4c7849713e949e60f28d0524cf499c91e52779712125c5204a2b861228aa93ac273163949ce5a18a25092e2cea938c2731a4e26dc58d8d8f15bd33d63598cf4a4df012c7e7c02b1f9d40c63599030a4db2e1416d89d494b3125423d8a58a4d748bc91e84971795499e1398497164548d691a92671a4e49a66c78b3aa4cf44bc9275265840a4512931c56304a549860f380b301f1497e287837e9a4b06e46925257a4ae27ca92ecd272459496e1398adaa4b309cc585525784e626ea92ac2731361494e0eb81dd131e09cc4c151d998624762928c23b05ba4892314c69b0c51493e92789ec8c531134314834f0b19493e13989b685270814149524d8a22165a916d22d16fd492e35986b71709492651f924784e6283a922cb6f04e62bca921cb7904e62bd2920cafd04e62e1291fc4ef23fd48f650d827314c948e691c8a5ea4771ab45e4523984e6285a91bc6970d1e19f2912c6a30d2e1a843479224a46b349c5e252338ac20eca918c0c907bd48be5e28273163548b61398af8a457023404581d0a453003c00880d480af015c1c152279a661e72912d02b0435488e14380bf24430704165521f87d2458a7e6cfcd08bd487600e81348b730b6c2dc521b869e458c47152198f361d4a044c5ff0276022431352178baa472290ac4b507bd18a6314844c9a230c4c1478d10a4270d9c09d90ab0f0a1be43b8879902b20e4c20d843aa423143c7da478786ce12dc3c390aaa3fb075c1868ffb17da47f2907c4d509b2165a2dcc13b0bfe0774359830d1ff641743a787990fbe16e2906c14b08b9472609c86012391482e2fc867ca4130b2c0a38216a40f1e648a952058d6244ca901c16f0626410614383008c4b41043125201870630c28ffc5070a8d16362c8858ca397076c8e551fd8d52175431151fb8d461a847cb81349f573eac37651f98a520d4c73a4c17982e44e268cc5291a3147de0208134a3eb0d3c2e684dea3e70a2c1654eb99d720e2c75a4c178bfe1e5c60b462987fa1182312c6290cfe18928f8c5ff0c4d3106620822b22953d566e48f55071e3cfa8f7c171081947b606a81d0a3d7070422651e9818243160a090c4a3cf1ab48f2c13b20b934de16d8d36a18b0d9c30290c4a3a3117c8e88460a3c704e48f0c30d20d1477e08084a2a3bb109c22651d98d363ed410d80590899474e2978396a3a30fec61851cf80a201e26adc2e11ab5472e0339178a393022431151c78ca6440a8e1c58907c14706166823aa37b007400c80d4a36b0a1c7de51b18d622b5236ec6dd00dd46b614a82b09a1b14a46864d078b3a341c31451a5850e0aca862d0c50791465e33f8d2aa323079c37a5025850240928bcc13b22723f267e4815e8e930b7415a43958d5e14a42ce8749072934661698d18a27304ec89c5175850e02fa8b8ceb5044237128b4c1390575457623a846f02ea408a8a7c3b91ba1450e81f86eca2730d9c2ff843ea267077c39e50f78d6a12da878c11905020aca866c52921993abe1c7838d1d5d43960a4821a9a0b14a468250dd9f2e0532682c6b51a0a12da86dc6b92179435e08881d0a1ab3eac0af50d3a26611827e6c42b089937fe0158c63071a012c7e64dfd82be3eac3114d479a8e37f41c68dfea19b1abc3f850c7807207e285cc01900f11d263a487cca16b078c25b8f8901c142be0eb830d1ff53f9e7f380f8834f043c20641618c521f8c37e815d82c2069c0ae50a1a08601742ca87e8a13710e422f5089965a0b444ea507782e63dfa834c6b320b92a0e4d382d11505418e09a82b0a0bb0774857505b85ba086a821c05d042d3eb63008fad1971363e35981dd1b1d40c60ee8cf4967304ec09c8b389b9b37346ec83891b8d40b602d84490709) (q (ReplayFast.packedGroup 6 0x1444912859700ba18a292ac7510f86495435c85a3092a299292acbc524731adc2d152218d66488424a92390b3e14a424d8b6ca473126c5d552219a4e1acc5118a3d1a32297a5abc1e503ba075c4c64a2f96ae0c241868a2e96af2d5c1838a6287ff11841ff845ea3b3091c0b783170605471e18f8247051e41228a0c84f0936233a513ca2705a2264289bd26b052943be14a82b2a1ab179c9104b5b863e1a5c34d80232442179c14882b30216173a59ec52316790e5e1cb883494672d6c184830d14652d6e534830716b52cd64f082d1166942f685e82b49f870b445a24e219b6603747104d1384fa499a56fd133122925de26782948a9f09c44c1404f82ce013a0d9c2dd216903662d581b30356036458f89b915be0c8c689897703d2153c0d091d904b9344e1918f6d20364952682c13b21aa44da56fc0d91a0a07a40d58f6d03660c74877825d0ab22b7c129801724a613bc67b92509a0b03640d9831d04ba06ac4bb8b1f1372344c6828fc3238a47649338697091e11f40d1847502622e9a7e1c0d9035626e458f869724064952682c1db0af634144474d13835603644dc8f6d163e06cc18e825d1f86406c498920512ee07a42a78d12a0371a8c34b86a10d1e0b7493b902b24413f0e06c831d036606ac4dc8f6d163e2d048e3897703d243bc4988adf20363f0c4a850ef83d206cc2ac831d04ba1a8c34b86a105ba480c12991d9012644ac0e882e9058a0ab280dc1ab01b22c7c4dc81b3238e25dc18e81e916823db44988adf1ede3f0e1848d8e95bf1a5c56f8d11105a473a2fdc13103450986267925281b345040d981ab1eda3f0c0d589b904c245040d58b1f04fa499c16e90b503b63db434d82db04e22864576849d061a2c247fd874b0e7e0c2c2fd8281023203627b1c5ff02763d8a06ccfbd059625cc09b84a901b109860d58f6d228206cc1308fc385ba0c7c12e90b50ab215dc1298011003a48e2130c1ab137245045a081ab03ba2c7c35982dd216a242c7e18915127e254416d8ffb0e8209827e1c1ab163e44cc16d81ab05ba42d458f869b21dd09860b286530af61a6c18590cb050209847de82cb12e604dc25485ff1f8517ee16e830b05020ac410385fb0bd2406a877cf6f0ca6242c0ee86b31ff61d3c3a5874d0df21cfc3e0830b050219c416585d1026e43bc158514183564504182927593722c7c6c78930a28306ac58f89b91262450493a927924e209c450c849b161149e60d58b1f137224c48a0927524ce09c450c830d1b1d49d62bd82d51a1a223a8a0d275035624544dc8b1f126204e416a8d8f061a2d04938896b02364504376527583562c7c49889b905aa15ec6868b10a4e7041c09a4d8f85aa363a92ad20512612b862f382b292632b8449851e1902e09c443b41b38b5606ca88ec03b016d2fb624f848909362ea2485c309061a242a3d8cbed226d06ce0d592551eda1ec40d95025889a11723d8c6970d1e0c8c33e85e70a2248820d9d27324aa06ac4dc8f6d015a02d48128697063a478416682dd04b22b8488e8b1f0c02027c2bd827d24ce1aa444781db00ce32e437b86fb0dce03840d980bb0f622bb2939d255035626e458f902516823db405680b50d2e0c748f082cd05ba096488e89310af62c4468689510612363a92cc27d24b149c634b868f241548e616e820709be0a2c91c526784e22c8292cc271161149560d5902524a9495e4b58273126d49564c28bd924a1494e2ac8578a49f0c44181523985560ab42f48134a45f079425b52218ab2478e2bb84dea3c31a6c93291cf8476014491251c789262d02570c27d15c146b69358022a35700ec8e7513384e6241a08ac1150819448e6d9838b1e4900fe3028367028200fa85ec311235942d634b869b0622412e14392210601252e30082d319e9252601d8078926324c44a448f792960b6c47b494b92020b444a550258b5248fa7dac27110d92b861388ae0926309cc4984f678d62019c85f81af21692d064a1827312f9223e13e888e96233d9c4ae4973962225cc49c4977968225da588c27116212d0613e8fb4962309f45884977968225da4b9c27312e53ed61388b189ecf09cc49a4b1f9f6a3d9c1388b1e9f6b3d9c4bd49b9937209f413988f4937323fc13889b89c670c441594b4184e624f259ccaf904e2256a4c2c00f2355223e1388afa8f8f0c7412e4771863a049c0cd473d8712066237ac2d313091a661698824835716ac0d5439785a2223a0d5c559249a1cf40d586f50166079c91f805f0af60f641e68397106605b434c4397a4ae493c35892550a5216743e38771072e272e1dc8749877e38ca37acb3903561cf42ac807500e615ec34d8749249e495c0f28b41131e20cc4e582cd228a03cc24b89f50aee493418f86a30d3616348f985e703721bd24e5c98f092e27d4693830705ba488c4e54b419a0a49520d5c1ab1673156489941ab835602cc0f38697063a09743a492031efa412a3a4c73d036301cc91241ab96821d2439e855900ea01cc02f869b167249342c8922501e606ac2bb831f24460974931801f24ee137a0d5c2db0d661a6c7da88e514be2f1c8a29253061a3fec7e690690e962d4c0d781ab0362471a7dac69b1f6a0b2c14391f3204a0c1469b502584ba498c00f858d09ea0ad408c8cce96732d0439e874900be0b3416e9123063e2ce44728a5f1676) (ReplayFast.packedGroup 6 0x17162e485c50d49183e30786a50b921132759c4151d654bd627b872ea5e731ec7ce80cb04d94bc62868218a5df16fc2de86a4a5db08d403e47b183c21acc3d8833ca5d704a40979050a5d3049c09690509ff303047fc52e789de151a972c6090c0e137a971c33d035e1d3c37c9116a5c3078416890fb19714b7e2bf9016a3c715bc8f152dd85c208ea82bc6c120ae181c2f08648a2bf07848af52db83c2019413b915fa2be039a96cc27d20354b5e09d85ff0d660cf43a786f90f321f7c3769153083a188a88bc1db222d40fe81f901aa5ab1ad48ab52d38a8a08ea968c3ab07a94b3e34385a4a59b0b6c7ea4a778afe02ec7f7491b923629dc138892aa4af496492b52bba5762a5a92fc37f24be4b2e28986a4a59330742a34b11911e2c42891d1231e59246e13e827312353d86209841f1ec14b1e0288022a58b24b413e8ad48e4b078419d45238afe099439285229ebf3d7c2328f60a1c715fc2d1872504c9148e3578522866f160c871833704c93cd68af80e49b733cd479d838f1b714b0e2868546a58313542a343958afa0e5295fc1e101c241fc19c52bd856a0aac2e18294a5772ae42948ab6a57306ec0e180b319da1dc40969160a107079484150938a8214ec7f043378eea1ca20e5c1cb1a2d049635b9093066d047e0928003023d4ade11b8d009e1b27e41398a088a0f040407f8f0c80db141c03649fb861227ea95ac4f70af14a8616b82cf1389299e1848a66a4c709a493151cfa542473a67ecb83061a28f22b1c56319f947ce30891f2a2d30b548b450ab8b0642aa688c6631a21422e32e908aa087145c8214ceb8ac233aa864c4ab219118ce2778632a5673b8c76e83891dbd287e50f90f6a143144485047e987a21fa28fdc5a923f5471e16b82d913c11c6e009801900f5069e2ba81a6846708cc38d874e9cab235c46f83eb119919ee8e3900e834f15640d392b30cf640dc1ec8cfd04b92bee72a827904de2bea959c6970d1e0c7c33e52b189ee45f2931c05124c548fe04c846902f940ee5748307142506ae91f81ab20754abe9578e59083e3942957c42308423bca956c26f04f22c22955c2d913dd4aa60eb928ea54f031c07c52a5947a0c1c5a452a38a22085294ed29d20352c96511830716494a86137827916311c8e2aa87230fa94a7e55082db13354a3e947901a97d748e435b81dd17d61f3a67ec51119f94a76838859ea5374a3c84052999a960e3c70b52979dba0e3c6c8529580d6057a6a8cd510712355a7adc38f07163d6a949c52f0a5a2eba948c6af182d4a3e8389238a0ab415463d528d883e104c6eb528b9af20efc6a252899bd6062471d528794e209cc55b50b797fe13b401c90b6a4ff082c1714ec3a4fe0b8a733c4e91d85398e72e8e670832398a837c08720dd4a1615a90f105594a0e15a927f857e0aca93ccd99039e3572931c511042d49562158be2938f271c27584ed1de53cbe92a842508363cba92acf25083a3c82928c5b50b6e368a926cd9d044e35ca7c2ce8f1f0a3a3291fd03b083a109477752218b6a17728a8c55522a1069e2ba831f034d47ee283914189de15220d3c1a72281477654783071411473e567827314e946a68d4827904de21e28d4c86504e6214a8a0c6970d1e19f481bc5f92351069e2ac81570d2e07ac93892370bee179c2f780ed19d60f6490881a708de0d3c94141a7834e40e4807903721fb30c422e50398ab2493277ccef91b3a365c1c48d949df33be41c6838f1dd539565378273153d32b650383071519173601b84251f5104562e6811496b71b840fa4b3d9dba3b7c1c58d90944f0c1c44e4245810e091250fc6b51959252e1688a1e8deb075c4a546a388c21a868ee845e8d33289c16d86f48a4714a42d243978a462cf416d89c4834f1a8c35081a683631a641cb415782ae39540d88321018e16542c986970d1e1a6c059926104ba01cc03a8ce704922d6c33e8f7d069e17bc8124e559caa055c18f826904b9406e35b833c8d330b6c34c42b98c020ae272ac157018e164c2c580f301ea0c7c05880ab24e247ec0ff820116b6395417085ef0569395634b868f0af648fc8a0823b059a19f42e88e55116621044138881114e1adc0eb927e9cab341c426849b1199265e07f8c1082af15d40ab41b1864249c20d5c9971ca9055e347869702ae0c840d581b08c5340e42d0459783ba05620d9cb3b05a227b20d8c157016606cc2bb81b10b2d055e34b868f063e055c0d5c5ef0cf9055e2bb81ab0b2e017c8be80f30c520f7c0ab81b3863e09740d9901b003e498a0abcb57247e15ec8e782cd02ae43f435c9083a1063f5287ed0fd11ce22b4686888a8c530c7c2bb859701e609748be81ab07b23e740c245978ab214442cb83d9247e494402c82050c52117a878c1090269055e1668577063e15ec1e181570d723f543a887c30b4615ec1668fd524aa15dc910848d24f1055e5ab857b21fa1adc19e874f0ea2495437c87390f86167c2948b2b13a6163409c91690bce43c40ab50fd978a2cec4f686b3027243f2910c2cd0d2e1a3c2bd867d060a0a8c5ab86b3067a1d443e1874f0fbe488421b845f07f62962718c38b1c614a0e28884dea5031ad4830527f8236472293ec1e520f71ae483d52798bce17e42c68b908b3f1adc2cf526b8bde1922933c68305e1336616e8cd8a44b0b740a58cd88c53))))) (q (q (q (ReplayFast.packedGroup 6 0x63c383d37d1055063e0b181e103864dec0b888c9094e1c1c373809f031e31fc13e8871119a0964805537b86960d3405d80bd26f5331e88588c9198e4dfe24388d0998f20ac0ee937f119607a40cf811926fa4e0488588c9094e1afc9c2889702d24e1c0f9867d0d2e331a0f9c1dd06960d3c0f94cc7813e09642ba88cd0166204413e8cc7031e21c405c826ca70f1adc2ba88cca70b02fc32f82a10cf94df61a5834f027204ec9be4f9581a63e529c1c28726554e060d081e911964dfe88591c988f623220f9c5d10bde233c16d91c903e64df64428c31118d4dee45c8f9510e14de6306905924114dde0b58127033d382685d8e09033910ee09d86f90f321bb420b843a8a6b0c243298534a6474c8c13647418e8242ba9a2d04300a60d2c03e807b018e00f47b585171f0240141ec934505be095c941937126eb17a42305345a08604fc0298f8102963dac802807b007a3e04125934504ae13d494153738d4a119c9b5537189ea4d629b7c2df26554db61e58c7aa6d71714206536984e229ba9b3c6bb0c9217b422c53658926123455d536388ce10da9b0c5590ab61a929afc497120947b691591ec98a3132c62852c584f24b129aeca9106122b629adc27712f94d2e123934aa6b3403c26f855f04d92d6618e81a291ff23fc4d34a678ab2157c83e4a3194ce28c41868b5894cf0c1c5334915922a09c450c5357863a0aca7e4c60502763f2485148ff84ee23fa962c8f304fa269a2f5c5e10bd6137a4bdd2c504f209dc4bd535592d609dc55b53538652032c04c81d0a6a309bc13b8936927f09e41378277127d15462a882aaa69f032406183b2a68b0d2c28b93451f014d362e0930ea69302b45cf53478b1603629a2d1f309bd31862768c60a68704ec7e49164a43f0f2c7b551d998ea40141d8516b89aa133c2a34c2b98560f2c397800f002246ec1c150f387863162873d21f087941fe83f80e28a6304e42989168a1ab07540528cc69ed30c1c8424dff85a209cc94749f385a243aa4f7c2291bfd273613c827d125d1f6e27787da82af43544e68f6913e6439c41a857702ae031c136855f04f226a410184df04b243cc4f7849526862642879c0c7065212b435f83d922d608d47f350e79ed24d244f950d5863e27320e5c1cb25dd12c625890e69ed315d44e6c9f7139a124c4f749e18b8e0a524e6d0f313ee43549a3890104fa27cc13b89a9106a3da44e6830913c13da68ec8663268927860f48157120209f44f982771352078435686c5095a20d44e689e106720b349a649e18ca6055c41a874b0e7e14d424c81a1033e27849758f68a69b0ca48b593458406429a8b5d2ef0b8e0ab2879c4ad02ae0ca441a80c703d609b41ee89f321aa09e44d48249268e02cc8799260a1ab0c749a3415782ae0c142c589f30af6435448089eb83c227aa86ad0d5034e27da86ad345063a055a321c4cf0af1055e32189f702ae4d124f5c27d2535055e2c589f302ae27bc32189f70d2e15ec8ec89cd0612435413e890101661fb424389eaa1ab121c94d89eb03c205c498d89008cf715dc33d46438b261a5c347883521aa19f20abc157092627da0abc157092a264434b868f106a19f427a916b201e27845ef847913d5055e0ab84b5060a190a9a5c31104b9055e25a8156a69309f448041578b1627cc13e890104f226a44f7849302ae27da321c58b13e615ec321929aa68f27dc9a2c49f13214d0e06381e707be49842ca807300ea05b43b89104993b0c4460740e9820232042608c9c81c7038c0d480e8a59f1abc3a787510fbe1f0c9678626a0530c7c92945a783c209f405e90290b4d43a6183908502ca43a29a0c0c704da07442c98f9e9cc73cbc731533f822a30c20aec15d21f7077487d533d863a4c6a141c10305054cee0818c10a67315741da52d783ba4b5a99bc53f0a86137a86ed0dd03a14cd634a844ca66713b42738f229ccf139473346e180623efc37080a6a6630b5c4f9532f89b613442bc532d89a613342a350d7864e050c86b932b8c1a0b2a7d5c6b302763eac8f8454b8c7a152a994c1dd03c223f28f4c58323d145fe275917f24411076080841d0b6a0fda993c4f723254c96273822918c6437c6275323a086034c7b552d5a5aa3f5c96c532182e24c7e0f4819ea63b0ca42c986a4a637079c05981a0a6330a7c7de417582f205d2981c03b26054c5e33084df075211d28fec2d323f92f7e2df85c117bd4c560bd866906014c3e1a684f5261d05d60ba80229f5b0b547d650a98cba11da5cec17b2151199625584a717391986330866509bd4c4e27584150cde488261dc411187548762ae8b9b81320ed25c6c4ab094e12945cd844f17192e7e008921c973b2e742ea8b9ea623156c2ae846ea61f157426f40878956129c0438555074d4c3612f91b2a617006409a530997aa04d2983c4a7095216d41f853058f12321a981c0910045468e25584a923453fb67f69301894e12a408083f2a5ff012c1b842838b760a0a97ec02700dd4bee38c8c62866f030419b472383e21c8a97cc3270c1a1a92853c56d214d29de13b86b714ed31d604d8c74a5ef0f6c7b5c05d25ed3b3e30586489d733dac10d4eaf9d9e3b441c68d869af735ec7578eb8a5ef145c1c14ff79b0237446ab8d8d09d600c43ea8ff71f7d35ee6c08d79071235ea8c1cd45014635fa2e4c4eb2305) (ReplayFast.packedGroup 6 0xd9c79f8f5501e60efc7174553800a116c9cb88e10d7248bc3d28783099209cc47583db191e230a264c45b0d7248bc3d78755000a20d40ef833b1faa0c1416681b10bf24e44156828711410f1644080671011001622d857500090aee0ef8d2e800b001422d83e7034e4eda002c45b0aea136c26b800508b6134426e844f0d2222a49cb88d311ae2f3429482bb00360d2400a834d00f20f6407988bb07361d247a442bb88b6113c4548bcd272e234c1a4834d05760f6445d839b1eaa37441c58f4885770d34409938900ce374205fc34b069a4eca002c0052792207c22d9397091220ba002d3c908b64e5c1a4834f027617e4002884903a602fc37b843702320b6c0ad40bf88b64e5c9e480051092074c09d84a90e6e1e5c1e286d302c6059444d9175017e222414082d505750f1622d8005087202e422f939709a20d2c1a688ab227222f41eb83d5205249c2002c45b0bf204ec9e485ff09520d2c1a6909b000a132440186b305b641a40af9343060a1bdc37c87370aa61afc938867d0c96197c3d9859b0da602e41e283d5112a0c1c421459b82ce20fa2a9c84b102e059c38486d28993001484d845b05b604ec2ff84a90cda104419f86b303ba057c6fe93431f5e1bdc37c86fd09c614043cb874f22a60cf41f792210fa21f4c3db86cd0b3617741c4855309921ff41ee87fe8aa7006c1a48015069a19543d985531b823c7c11a807a8bbb140419f8199043a3fbc3fd870b0caa1ecc2c088a48b371acc2ff84a9067e14a42cd87b50caa1fec2644005a79217fc254845b0cda104419f93cb0dee1be437e87970e9e1f8c8a9916507de012c9e680d705b61acc0ee833d0c46189c11784e30a020e3409e85dd0fa21f5c3e986db0d9a01bc0cc80050afa1c2c32a87b4a79b1e5c8a983ef22ca17fc336841110061acc16d833d0c46189c11784e3071a17743e986cd033209f440653cb88b617e409d8349069e0b6c3768119086d20fe0b18169107e02fc8ba828122d220f209ec4e3027a1eea9e4c45b27230d241a785f927214f1e0f380b3254d4efe2bf857d10464e1c41453b187123942401c1d303b6200a90dc311050e0aaa3c3c5830f0d3fbe9c383db2351228e13d8fee88b7116c90d88a310964ec438388dca763116c45184632761228e90d88a3277e4cba9d3c81b118602ec9d35109862644229e2c4a9094e234a9e1d25307a94f06414813b117511961a5834f08ca372a9c4c4dd09a2136c26b834f0d22236440988d711a6019c29493889eab0d241a5834d1ea94efe9df83dd10061c1c2438814a77f4efc40f8707090e20ba9dfc0d707ae006c00a8079277e210c383848711794efe9df88410e0e121c45553bf86920d2c1a68067277e0d9c6df83b91b914efe22788470e0e121c46953998736372290dc45b093e23a4451c83711de0b6c35988a3103a0f74476844f116e236c2948c1707b22312451d32f07ae231441b88b72396113c46d4709817a02ec38442af850e0aba358c34b069e220c61888ba88b71ac424b845b06920d3c4519391103d228e22d8349069e228c9c8884ea13712d484d48a391461be43d38fca9147116c1a5834f243630c4451521b8362077c1a4834f086e0464098815b027220f2451c4b508bd1ac622d8349069e10dc098849510a1116e249845b0e0e11ec471445b892623bc41b85d110a21ac40ef834b069e0b6c451862308b618049cc48a38fca1d5423f833924360c1c451487386960d3c4358c3110e54ef61a5834f10be30c442a53bb8d721ab447453b990ee09cc4724a27944e212a142c5bb05094ede1a5834d276b0f7c1f393b381920f528c0c6ad22bd42ae1b390aaa18f1adc13985a48e3f15f42bf8709917e4e1c43b46c98afe23021fcc899173a234a0e3c1c70d490fde27690c6874b431c20c9180850b040c17382850e3e401a1b5c4a9094e0fe21b4c5b509d607bc01a87c902021c3c38c878d07ea0fdc1b4836b0e120e9436453b191d24ebe24388dca75b069c83e53ab90be0d9c42d53a989d21b429d3d38710f5321635b880f100215f40ee8c84a733224461888daa1530d341a790a8a7274e4c9cc885098cf1164633844ca74b069c84c53a3858608629d0c34d069e224c5ce88aaa73f0d2c1a781390276222c61888d4a73b095c8054f5786920d2c1a78f4308263d5a9ccd39911d14e6e472847f11bd4e6623f88e2a72f0d341a78c8aa72b095c1365393a726122c24b88dca727212c23e8848a72304c421b538f850e0ab29c6c349069e3cec2098f36a717091c12e538988ca37529c3c59506960d3406983d4a70307040dc819ea6ff123424088dc998f06dc010801b069200541ee8cc71006210403c881f026a019c9bf8417082635929bfc349069e35ac2108dc2a6f70d4c8e49239090222f291cc3670902234a8e4c34906960d3c7a084171ce1331e383857503e531fe24088aa8e0f05c488541f38932120447141b7908a063e66381711192063c2ba937e831f063c0ee882a831f331c0e188cd239231fc465818f034604640b888c902de06dc0b184dd0042006c997923910220f6445c839b0d6e1c1c0608871254e406441581f303fe08d414a82ac8e0f1c1c8645239998e058c0b888c9094e070c46691c926f61c1c0da87cd04fa48e28e4c34b069a15ec2be83d5117131fe66381712391063e0598cc71022)) (q (ReplayFast.packedGroup 6 0x114c44384a902761b4c0b4816511121c1c41e41f3869a0d3c5ce82d103e622241318809078e21ac1fc888b0d720f148bb445b9f121d5a1fcc2d103e60014229888704c60f14404834f069a2e7444483c710d609c400d801500f2115444283eb1b350f1e002801b002a0d2c1a6938711060f1c22983c5110e220403c836727310f1e9c383e084c70d3c1a68b9d05a207cc44484a707f2077419280050042006c13188831eee031c80f888d078e222c256845303d60534443888103a204ec8398163220d0f1e16881f3069e0d345ce888904c6220c1fc8f77203e22342be81dd21ee1e943c1839b078d098e1ec847b111507ce131800507f20b5c1a7834d173a0b341a593830382072422d81f30b3642d41ea880f267a22f445f847f1085166e166859b000a4e0c0e4834b069a193c407459b800a0b3430681ff24460f64462886f0d5a0f641ee88c104e6438a0f9c005059a0b5c131845b0c1a488c1a7834d173a07cc2cd864d1029166e13182cd000a183491182d708b607cc22a84810b3519361ee932e83e700140ff860d24460d2c1a78c3103ba0d345ce82e52776193443a88dd03e61e1c9d0464d800a1834911864d103a11f440b464d800a1834911938303820d3c1a68b9d267a4e4a22dc005059a0a1c9c181c106960d3c618834d173a413c43088050c9a116c364886288b74e1c26884d7002a0f747dd88590a92116a131c00506960d3c61882d7069a2e7416680d704c60f0c3589383050e07040ff886110be01dc386886308aa216442e93ab00ce0fac6e5470d869e0d345ce88610d9311fc41c83130fdd1ac6131834f069630c4002860d07f20b4417282cd209e488c358887303e6236c38686ad0e521eac8ab88d508aa120c46346b1800a183491181dd069e0d345ce86c927761ac48ab87a51fc61c3443a847d10f91c361388ff88d6300143069223270604dc06b834f069a2e741a58c31278a23748f088e90d62212c90d81310906232a364c0d7000a0d3c1a68b9d003600541a584550d9221d443883eb00f221b403383671b951b26002860d08aa0a1c9c181372446035c1a7834d173a006c00a82711ff21c9c7f187990e961b243928305055a18f436ac07904751b2633f86ad087a238c1f588d084c70fe416b82cd0c9a00141a5834d270607243278005050e4e0c0e081370c1a488c1a7834d173a0d2c61893c503ba21bc45e88c504e21ac4421831305fa08f4131872724361be408c815900ce2292358c167180519369c386b087f30b5c0ee82d107f24e1c32680bd11061ac60ff885a8c9b19341688809069e0d345ce888901720014010801b0d62222c256845303d6053488f848910791ac632682d103ba0fe4404901f270e4852326c2d103ba0b5c1fc82cd069e00140ff834d173a21843069223090e21a222dd3ab07363d521fcc2cd000a0c6c306845b24460fe222dc0b906960d3405d80bd0c9e21ba1fcc31b059a0fe418d80b9059a0d2c1a6849308b6201c326864fa16a0f5222dc005069e0d345ce845b0c9a21dc43a8455090621c2326c005069e0d345ce80c1117e22f422a84831171116e1a7834d173a0f649d743f990fa207406088c5216a02fa18dc86b01760304404888307b602fc1ec888d0af6069c9dd888b04e641820f9c34d069e0fe20c7c64f0c9a1c32027c41f06960d3c2098f58800b116c0f9818f009e0014240849b036e331c9cb889b0636212232ac48111bd06de0db84990caa21420f9c18f009e07cc99793970902226a0f9c34f069a2e740c781f3031e0c541a7834d173a120424d937f10921afc0f4816f270a067a2eec6950cf90b9e2ee8e2c831f013c002889705ce23441a7834d173a23240c784891089063e18d818e85cf00140278897069e0d345ce86c8809f013c358800505ce211438386c9890e2322358c499009d132626486c910dd013e173804f10a2001446886558e0e07ca2cdd32f07ba2042173c005009e06de24f849b11a1013e9cb804f0912013c0028481036e0c8c422404f8aea237c00288c9009e0d241a78bcd115619541a985290b363d3412c825b082a105c768938d1ea247e417382a11e1d195646f80051192013c1a4834d179a22ac1a985290bbb0ef47a4459b91be0014464804f06922f3445583530a5238b22a9c57d0afe1ac49c38872899315f42c1887888cb3e4c627445b800a1182027c005119e116c477804f11c21c1c24e884e88b74e5c470804f800a12044674005800a132440d845b272e2384027865508ca239c35c91570aa621ec3e5847f109d154e00284c910361194473845b0daa15d4475446588b6013c32a865f060a06c635f920a809f001441a84c91036076c0d888c3270e21ec138804f11ce0f5c47588b52102019c3a986e90ead013e264800503624e9c02741b1800a132440d80bd0362013c47341b1800a132440d883508b64e5c470801b002a0d2c1a6844f11b222d403c806706ce11946e4404f800a20d422d939711c20d2c1a786b91a4e06c4618939111b2013c42744c9800a166c47384c91a4e17743f544c9800a1324475859b11ce154c43d901f0ca91326002859b11ce154c43d883503be116c264827910ce177463993a50cab001422d939111411776002859b11ce154c43d81ff0361166e002845b272e23841a4834b069a0f741ec844f179a22d446188d90736) (q (ReplayFast.packedGroup 6 0xb3c4128c310d22039c118806910020f64414836707ba15247ab433186a636fa175c15501ce0d241a58ef884cb0554073834906960d3c6cd8ef707163bba0f9c5191df105560aa8265003e09dc410415582aa07ca132c155000a007c1328545059a006c00a86d484cb200413e883283e7007c4004155800a0cac073801f09ba134426d834909ae0d2c0aa9387105206ac0f9845308aa1a44415836706a6324479841f3803e05540d581b7a70e0f7a0d5c3dd0aea20c4249883682ab0ccc19880e7003e137426884db09ae0d2c1a7882304e620cc1ed88291eee30c4348878707ba20c2073c827003f007c00283c708aa0b3426884d701ce15240aa860d04c60b5c0db885c82ab007c0aa40e788fa0f1a00fc0e7078e0e74166801f02a2001445983d91182114c46b836708aa233411d863d009e070c0028455119a442c32a4151a5a6001200fc0e7000a077416883c707b2114c0f9801f1126220445488a507f204ec2be81ff10da09cc060918f0e52099200fc0e7000a0e741e3845503e60b3426e8021003e031c0ff829507d9007e0738005073a0f1c22a83d9059a00841a48015069a0d3c00f88b910de09cc11d863d035606140598134803f039c1e383d90b32132400286b705a20e7422a82cd0476146431e801f10e621c41b3804f017241cc3c187c50b39013e0028455004200549308135009e472200fc39d01ce0f1c1ec85990992007c0f984db04a600140ee821d08a609cc17581510d910fb60028021002a08ec930863d20c50bae139834901823fe43948fe30eea463c3a587c5079241cc84090c7071a0e2444c82eb1b0d0f1e0f982cd09ba008423f829507da0b442cd83c688ff11fc2cc80e703e60b3400284d109ae0d2c1a782b71862183422c85f303ba0b5c28e88630a924ef442c885704c6192487b88690d1e1e941848653017e1cfc3c1907b203a46a486090728a3b0b341ce823b01ce11fc0f9839d03ba147428c81ff0a6a09cc2d3831f063a21f424b883a8b4f007c28180b3092a20ea29ac62921ed1476456851d0a321c7c2cc81ff10ee4ee486387c50f9e3f8c3aa8265210202e49308a268a3b16641a4834b03fe4ee477c447f859a00141a5834f0a3a30c430684590be611fc16b88e50a4a218a23fc1df06960d3c28e8c31056e0e7407381f3059a0b5c35c847f10ca4ef442c885707b604ec9d5901d0f0e48bc42987a70f4a031c2c587990e7e1e0c69592610d061a1c41c83c9060e430223fc00506960d3c61884590be61834292932f000a18342f98525272e4e4446f847f1099149636085450c9114761ce82cd000a0b440aa92d311190fb6168888a873b039c16682d103e61374010801b002a01ec29a839d07da14740ff8295111a166c83c8257055914760ee80050036135c1a5834f043630c430693672776166c324868f0d8202fc45988d7118221e43c388e487db0e7400a801b00f6039c16883ed03fe0f7444643ed800a115407383d908a60e740ee805f07da11f446b88c1119a21e4264921288fb0f7407343ed87ba22ca1cec535059a005400d807b03e6039c168847d0b4e001422a83d908a61374010833f06920d2c1a6834f03fe0a5444087f9110e220c442836706a63d0479f8f431e120fb41ce851d0a4a1cd414145a7800a1b0c2cc801b09b6135c10d860d04c648f4324447d8b3214d400a801b00f60b3400281dd05a207cc1a5834f08fa2274445871f186218340ff9367277223a4184929a88fb039c166800505a2166c35b859903ba0d2c1a785a7186218340ff93670c921a3c05f84c9096e1ea43e1847d0656168a23ed07b04e621f483d827308fa125c43a87071075169e0f982d10b360b3426e8021052a0f1e156831f063a0f1a2cdc00506960d3c81b85f308b230c44458891091e221229ac015003608e403d43c79122125c41e43c5834e15e218dcecf08b1098e35d926a82ab0b4416b885481cf039c82780e70036005403c81f3000a137426d834b270e0b440ee82d7203a215442b93bd100a216425580bd06ce04ec0338bf70b4e2194360858b25f2365c1958db7063a0c7c41c866b10d205940da87450a6a442a073c1f3059a039c168815503fe0f120aac01b002a01e400284db06960d3c0aa82631862182c22681c1078e222485487db0475098e0ff888682ab05540ff887e82ab05540ee93870036005403c834906960d340ff8883101202f41b382631b7e37241dd80e082ab07fc44040e783e60d2c1a7831b186205542cd8893101a21b445483f903b602ec254813b0da61b947da80e68b37055400d801500f21ac416680050c7a08742cd86c9800a186c1a4834f1b3636546cf8d73138e0e962da83a48d63006c00a8079059a0d241a5859b1df119363ab90b1202d166e002823b0a8a3db20aac155100e019c43641558036005403c859b0c9a3db4033864d103205542bf81f3101600141a4834b069a3be428c86410c7a431c3e287cf1fc61d547fc82652102203c05c830506120f5440e86970cf9193e1c78ed48c9b00142a291c08b3705440aa834b069e0c6c61881f31126203445480bb0952166c45983f9036a1ca47da8ff9114a0f5c2ba88ad092622da2cdc0bb04ea15fc1328729036a0fe60b4816511561c1c420431b83e60b440ee887f078a2024435831b0eae098e0ee80050dca1b9c3d491591116) (ReplayFast.packedGroup 6 0x207c41280b305be386479383bb1e390aee0ae8077277e1adc3a887c30b4a14b415d882082bb01dc00f81dd20361d443e1874f0df20014132845508a61b0c07386b7066205740af847d023204dc09d937d0aa6221c08d85a50c1a0b7c16588470a32192414f9034866301dc00f81dd20361d3c13281f306920d2c02f806b167a001422a8453003e0b849d5885f08762172132c0770d6e02fc00f800506920d2c38f883103ba4e7c80d874f0ea21be43e1815f0b4a01ac1c6838f10c60b8478e41f381ce02fc03b801f07b21c7c94781dd1061039e05f80770b32007c002801b002a0d2c0f9827d1eda09e440b880d270e2014229880f05c2204c03c823b06ce18f40738daa83e701dc35b801f000a09949c381f3101a229405e8cd1104e457c96d851906620b8423f41f384ca4e1c03b86b7017e007c0f98817117e078430e92d883e709949c38077003e006c1a48015069601e41ba81f319090dd6002845300ee1adc00f81e125b21d3c30e86f92782445c414426580ee1adc05f801f04ca22b440b870922be019c418426580ee007c002801b069200541a7845308aa01e41d0833105c2099431e80e7104e22a4453880d03ba04ec797914325b1039e00f80050c360d241a580e7224616d41e38f1d1d3e00b41ba85c8878f16d400f80050c360d241c58e9d005610542e442658036005403c801f000a186c1a4834b078e09946bd8f23264a3c721e3c077003e209c436880d03ba15fc80b8fe525b10e8600284d70ec20fe205fc0bf096a01dc2cc84c8817f0f1c1f680bf270e0e8205fc07704e61664268886f017e10660d3925287db12d41f643a1896a0e821f6c3c307430e8403b43a583ba40fc376433f86ce3c7215dc21d057611fc1a4801f1dba0d3c770821d000a186c31e8ee5138e0e94744433389d20d6215dc2e1000906ae35a82ba82830e3478e4077866601dc00f800505c2050419f88b3110208ec02f8575116e106435683dd03563ee4456433f866600141f6807705c205047bb85750476007c19f826509ba008420c83dd20f2407c9dd8257052a06ac156859b1f7217cc1a988ca8833006c00a807887db0fb420c88e509930f949c38f6d078d10661f6833f000a0ccc170801b002a115403c88cd0826039a1f6c077111a007c002833305c2050419f8265047620cc09c90db07da114c47243699c3e0e2470c433f803e0d2c1a4800506660b8478e81411e46140410e861b1d3a4ccc8eb4141800a0ccc170801f0692151431e88b302823c9420c84c91cba0d2400282e1003e0d3c790834d1e3e0d2c78e833f06d23a72264c0050666151420c88cd08aa2394098884d2736125c9cb88ec88330d24002833305c2007c1a781411e4218f420a8f2482830014199863d05c2007c1a78f7302810dd600f83490696448c20c80e682830014199854500ee223431e82e1003e186c1a5834d069e2334228845511ae239441986050282077c2648f271e5a3ca485185b509d21e742ed86ff0fa2056c3c68374899301dc00283330a8a223422888d7028220cc22a88e51166007c1c590da88ff007c002861b06920d2c7718edd1dbe32ec744447d803e43aa1fcc01f1b210f1e00f81508667006c03b84d7043101de00282df00ed0cc619988210662209a199c333101a019442c433380d6019c40241518d72420a03bc15100ee2194419801f003613441a484d7002a0d2c459807b0a9201ac1758da880ef05441a5834f18620ccc827938700ed0cc6034880080ef01dc00f834b07f20cc4410880510b24eac1e34331803e0d2c13b88131002203c198880c87f301dc00f834906962cf46c8880d10b20194413433386960d3c61883dd08b20014360860d0be60cca198c06b06610f1e0338daa82a30d2c1a78c3102a220cc1e383ed07f211f446043f987f22394002860d003e032405f92610d2e21346938307060a412c44f447d82a220cc459834b069e30c446b83c707da0fe447286b903ba1e1c0ff887887f30d2c1a78c3111ae007c002834908aa0f6445988cd1182039c1b384131e390fb646b813b03ba007c002834b069a0d3c02f815f11661bdc3cb83ed11ca11541ec88c106ce34ac794867f1caa41745ce8707272e28c21f6c01f21b50f1e0a8801b002a206403c815110660d2c1a78c3111ae04ec00f83c711ca1ae485f88b2878f20cc00f80050692115445988cd01ce019c2098da886630d9c6d54151803600540a88079000a0d2c1a78c310c1a14942f983dd08b10bae6d583891b61099600f834b02ab0e2c1c78f2a81cf007c1a4834b069e3ca4790838b1b5d007e0aa80e7003e001400d8349002a0d2c19882650a8a3be40d5807884cb006c00a826500f203cc0aa8349069a0612132c00505d618f428c801f10664efc35b81550b4a09943e683c70f5648bc41843c782aa007c002834908aa20ac209839d882a3bca198c15501ce006c268834909ae00541a5807b0662152477c4331800a007c41082cf104a18341a5834f18620cc422c85f3059a1b04199c5af0c910cc626d84d7003e134426e834b069e2084167882518621a440738015003601ec002834908aa20ac199839d07ae20a41b38330873b0ccc00f800508aa20ac41080e7002a006c03d84d10692135c1a78549106614b46e284131ba90cce00f800508aa20ac26d84d709a213741a5834f1042)))) (q (q (ReplayFast.packedGroup 6 0x214e1388956868f0d0c1a38ef690a324d4137891e876f11b42b283b688d711ac0e3484f8cc211d2426c2fb04a5212e32e817c9093050c08b48479f963f5c9664845819a030c1f2484385de0452420c06503b60b5c856848484a309440bb90d0807f12ac01f483f80b201540e8475b871e08a463043f58b6a0fd2274c4e920c90cce199875b0d9a40442628fa8907b42849919042907720ec740841f1ce520ee20984151ced20e62f487b4906f025c0e84835817a15f445148339d2e3c0c1148d9e8e130b7438445bf87660ec42b284728b7b18a400d45ad8bfa016c2de85bf0b59016e96085fc805300a402d450f8052143a0adc02902b506de01481b6906300a49a9482f805247b2416c02926c120ae0149372905300a49b5482780524372412c0291f49208e01489e0904300a49a0481f80524c7240ec02921ad183e014860e903700a49644819805248aa2e2c0290b89205e01492ee902b00a492f481380523ae2408c02925f1203e0148c1c8c6700a431945c78052171a406c029223d043e014810e809b00a4026426b805209aa405c0292055195601486548c3b00a430e462b805218aa2d6c0290b5920260148fd2900f00a47d3459f8052167a3b5c0291f2d1a9601486a483a300a40e84603859a1dac620924c887b37041df8d52830300a42e28d2081fb03f40c0812287df0fbc301843c9007061c37045c989aa133c2a445338e221b340cc44b38a1a1522257c0310b9112b62758d1c875f007420741bf8a5214b450541219456290a014c029095a12cc1ef4029900e12cc2578803075e12b401481bf1a1500a640384b3095e200c1d78ccb0b5e345c0148599095a0efc2728c3507c2035c0798bfd071e00b411785330f7a1b6c037804b0241201e2d783b9077a345c25684b31a7a30a41f08c8901e62fc406b89ef02412016190819e9007134c26c873490032be43ffc49315fd1ff630486070e69103620685c10cb219f23fdc35d06b6003c7e043a185b214ac1d047f9861a0c244c347f7854a4c623fac5f10bc6137a3f5c27104ee29d2232d18d046211921fac10108360fd23f1c295052e0bba3dfc3990272432202dc05b0f7d1f5e0bd8669062241023e9c17b0cd2458c20583008fa3355c32b914e8f9b034401146e3835e057a157c313055d08fe2758227047e1b8a3e5c66105f605f229cc69b0d1e192229bc50d0472152225ec539097a14da287c50f2595001600293588f6b00149b845eb800a17aa3d9c005266d1eae00293028f4b00148f14797800a4c5a330c0050cc105d600281748f2700149634787800a4baa3c1c00521d91dd600292b88ee300148494757800a415a3a4c00525c91d1600292e88e6b00148534729800a46b2393c00519b11c7e00292248e1b001483b416d800a05b2384c00524c91636002858c8e0f001441646ff800a441236ac00522c11b260028cde8d6300148a24691800a403a341c005214919ee00290448cab00143fb4629800a3ff230ec0051fe5181600287f48b4f00147f0459f800a3e622cdc0051f0d051600281448aa700147bf4023800a008a26fc00509bd14d629592ce838f07140e3434b8d5a0d2a18cc31921b1072e00081ca8a3b079496a44dd83c229da036c4f100d90ff602f879287f30ff41fc44db85be4e0a26bc0310f5913462768e66899310bc8cf449183ca4ca2242c1e125b111fe002905088fb0b6c934445b85b640c2149c611052510ee3598d1887f3135490043ed85b641a21f5c2d5197105ae0b5877087930b8415643c78afe09cc94d43a18b3e41c465343758a5a077416b929c869f3fdc6ec434d8afa4aa21a5c3090e490d2635f904c867f1ae413b915e8663001433d42bb86ce1e0c3cb83c90d0e34aa132c45b22b107ce220813e836f18b431c86a482bb024484f415b8b5616c497740e9970628f42458b7a81cf49446d285bb1bad02fe242849d09222f0203dc93f123501de0c380e8809f2ad45008497157500869aa827d04f2248a00fd2c511fd006e2778578802b00546da838d1e6d00561c583891b7500161a584d70692136c26884dd000a007c03b80e702b609e400a801b08aa0f644138829104220ac170835308a60cfc348401b817e006a00ac0bf002a006e03b815b0b3206dc9dc401582ba0994010870701ce00141ec845300ee056c13c801f06920d3c00a88bb10b622f41a982e107d63c8200ac15d04ca008438380e7000a114c03b815b0b32006c00a923903e618fc17091a900f6031c02741f3803e0d241a5834d03e5099607383d9000a1154229807702b609e400f834906960d3446388b910ba0d9c17081f39e4e0ee478e40218042001422a8015026a039c1ec845302ba01dc0ad8279003e0d241a5834f03e6211c421883906ce0b8472f8f2908363c720f9c15d093a046c07383d9000a114c0f9939726f507ce07383d9000a114c03b815b04f2007c1a588c511b621a41b382e11cbd057603b815b04f202fc00f800500420d2400a834f115a216422a82e1114e057409a88411cc612742f788b682bb02fc456800508aa229c3838c7e82b7039c05f8077003e00140ae88ad08a611544548827114e04ec0ee901b0e9e1be40ad81190236210418e903482bb0014132845303e6039c03b801f09ba134426d834909ae0d2c1a6815d277e20a434883670576406c0d481d7218a) (ReplayFast.packedGroup 6 0x2aae5558a9c9cab11648478f81042a113480084671ca93b465698ab5093a281a766c00111a939560c28b4909363b324edc31d1caa39c24e9c9db13a52d2650b826f140d1d065c18a3d0e822d22595ccfd16553b3e5118d8f14c12cae4e98b2b1b1e2e02678c6ad19e23fea5a4ca3d21962d22766cab504de2c1a740caf9153a09bc0c24e739706127c51e4e678aea3a04739825920f215cc2b680b10156399c25a85ab0b62117c0a291b30002183c25887350d2a082422683ff0d053b2e4f082b29ce716c42d583db1d0215cc2b68e73096a0974230845f1d9606f469284b11ed61a54307844d0e6a434c214842b20020bdc1594ecb846a399a4f2c77508c22794930412182420c341838b4c9d7315cc2b6845f0c1e12c439a8695089a434c18890009d5f01d42a98145021e1132752d0d3086d3a6e12b90789d030b84733c5751ccd39e604b82529ccf399c1714e75821e20a2733ce671ce20f6c2d58e7520f2407c979825704b233bc8988471232a124c31f82b30856449a4c9c307132539d67338e711c470b342498495143a388c50647f58a0600745cf87f49ce70c141668d269ce3498418e87749ccf16ac38d80ef0d8218fc8b98329212e41e441182571cc740341594e55a01a40d22c3c5450b0d38c6140830a9c4f03dc07781d0896312c43524e2384de0542057c83f042d02a605480af0045381e21582b29bfb10ac61849c382e2270a6e5c1d7067936ee0938db7825a008a4e1c1c5038e05bc4e146f78276057c15d86f69b5710c4217928290e3117c30b86a2826b00f438d81348eaf004c41145878eae182413145858b0a161c4384da5842a202e000880a9b2f006441445658d4a20ac2e293630ac9364616b82d913ad362e24b89fc9b1305d42384d87838202742cd4d6788f612545024ccb8926332a3fac823056518be31787f485f30be408882949acb3c546d38e9b13de3c620bcd3631fb505de0bc81770cd5354645c81d088af040c22b4b9b82ea2e6a6a6c01d18f534f61718295055534be1599121052934ae306882d11dd34868ea81fa9a3b26941688a809a330b4453f4d178ed604d2555ca8114ea2afc8f48aaa9a1712542468a0099bf2b1c2448a068c07180c8a54cd985b64b5a668c8170bf9332e24f8a06998f00dc6ed4cbb82760fb252ec9811356122c4d1447988f229722b2c5650cd532e616f919b26f113e627c872e994f49f4569487b85ee22d2014c02910f60742647c68b1d9e20521cdc39b066d3226193814b0c2e074417d86a497a708545e9821293271fe44c94c859c1a38141c48e0698ff35cc747838b1d1926fe74a8e8f07123a32261c4c313ae0b4c4df4c738b960ab2627c28d0aa5279607b80f302da44aa4edc9c513b626dc8f489e4986b395c9d88e5281d344c40744c298daa338a60ec0371c75148627380ff0a412e360788b8c9807231c165495f92be363c4a24bfd8ab619aa5fbd00121a611325f8c90500ce27f25e6c92d00ce2a8246ac81711a92e762ad88248c4f1abc3134b8d81d61dac2a94ae381220f5208bc2970546045a404c6170e11198e33186670f65184e19286a51012184a53bc12b00451fd641687f494570b842924a27a0b21924306821a93c3465421b49c3905a19aa45cc017117107362e29022837b06f40e680f8937720fc1094987923620640be49599016204a49fc60123f9246e07a80ed03a123fe46386a491df0b7c3fa864891c7238c6a8838f1c6123b62298029070123ae30682df04c5204635d881091d346d422f48e785a22a1a472ca0d092a2b4a0ecc1d903aa24a2471ce2b1c5a0e346a748e1a00a0f8246fc48712b12376210883a8a0b141447d48db8ab6184e33184de896312c430984de86370c6c23048d9921e25a424b896e91af0e3c1c68f41082a3d12413c4bb089e209a46ac5c5086d234e4e98d8f1655234633384de919f1714466c10f2045232e4ef82d116650e0e28783829193232473a8d6d071639e2464c8c9071e0e246b348c99aca0e3473848c78c2a184426f48c582ea11d2461c601138523062b286a4917f1fd415848bd9d3a3a941c48e9e9177157c26f48b9803a0532413c1d108ba209c0a6810f086d112e22586a4916f19d433c86a4916b18d432286a49113389c4448e229167369c789838b1e2922b66a58e1707163862455c09301a922a657182d11375193e75788a90c9e3622454c38907163632453c28d022d0e7e1ff839e914b1b043fa886d8e92192200ac01510da3cc2451d2991c3d19963328b8c9143026463d489f8c1a19220cdc1c303761d140cd489d8a2a4e8a44dcd8b0772361a44cc0010b8e0b1c41684de912f3c4c1dc8f16912b3b2c1dc8ecc912700040e8859b102522460e181bb033d1a2e34a868b0c9101b634b806d0cf9223640b85c70565222e01e82b490db3ce41c78db68ae315c435e815b0ce621b2444c38f1a99221e19482690a1a22162a388838e921872440c677102d21fe1dc8eaa90fb08d4848487b88920e0243ccead071e35da43bc2dd236521d615f91b290e726c416d8afc90e31fd429c486f9016086a436c80b09bd21ae6fb861f1bf121a6084802290cf3af41de8df689ff13fc8b748659d220ef46f54863828a1132430c09903a1217e0ba847290bb069c30e446f8cc211ba42dc45110b304340a6485784de24f242ac4eb1935)) (q (ReplayFast.packedGroup 6 0x2a4e11191b6948f285c85b82e6942f285c1dc83bd1be1285e6f983bf1d6127c614382fe93cb0b6c8f243a184f20e8216ac6a905a91cce0ee873287ff12541ff45bd8ab616f207ec02f01f91c7e16d8faa84a3185c38f40cb8196094246ec03922990be62e582f885ab0b5490b48518d5e4522410c32910411cce2bf8dfe8e4700347f3464d84e2193218ac315270901de01a80768e1b0d14391464b885246622cdd12907fe29321fcc28b0555035606a81d087bb0bbc65a43dba6a2248c1388a7085e709dc428400d87ba0032149c487154500362d7800d05e60fe414986c1064e34ac16f820d1f7a32e2179c2f3001a096c1ed845f08c23dac618869d08564a0a141cbf90e660a0a165c59b05950e6e4f2864a85e715b400682f31a4a0fe42b985b10b5615d41ed8327118e1a947b5832708be11848e88c310c1e1a742158e330cd50bce006856d052615cc46380510b620c9c2d586a50aea0f6c46e845f0736052c39a8e2720861c3417d82f304b923761498fbb007a41e4006820d018e0fe412b82b3107211822e1c41711ba3d3a2c3cab905b6267a1fcc3f9001a0a24145868304221cd21fcc3db0ae600342b688c70aea0a4c1fc85af0b0e274c2e1873509920a1c14f85f30fea27c412e86031f3a1a8428b820d002a44a474045878ae600342b68575064e161c14582870e6a19ec2d889f11a4a145c38649f185260034892820d0a05279616b92aa8c972b4416d89a48b0f095c83c8573001a15b4463857505260a2c143867b0b0e19ac82191d08b0f003419385b10d490fe615f800c8527003416e82928737117c1fc8460852700341cd80b101560a4c257c2070e690e6e2b9856d001a0c9c1cd8075118e081c39a8293018647cc14583db0b6216ac0ad86a5055a1e8c12b8d86873715cc2b68d250b5616c4148cc03040e22620bbcb8905b62762006c5750b5e05dc83c800d018e161c1cd82490ae61b2412b823b00ea1e4c1489375055905de006839b13f600341cd817704750c9682e83ed247505de07780f70b6216ac4f28573001a01cc02f856d0736161c8d9821b0002135428a886f0c96117c757801d02ee074409b84af0ba210cc99e8325148e27c2192c25d064a0aaa4f8cb57060a349c67889f0895f0e6c00085730ada161c99e8a17095e291e34c8495072d285e12e82ad064b0c9441144af860a349c257849f13e327c41f68bc893cb11842c3c00d0736161c006839b0a8a27944fdc0f304752796006839b0a8a08ec006839b0a8a1ff4292856d07b61b042c285f30bc603dc07784591ed600043528eaf02ee074422289e504ba3e7412684710cd5279618e89dba2520ffc5318499149900362ba800c939f2e6c0e84111822207424c9c5c70559225e68c899e826b09744e78502809f0b5c16789c0801b16bc4c9800d009e03cc059839b04b2180c177913119bd013e02787e1073604d4301804f0b6215cc2b6886d0fea17cc6858d1c809f264c12e800d009e16c42d585730ada0e6c192c32508c2117c25882f7055610cc156404f826a0e6c30185b10b5615cc2b683db001a1d244368fd1185e0c4426487f50be6013c44b89fd061a2a8a4e9c6c10c91273e17b82aa93270c440064135801a407c8b9400d9326003405981350736035c12d82590c0641e435087e123663592386c45f09621a545fb400d873600344c9860311c91a8638686a0809f013c7bd83531c2d264e09a899291cb332c4724993a2e63a6c3bad02f09aa1c6c7dd803d1a7900361cd81e7063a05ac3ba85ab0b624984892800d0f26208c01e82aa931b264c4e74135826a0e6c30187f50ae615b4360886d0be6239e6858ed0914f239c4d541358fea0e6c360856d0ae621b42f985e30e3604d414a82ab1d3645ca3fac31d0eea498481a805120310e6e2ba83dd07351c36186830715251a864fd8a0c87ff126c24f8bac873716bc1ff856d0ae60e6c2d585b101e6399c059825b20da0f6c7b586a10fea1c3422f47f5800202c405584b1028a236c48d82090eaf05cc341470d85c20e6a350ca2f002a39ca257cecf13190e6e5e7839a88630a3417e439b87fe0f6c079857320da096483c825b0166399c25782ef01d210c4350830d15a62e8458e8bc104de0e6a350ca47142e2d241cd8a56895f28bc7398431a36600521ffc3dd095e10c4170825d08c2117c2b685730d420c9412683ff1a4a16ac1ed85b109623dac34a82f7089a10a470343ff88be118403a870d0aa605141ff812b114d1a8625784310ae615b4733875705c22cac22f8461145e08d40de8d250b560f6c2d785b109621a547b586a100291d5e257843105c22792257c4af07b634940de84310b5616c47b582e11d7112be11a84319cce0b3417186c10c8e18fc4ed8e551cc606f425790790b16407c97b823d145e1d0400a908f08624bd43ab82b2895f398c6928cef037a0b8c1ed8e5513b618d431f86470d82186c73385ab116a1fd42088451095e274a340c3bd087912be555825d1f3a3e04109821517a6005c00c84d50a061a0417b840f1d02238c0358d7b1b9a039c25747f588b209743fa8f9d1f02084c8438d970899398e72a82e30c7e1b0438d91730652162c80f88231cc539561718e9b22e634940de89db1cce16ac45a86350c7e191c15183111caa3e045e98215086e40042338e8111c63be446481891691) (q (ReplayFast.packedGroup 6 0x38524b3d1950cd2045249fcaa114fa2a8c4fe893f152d20de049883687030dfc1c084d318490bae229838082ab243c4b3848b12dd05060a0815505d524064808e749eaf110c4154f2b9e5639d27aac3cf03a13d264ec82d1166131ce63987f29e8722e440c4ae381162b8a7a0ca9d09262a8a79fc92926be24ba79cc905061a24ba0a0cf23028236a26c3c1c91b0d1e1e0dd878703393cde04a81d09e63261410b45f58bca17d426f4f2f83da3c9e40c80b69e3f3c7c47942f385e63c9a795cf1f05b63c5a2c3d1c70b0d3ca62e2840692030b5c16c8900996b162c65a47f3855a1fcc15a4f27a6d2247a78fc27113293c6609386549e2f09c453c4f159b52037470b498d801e0e12380c0bb0e011fe63fc898c9e1b1adc86a4f098032386a453c0a511c50b3e16788a69dc300341f04edf9a96387c1148dec8f471e8c0e84e81901e137a73ac8f305b624b2733cc611ae5386e00b817d107d378e08882948bbf1dac8fb45d98bbe13042ec4cb183ba406a5fbc04b275129de0998a76891f15fc94042619046098414a4479817e123c23c49a193420e12460d3391182464a5a8cb73061a28da595c6a1146214ac5194a2d945a0c341838b5095c30c448d24aab905a006a508c57f0afa2842283c507024529b608180311821294e3c98fbe94930a2c57049a1a002143a4cec6770ce623fa36cd23d0d8e20b213fc6d904fd230626787e2912f05d423b4037806e400a41dc0230223043408845c39076108c2e148958ce6202c30246938d3e1a4c324487d9f3a0e567bd83950772386a40fc22318c11e8e2358e748eeb21447e5472b8ac20ed238dce8b18c23b9a389cfeb1d022fda2b0c5611181156691987a284d7207c7d0826a864f0c9c306882c84ff4ac413f43959ef6385a13fc27f0729155e1398a6c84ff01f413f871b1556156483e8257165509fe13f83948a6f12c422e43958e3601f45558fbb212245cc01e84d3175a155c15a427f80fa097c38d8aab0a9a14dc9a280d7224a017c7dd8025007a1dd412e83c520fa401443e8305063e0c7427084f52466285c7df870f0e2e1c4c38e875f0e56225c13f889519720e54227858706a60b9c24d81be872b25dc16d89a1072a26724bbcad9093e282a44ac8951ef61f5470d4897843e29223bacfbb007a01f4533871b1556095c12382b50aae1dd243ecaab18051e4e01c8de28e3721f416f807d1556294c4bb81a70d7645cc38d912500fa0ca43c9907d007a095c44b82b297d72fe422a8bb98936331a52ac4cd003525de43e897705be45ca4f2c49517f125de555887d05be01f45338579099640ba1face6f1d5a3cf479d8f370f9232c41fa487d80fa449443e8c7b07b24ce49a28bea90fb0b8c43e8aab00fa14dc1718977268a3e5450b83df14ce097c2a682cd01ae017c8068fbb25062d640128305063e095c648907d09c215ec7df87170e261d7c3958a4904fe1adc52a844f13ca2ee40eb92350ea21f0c2ce852902ae47945614bb9837e26045058a0303ba3eba4f2ca99154227944cd4a558d6e29545dc81d7246a1d443e1859d0a522eee24d8ab89773282c5008a0d0baa341a52ac9fd0936399a524cf9504460b9c74088dd1dbe113c13c8a4914aa055c5e591e7177129560eb8cf50bfe127c5dd4a4994aa29945248f63131d3b7e13c8bb11d63127c5274e8188423faa4bbc07d15560a9476f856f0c8521f603e8aab201a21f42698bad1dbe4a0a29bcaab0a6e25dc74081850aba3ac47704ef78d7621b2770c07d155625dc7408559030a464c2658b2b04ae41f48484ed59dba3b3e1df8e008ab315647674e8180fa25dc555854d224a3b540c28c7b26720f648e884610fc2104476e92b3216e3a224bbcee105be06148928c7b079a4ce42ae871b1556403400086350c8a22d47e8865d1d0225da29bc4ef0a6d3b8e5b789d115e61ccc5944ee1a24a061499c807d18f60f6476a8bea9dbf0a942ab82e297d7474417149d7970a2fac4eb4ce7879646ec6734ed5a24a3b469b681849d9f47ec0d3923d0a713ae635d867c91ff0c9c47f42cf85ae0b3c4e44a6b94d62a0a758c5770e92098a4bbc6430af225dc15945698ad2094c757d31518e93a6e5ff8de303e91e8e3d186a49d032eb48174bf997f209e47864557864e13d432186770ce6231c0d386a485eb0bd42ab82949743092c5d04d198c1a1ac22a4c5491a32269a2a4c2d92661133626984cd0a91331e9569286806700cc6634de3806200d46f14e6796de09e454b4e6382a22dfa640c00b190139561ef8e3387aa381e63a9315238929ae1398a6b05a22652200c40108dd2cae38d912500fa3eec01e82ab056a178c5954dff86122a326f9c999061226aa667c6b9199d365e1398a7a912f498c8b990991045013e0278896965709749318b2b22e6426414a4b2b84ba0a1c595850295132a241848aba9b232aec1868a008c7318b431c882d247935962af923c94a717bc1528642945b28b41848a528c77178c3da462f8c7618ba69ecf93231106fe0df8a650a5e2822695c65f0a050f1653383c520f9346616d8ad499970b141584cb99b224a7a65ac20b0dfd300e80283de97f33c341378a1897ef108c7a84bcfa002202a5d6c4cb09a63242595c20d16552e8610684de8c8748f42af825c89b313643214b4989b2133c6484b2b84ce1ed2555c00d00f9) (ReplayFast.packedGroup 6 0x4f1c3a5848512a9123612c824704d2300c090439d873a3bba0b5c25d1a5e05ac1248db686630c7c246431986620c62414cfe104ee09e44ae448d891a20a4094484b95f6266c54f8f8714dd20a625d86bf0ade40740008fd70cfa145c32f865d1052115416f8cfd15f6212c4dd8ee3255e064473c825c99fb15dc59383e3078a09649534b27a00a31d47ca48298d7e407433e865d1fae145c26a9237000212ec16682e3058208341088afb1052000425d92830a6e206453b482988ba30c4414903326ee3c42246c31f02521234593901d05ba000412c86bf09763f5c33e82090cbe19747ed8cfd1d96113c7a18a7699fb3b8c7b682b31afa03b470d4b278aee123412c9005078a0f8a36ccb6f04fa2552246c48d0db204a23a0c6bf0a6e3f5c09f83791ed51b6680e88770a6f097435f84bb0cfa48dc32f8503238a024c1ea80f907c5123609486bf065215bc2bb825d0402080c124904f04d2169c3d290490a6d04a63a086d904ae09641f3848d02522c9c1668afb02a2398c57c8fb514791d0636c825704b20f9c2468129164e08f416682470dbe1d02676cc5320991b7e1248259037a095c36f82e30bf20afc826448d8db209641f3848d2462338a246cced164e0b3457d8151091a2db2676c6d904b20f9c0de823d059a4f1c123824908c21d0436fc57707be165445a865d0dbe4ce47ca4b278db20f9c6379051164e095c12c812908220b747e0821d01ae157c12b8c510af2086c270804919da40bc6bb4ced892633f2094ccef025233b2593c23d059a4f1c12387418242349c3a04a29964e0c1c51450518db209641f381bd18de0b841ef80c9208a407443b81a70b9f173c1ea843721a631d2822c57704ae091c13490450d91413e10182691105123624d848d14794136159927f14ed412653b888ca08b22045244c039806068a820ce8d1de208a46ca503795a62b6442389aa9ce7102c7d482b29b43000426a90e50c1d300e093812d0dfd20ee00082670402092441d45cf8aee095c14c8133025610ac3e692370bba0f542e78c750756008c10785688db31b641ef9005180631443b084609807300c1f386d907be4014000887701da069c1ea8fdb0cba22d423046d998060f9c05980b10156096c1ef80ed01ea40146d08c5109b221dc3b08893038239cc36c821b003240c415987e301d140c626c8c5109ea4c3c9e14e73859a0a642158e7308be0544226925d0d2a0bfc0904da198060f9c1ef900501da096c2fc81a7139f273c43b928307aa3f6c1778eca939f17e42bb80f501da096c14c812b08561a0c2ee85cf041208444e782e29afb010478c93089137314431782e88da31b441dc8d7c850b3f3c85b889b1b82370c1428da09da719bc769487f90fe40be7e790b71b6940ae3b58682a04702b480fc0b500451b6600082c30db24a0a70dc0b30162000414c92550ed641243418c8b1c35407633986770bce3d1a78cc0011e3121de43b90429fc3247c13e8a9e9aef3aa43688d769807097418e830518060b3492e8fe08aaf2fe4183855723ba09bc576455784f2155a807c47b092a28ea788d2af1e2140367fe87129fc3398c0a88fe0a007401406387229ffb088c117928a9ff3409c65e84d5109d035641f82c101a909ee51886a1139a09ec4854f55a00a3daa2e7c7a50b4e173a614c437030a044c7aa412f9bd631847024129825204bc6144ff798a2085a7f9cc5110253fbe23f826c9fd7025463d4fe785de1cc41da4f33802a3ccc4444b03970e0c3451f4a118afa15fc508830d16053f968218213254601541ea4fe195f232bc51e4fb98f9a0f527a7c45f08560dec2264d2f82d634ba3e6c0cd0f99273e35d85ed208600047eb880b0b2219741ea93390022005c4e782c1042537f68218dfd25053d2e088882299bf359c66f4a498cb217747a58a491d953d2e21582990b9d335666a82b28bbb1a342ee4d4da0aa30ba203c407204635348ae4f4790161e92092c57f02493c467dc8af29e1b28dc5b78af31e1a2552785c96f061a243a23bcc51232611da4ebcafd170a15fc4eb4ed39e9e3d2c78882851da51c8678587211e8d3f5e2bb85a70cf93f569678cb09fa7134427584e71ea13cce1de83bf26da3cca7e0caff170e2cc439989d89eb747ac2384bcf979e085a759cf5b1d653efe50b8c0b17fe3efc27382e69f7708a46e346e191c635ec612864f010613ac370484196522dbc54b89d1108225527dccb6f146e3ed62bf92a89f572dcc51b848b16d53ea62e2902688b748648b243a196e22dbc54b89d10a560e84343845a9f4b44ec56b4f619ec23e927d3c49b09322832759ceb31d6d3e967a684151ea13e6624c849b1485371e9468dc3082a371a7cbcf4520353e4e4e88a9700ca25526ffcdff15a51036826840c9f133db41594f8783ba15fc9474f7f82e211c27bdca630906295a43fc87f1d513d8e8dc8f62908304e44204f77801e4c2a7b6c2991086170a7b1c21513760be44054113822648fa7adc41f08263b027acc0a501c53d1683885a09ceb37841dd8e6c9b9b1794339850f0f490f76159843707ba3b2a34fc6950d361a7c2584843908646524e7c55d079e273a6d3cd45046237da4c8c2d9132127c633389f090970854405865f0002085410989bb1016005c00c884a984b37347ad8f45071a3d4223bc66108ed29f676d8da701ba)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x21dc16e88e31042097423084110abe35ec00a80d7247a0f7c7e980c91caa0a644648c81100509860028329018e299c13082e307ea03d491e820b20564a0a1fac261000a4f1c09482cd19de11dc2e78557002a11847aa824914ce15e491e8cec84c3001419480c714ce098412c80ab016203d483e923d04021ca466a868284c3001453393c7065204a41668cef08ee1b1c2e785571112005422f84611eaa10e42238441082209246dc921100ba07fc3528579247a3ffc53b82b308c60fd413080fb07e61e5438c8d8310f23aa22e7d099048e433a2abca3314621fe451785290ee908de18f85cf046e15bc2bb800502520b8c0d3899d0dbe155c12c80f501da1cec1ec86571c364a0a39dc259000a1b7c0d387408aaf0054677931b22ea155a36fc56f000a069c2bb899d078a0c645d0825914921b7a2e7c2370e7603642e7873b000a0b7480e825d000203d4076874109720f6433e86570cbe386c7a582b28e83001412e80ed203a0f7c4e784608b9f1cec0028259203a1d041ef84610192173a39dc577000a0ca406383c504b2411436fc47708c108de43b80050652031c7aa825908ee118482286de800b08dc32380048da3117c8698f5a800b08dc277932d19220012317cf5510ed08de09486d1046e18bc6978ef88dfb37246e883891b811b46094862f1df208dc03d8129000a18bc77c8237060a0b7493a462f90ee08de88d8005800a08dc6804623889e20e211bc237000917564e1819e8663019c6e3432d9f4e36420b5c18b1ab90016002812902d601ec8218ef882d700141f3816b025105f66898b4082d70b3416e82e110ee005477c8931163e26e409c8601227e1cec39b879b0dfa1f7435987f10c460cb4376815f071a45944b98423089e495a002c3e7000a07a40b58161065231441f190051f421b4402e8c0282c3175416f816082d707a416e82010406353c26c83e3200a034c12c87b502d500161f3800505c20b7c0b0832918a213641f1862f200a091c22a833082c31b0c2f783e31f0219f432e8b26800b04a41f381610baa0ca462884d907c640142ca80d304b209241238fa1000a1ed46768c53056612ec25c876b03a20b8c22e817d0c2e11ac7998d77145917562bb856f0d7e0f8c802859505c62e8432c88fe82c30f9c09482cd05ba08041018d4f065213641f190050b2a034c12c8249048e1ed425d84b91e9633f415981191e6628c45198a2d0ff21abc29490cd1452242c2ea806702c1353e10186bf203a3f5a697c2e100f533563b582b29853113c8864bc1860e2d3a537c4891781275e996801a92bf03b4896412992be3404094443d93ae10f434083b91a9d275e0c28221142d257e11b8128913731d48699162903719cc33b881a90ff14fc7eb484b83860f52420c201004520e6765908719a920c67ce825c8da3034c87c8b2686630cc47bb82188c8702944fc43dd9d8a3184742433185660a5400c8218850b0a145b58489146d0a16240849b147504a614282a5050a096c198812907ba11dc06282dd104112365c3827315fd0f761ee833118a23e84000828504ae096c094831d05460c4488c848c89c308bc1118d7887bb0f74000833118a20a1412d812905ba0c74151831104360164246c4e1091918667338d9489c32c441f184bb1851123658892af1e190f7688d82848743257c47c42f598f622e441842c38ca244f2142c3a105ea0a1400083310252314491e8215058612e441642f5850a0e8419882f507ba02cc62882dd10ee086c02a903107c50f7617a8259050a13d41d08001066204a41ee81eb18a2226c91e919305ba0a6c10d8f9b003201644c3842908dd0f76628898520b50bd614283310c850a161d0833102520b3414282f5018a02cc6288215042e212c57d904105be4a0c4eb8f77082242dc7458e950a562c0a062c1eb01f203147fb42f587420a14198812905ea0964420883885eb0e84142807b0662314410a8217002e09742469282850b0e84198812905ea035c10e800105c20b74410825918a2086c25c83d90cae02cc7e0804909b231445378411089e0f7430c8299085620b42bc84e110fe0a143688ed294df3b8c7bb8f88904307ac0008820901b157c2b442f587420b741988129101a0e84198812904ba2c4416e800118a2086c00b8019091a0acc17a84bb107d210612e8f192506203241ccc511e61203662884d90436006402a8059130a07a478c880d21dd20866778ff28ad306848098e78891b0a642b4818487430e845378001066218fc171820d107111de0f592a6874304a41d0845514de0cc416f8477091a0acc7b6884103d6031c83e93c71042136489b817b1f55123612e8f19091911de1d082df0c6a000409486c3105a114c22a8a6f066209641238269116a39cc697848d0566170c7d58c5305f211da246cf7718a208621d0ca6f05c60b0c16082bf25060e84802825d1e32010492a8f6b089a117482680ab07c50e8653782e304160afc1988249180641342468f99074135de5958f609a5f1fb426c866a94df080c000833114de20e66b29005113620e406383e294df08040948a6f03d24ddc601902304b9300e12c8269180529be17081ff040200040948a6f089e33f412e83dd026604ac53b847f011a209a67ec247049229dc7654a6f85c207fc19882cd1f322dbc4e88b711652363c89f8b510e6e) (ReplayFast.packedGroup 6 0x94c95a865f0e4129660f5800d04b633bc95389cb85ba2eb440947fb8ff6113c61f40cb8196008a485cef90a6e18647c28c6113de3baa225c4b9089520b66c68d811ba235b40e78dd8822f171408b4821904220b2466c90b14b229a2426c4451199159e188824d04b9143e26c87f289c3143c1c2446d89c24102173c9cb05cd03e607c8feb0309071e1e6809908da071a04bc097038e159c4264a41802a301a295c1bf13fa29042958a3e838b07140e18bea980f349c5b6430fa5764a4c1874b71a67e3ef2594cee707723ba237acb29146e1bd45b84beb821e2faa601d27d16fd11b623683b497d7233490781cc977f169c75c4bb98d1a11325cbc13f164d2e0654e852f17012c0e0068b02968313ac7e74b2b8a524b3a581d23101f114be297852b16fd2b2e3418d2494df36146b992791b3d29a62448bbc94b71a0c07c48c397aa26140a68f26830306048de840e88d317fc46143b188d20ec21dbcda5076e26ea377c7650ddd1e065ab8d330f011386270917094af3bcc6308e96875f4d8c1d783b4848b3b9c1228ec4868f4bcc2ae91af076500b61a38c611ae63a5471d8e8f1d223a4c742802d0682012c08081f120dd16fe2df84709493107c2098f00897b13447598dc7005612f40fc4a3189f6137a514c4f519a1284620b8f2093e30b1440149e5894a12a42558b968c8709c432149139226124c48c46b184221ac23d5c7ab2262298c2438a5690633f7c41848f584de23d24e7c26f12712676405873487470e8c3f9498784a639e40498d5092bf2b2c2438ad892a744445348495179124c678983bf1c2922ae13388aa897b1c4436684bd1ec115462a882b4910715bc441490b94b2297a477c4e7237d23065cf8be300fe4ce2448ce751cd118e631c82e88bcb179433986771e8d15c62b585708193261406447ab892a1eaa20cc00d0831209e16f8d188e431afc33e405580aa1c821dbc099076d1f2e22a882681eb03d44c346938d26323a347c60d11dd01b6347806c8b5b13c42d64479812e1f2a1b6c36d08f23dea394c729099e409a43cc879031a062c6ef48898f06068243cce5b03123852420cf731e4920e67598fbb1ec11a7e90e8f372671184626a86112411195600086548d1b1a3434f482d94c212245df4821892a11ec52d4803918e1c9a3f8c24910811f7614a80cb04351676357859c8f6b080c7eb47ab893e29ba3d1c90b12a60c1c48c479b860e293a3a3c08f04da224405b416182c21b8400284f70c8a18d439780130e8e15e43bac00110591d1e16f831f0566414c75c42359f023e547f24161800a13dc11a81610af231442af83e30e5e003c8028216887f357472b838d1ca5058611a82e30dc2001427b831f19fe1cbc57080110a060c7c0b083e6870f17fc09d8387087d08d63a382dd000a13dc3978011001e33fc10d8bad18a208d435f83e68ec33b1c1de8dfa8e8f0804101800507ce33fc3a3800509ee446c194825d0abe0924134857909be1afc8244747a11e00123a0c9cd26b62b5a39dc46f08e208440ba4729997a05c47fc472184ce084a37fc2010dfd1b867c88004832f48dc9294193832e064c02646df89721b1a317c013217113467e984d11d6e138c75a45d7888a110c3d145cf800204422abcc07052914de7788c611d290fd61869247160509167468eed1ca2091476b430f96de14ac5b8426b9fb60972130c5d703ed00160768004846b34ac33e41298bce1632076c23504fd03265ea87aa80af19dc6e64005a56e015c0948ef9000a03241ec8f6a8193015c0948ef90192015c0948ef907be0f2c0c240c984b218ba02bd2b700ad031627792c280af032402b80c5000a095c12d900318a21d82064c31f00af0314002812900ae096405980b101ea03b40648c5109b20c3c1ec865705c2114c1bf80151af62fac1ec837f0c9e1b0c12f907d0f6a1a6c34b845504d6101c9398c251192170c13040c9800a015c0598259018a0c3c22a80c907ea41f431f923687eb2ee45fc430f80ae0014059825907be401406482ff93ca473a064c2e10189015e062800502520b8473880c905fe07ac1ec847701f231445fc8057002a063447142ff818a001473882e119de09742af80c905fe388c8e742ff800a39c406281290b9e0b7c17082cd18a218142bc8f8118a6005415987f9145e1a8408c806b199d032600280c505be0b8412e8cef037a069c2f788b50cba31d406481eb07b211dc47685368193069c1ef80c91f020f52062c0c504b604a417f88e304ae001406b82a3054a23240c486e085ff031412b862e84c3073c6c882210df908de7aa91b2818b08dc0028129059a0984062809f04b202cc1fa82e3208600546bd855713e248f414382e50c9e35ec07680b10166027c17f8fe70d2e0f54187822104461b7a2abc6a10aae2cac11083d90dbf1f446e243f5818a08dc13080d9025200141308c51016208740598259059a21dc16e80150c9e086c00c83f507b2195c36f82e5061e0a6c7cd923c861f35ec00a8c251fa607dc38787150e3a1edc3a390070dfa00ac3379313061e062c464829924aa1c847a983891eb91b7e3fc8a33146228448668d070cde28a21fac0ab01660964166895f0aae15744608fe6818b08dc130800502520fd41718e7117f2410c00a88e3030e232415380c508be37f423043f5846e098406c80050252)) (q (ReplayFast.packedGroup 6 0xeda02ac2df0566097402a8848811b022c0b080970b6216ac2b685730aea0b8c47f82c1011a117c8e8860f15c219aa04bc5ab0b62145c41e873504ae2232046c08b02c216c42d580db05c60b0415f84bb07ae3dac5ac856d0ae623fc4638575008e0acc12b808d03e2117422685d71fd60614179820f012e238a107d00d26a107c646a844f086e0ebc0c282f305ce238c7fe80978c86025a0aec25d0566223417b855681cf280406fc49f1575036e04581610ae62d64847842708224bd401280130022003c2b685ab0b6215d4166815d043a0b74170815f060a0a5c12b831104c2036c1d080df18f6039c0f8846f0406073a0f8c6a31712363c59841cf874209c456d8d8f15f9039e4c4849f13b1037e11b800f06a20f5c802845f10de086c346844d200204dc368839901be0a4c1e040df8efe1e0439c867f0d660af459740db846e0874847842708224bd400885730ada15d410783e118f612ec22781330526351c06d825f04061cd42d9865101be354c6a28d43039e356206fc25f00ce055c2348cf5071a149c28f870d1c5d036e0f88013001e0534012821b245213ec0e88163007e039c6ab8d531a8a139c0fd834522a100fe06d806701be153c24f89c913ce00fc4ee429381ba028c6d18dd51ad614846bf420f846e0f5c22f868d089a04dc0998d2712a6083c4e280670649098611b85b10b3209841eb8c7b0ec221940fa870f0e2e1c4438e878d0de61b3414983a10586097c37087d509ce066477a42c390de086c80084630532383c6ee8fb31c150a6605283bd146a0cdc5074293887e04cc14980671b320ef46a4429389fe047c08081891c15098622f868d089a04dc6938953041e288c24f8b3e841f180415e87370e960b0a0afc88d041e26720aec08b02c215cc5ac908f084e104497a80130022003c1a885ab0b6215d4166889d0d4a083c182829704ae0c4441e8261056e0b7c1608c3110e20f5c63d815f04be083439a86610b660574149895f0532025c19889fd09122a6a198c02500ce20b4293851f0662028c6d18dd71ad6265c6bf43319a8e1c346a94299930212244d14293852608bc111918285270d3c110886682bb29bc370886504520a6452e815d0525057e5e7846302be0a6478f82f3012e3c5c0338271197629ca14cc29905d727f424f8aa2853310fc14c8efb1b3e0e34781415f85d60bcc13b89cf11ea0774035813b02be1bec3b991d307260d9c4b142eb90660a6471d8e570452357214cc8650f921c3c396878d19c23ecc76c426185c62f4c22a88e0841f0974159888d25060bdc14a415d80ce025a099c133093e23c448b8d8f121104ce4a6897f1b1e240a04bc92f093e2412046ccb5041a402c39a81c30b89022e1518299012e33fc00285750b6216ac0458f1907c201040ae8f2f016e261492a81c103921cc423883d508922682045c09719fe3c6425d8041016e261479393490116023416087ca8257371c46b8f60812f0a6415182cd1f2200142ba85b10b5615b42b9825d012e0f84130821d02560b7c31a88b51f0208d47038c750136119c75786611072083c53b8459148211347be8a2c82570a8c230845f025604cc1718cb51bf909867c880050aea16c42d5856d0ae6025c1f082a304ba0a6413082e105be18d41758131024e3df422c8f81046a3d5c22642eb847a00142ba82cd0e424c543d5426187c20a8c7c8800504ba16ac2d8857508c2117c098812b02661f34130823d059a07b41718c890e41098609581330f9a0a64151887a812f0a8c12e85991f2212ec1eb8f9d012e0b8445a845508a63ea421e84530c36134419882eb0fda404c335813f0b6600546bd8c250cde0982175cf7705d60cb400a4331897a2a5a04bc2a304ba0cc410e809686630a8c12e8331012f0b8c4638097024e04b465a8568812f0b8c151825d0582184c0958133196a025c41f88ab03a1184e7b58f7708ba22ac2eb8c3086630a8c12e82dd0662049c09687f10ad10cc67b5825d1f3a16644858f7708ba22ac34685d71eb6184c14280150ff21e8c1988a2c8c271664268861309f6275c00a8ef911c60b9c34080dd11ae3c2a4ebc2e7139746fc7df490b84ba1344208812b0266113c3f88987049a008c024820909be16cc48580151af6309460581f50e2a1edc636490b85ce061450b8fbf103e1c4436681991b7e38ac06e8fce91a70c344b0487b8fe221dc71947218d421c82424c64510f63d2a390cb571a4e2b4c5468c45140d17162e288488dc33c0c77f8e571d2a073c76446a3893e121c51d42b98572003437042b98572191c15c890b1a4a234c0068721000a26b4284850b0d45242e15c800d20d60012469c31f05720b8400689d6919b33fc002482189ee00123b7d2af09a2242a1c8cb33175e363c4ef42b994b2272c16e82e114d2003400282cd0bba0ae443b8cff1a4a1a8a15cd0350ade19b4159828109ee10640068203078a42648fa8fd704b209243538f6519de01fc8ec8b5706a200341ef908f276610441b288d3119a208415c900f25490ae62948851072212dc3b7873705722c92469c21d17d6003446688210a52403c4694beb9e7a3ab48bf8f3a94d3003400284f718a2136445d906d04b9272e12d800d000a095c80184f719de0c7c4e5841910ee4c9c0dd83d50e45296652c872183d600340028cff25ea4a9c12e80110abe) (ReplayFast.packedGroup 6 0x43d43f3423380d6077435b852d046608da1f0c3d908c10f7e57082e287bb14f411d43c18a1a0b921dbc42509d10ebe82182591ea90e86025838b25f90d76273822918c60e3429943238de2047a190c27d20fe12120b6c16d064101e6445807882db0e841ae832302da4c6a1d0c27f06b90e7635d88951ded0d7602e857507ce01740f380b316050d163128fca81cb124407242958046081414a432580ba0c840f380b301fa2c0a190c05d05f315d41f3419786b60d74265898c825317e4192405d86420be402e90350aea0f8a02ec39d05f212ec35f83d70642068c0cf81c30aee02d43c1819700ba04a41ea41978aee065c1a2439d85f212ec2ae8f7910090be617c855d1ef212ec1ce86571ba50e7617c855d1ef212ec35f839d09aa0c8c0d08fd717be3f6a1cec2f9079a15747bc813109761afc191857703423f6c62e865d204e0e6600084b0872721340e8437d94920e721a2cfd706fa0f5217cc3450646422c25d9377025a04c417c8f191efa222480e805d0bba40921a2c39306461afc1a285ef04c618a433e43939f2200fa1a7c1bd05710d1631685dc8663041448d43258bde117217dcf6b18610be635f842b085a1032172c21d04fe180a161c19d05460682160c12d008d0afe35e84f10ce615ac2d488811d010a6613e818085273b841ef426184fa2cac24242458cc61a3a11bc27905ae0cf2104c13b222d07d60ee85ff05b62fca0f8c13b2529073e2be928e838f0b6c7ea418183b6019c35982db25c6457a0bcc0bd1f060aec372415f82be1ad48d8415f959e1abc568415da5620012019c7930065055646d8c72826713ac2768f24822f220c5ce801a821b182c43140fd847209fa07dc55f04ae3f5c2bc40a780622d6c05340d580022aaa02dc4f100b5023e00691c2811b13bc44240558c7a16b2012c001004a16bc00286331fe217e40b0403f8aea0012016c3eb222645a2012d2ed00aa13d4153829b054a0b34047809f04b245b4002857502b616ac2b68735004a0f84802863f0bfa1044214803f043a0b7443b845f0a2a00b42269381011a0484099871b04e22002046c015145e28cc3fc8f670f4500fe8b680050aea13d431f85fd01aa1cd2016cfe710960bf2012c055011e45b4002815b0e6a16ac2d8857504b213d4153829b054a17441eb86570c7e12ec2fe8429089e023410e82dd0412080c09f85150baa10445ea88c3029a00944178163007e00b404580fb262a04840e740fb8d46039e57f827112c100b601683dd1dda1554122403f8c9e00544648d7b1df207d438787170e3a1bcc01f87a30ff2019c37e818b0772141a01fc01505ca4c5480386fd007e062c48884871231023622784110cae001439a856d0aea096404f82cd011a231c1069043058208444178819138602dc01280e701f62a8448f82f30f622a6207dc64f002a35ec77c86a11e7207d478f82e50e1e019c38e90070df9039e23680e705e642dc1dc8e9081cf11b46bd8ef9044608843e840db90a62bd2047c05509ea0a6c152808f07ce0f842ba85b102b616ac39a825d0c7e17f421480db05ba080c22f91b31c0e025a06dc3e101ab18fc22f83790d3a0b8a047c05509ea0a9c15284c9000a011c2cc85750b62056c2d5856d07ae1cd412e883109f618fc25d85fd0822113c047821d05ba0824101813f130e159c01180fb01aa285c17388ef1f7d03567b288e3002a23246bd81871f623a6a047c57509ea18fc2fe84290e6a15b4046873b11fe40041238fcd05f60352045c9b104e223e202ac0550116096412d8cff056600142ba85b10b5615b42b9888d09be023c16e82e1046e202c17c80db07c231bc22f8179012e0f5486981bb033e1eaa06dc08b00aa096c159808f05ba33fc00285b10b5622342b6857309be202c17c8259046e080c104857507ae12ec32b882f0c46067c0868f6d0fc603f406d80150509036e7858271161a0c34509408f80aa022c67f80050b62096c2d5888d0ada15cc26f857505660964941883d10160be406d83e10cae12ec046819f1ec6210c7b6808f0b7e039c07e827702a903f677c8b511651036e11a90051fb6084c00c87e2812f3e541ea81c30376072499a8958811b1154171405581b6022c0b085730ada16ac2d8857500aa0b74170808d07c2118422f84b1012e095c1888237200a3684752866a812f15b4446815d04061cd2046c08b01b6015402382e105ba05842d885ab09762d64046830504ae0c4404b820320163fbc39a81c30392045a04bc3d71ed612ec023821d0ae615b42d585b10aea166404b845d09623684335873508c613ec104817501fa0e647f5846703a2170c09b815f030228dc5a38b5d12aa2bcc0ea8165017a160c864418189a2309446488e31af6294c387878d1f6604cc06e83bf1b85057e77c876f053204ba07ec4d1030a03f438989cb184a108c46440fd81fa25541388af281fb238c09980dd0d01025e7b584d1043a15d42cc8411089e235421b81810e6a100c27d85150aca061404b89cb148d025e46488e31af6294c38b86f301fa04cc01f8680811b15b4159825d02be20ec00c815d10dd015604581610b6216ac2b6808d05be18d404b83e1046a0f3c0e382df16b207b44dd939d00a9025e04581610b56023416f85b101b615d425d83d708aa025c5ac818503e2083e7d380e683e33ff41734097a5e6))) (q (q (ReplayFast.packedGroup 6 0x3405980f580360972074c08b001a0fd4246401981d218f40e5808b001a03a41ec8afb0a8614fc0f5800103ca02c4055824d08a6094c10d80190c62070405580b101661b0c0f5800d08aa156494281c5062211bc07a42538c1a1c22126c001102620fc41341e5800203f436181eb001a33bc409860d1555072e32380e98116003457d82e101d104b64d8827313a903a6361808b001a2bec11d8073144e039e00085f3001a18e2045cb1103ca2c4417980e903962ce404585450ffa15d4170845501ce149411d91ab211e0f5c09685f1023a15b461788a516b20e54103894a83972c442ba849301cd03a60e58271162203a459c85750ffd072e588824d129e072c0748b3920120c24129424d96220934486857501d22ce480488d304a734dc045424d81d22ce458882f32012344439a8207128a481404540e9849a03a4486805d12c204b446f424d9622079624f81e504e215d457f41e59622127c0e5c57512c106f616e921a82ab15141708584825b04b4074831d02a904b61798b11025a1b143fe854505c216147e8823b19ee46ac281412d81d20bcc804808b03ba04b40aac49f121904b699087ed023204c409680ad12aa117440482d5128903a658882710aea03a457f4129862e1f4a074c271093e283c18e848709322bdc579817103d2337200dc01b025203a40f5815504ae096412392a702ba136413f81ff0fe5055607486bf03d6006c094825704b24a9c3da827e81d3006c0de82591a4a33bc07481550492095c2bb80c70252157c39181e7110e072c77b8461056a3d3c53b41cb8aee00147c8835b1d86109c228807f172d03a62af92b5000a006c0948257048e143c12b8129056a03a400d82490396082c1068a7722820b9447341bd81da03a413f415580360ca4094855f057208ec277888681d3006c1248257065204a415a82ad0212154c11d826909de080c0ff8155100d006e18a855f003603a418a855f04b2093495a827f1a4a095c1a7812904a6136c09481cb04b20c5412b834f049a157c95a80e904a606f4172828f150609fc53581e51a3a03e60f583d901f107960f286ab096e1ebc3aa848f18f227e20dec27f19de1a2c18082e512620a1c14781bd061a281c5fc8150837b09fc0de8cef03d60f6447680f902822bea147ca8713562b5c3998a7a84a74e3c3f0825307b221f2129c89b072903a618a824d0abe094c00b825904fe34940de883703d604a40e58257069e33bc95a91c500360b9435080e90dbe410c10991d1179d03a613f868b08ea410c00a80e8849b0d3c12b81290abe0ab41d1828f049a08ec27787b308710e8e12b82590abe094c73c8017075e349411d84ef10060e8a1d7c2ad087e0b141d1434f862a157c4108578849b0934627431584b204a42af857704ae0ebc18a834f000a3e44397801104a6197c75c83de88734b0c11d431584b20ebc677812904ae072c15682b51f2210e432f824d050e0a3c18a8eb90f4a1afc258800f24aa14348b1823b18ea11ea258ca7708c110e612b812904b20ebc2bb855f238a094c00b80c31a4a48dc2ee872308720f5223dc7e1072910e6821872707450ebe12b8577039604a42af827f256201d40398005250a0ad41568a77049a27c41d141e78d1a11ea0e5c2570396031c19481e704b24984124827f0aa61dac89a41cb84ae09640f3880c8253157c27a8579025203f427a855f0cee0ebc26f85f50bd6072c1f08562875f19dc339880a8253359427a86770ce609640de855f083212c4094436fa03a1434156828f0f49045e264800481cb078c85980e480df12f473b806f1d06045c1c48e7b243e0ee473f411780de3a0c1d784bd1cee392401c84ed09a207e438886cd0e2e1d7c38786cb11ba045c73d85010a66153c21c836f07860f8c07983bf1bd1153e61d91888a67134425e8e771c9200e427681f90e221b340378e83022e39ec8c4861b0e2e1d7c46e84110e1e1b2c6b7875d2319045e25e8e771c9200e427684d103f21c5c3af88dd03e6170a037c0fd1ade13bc1d784bd1cee31ac037838b1cf6142c2a39211022d01be07e8d6f075e396403780d701ba0f8c6f48259200a223a037c4bd1cee134472480fd1ade13bc01c84ed03f21c5c36d83af18d601bc024804b0a1a16f473d87e9100d141e2d3880689a3392472c82210446134225ec4bd0a0e13cc835835b01fa0ebc635850d0a8e18c41f3829319de34948c8853310ba1eaa299cfd90f2d149e06b83e68a4311542a644bd8a0e13cc397801120d637a41ad83af18d611542a391ff0a12314445b8349267212f2283c507256235ba28fc21d04fd141e72c850719fe37a2283c4bd1d0603746158e7b13de39221d7ce49075e16bc74143af8a0e35bc28c83ae8a0f4ac473b800d06a2141c73d8053077e25246f445079c9239dc07e8e830b32396427fc03909ce088c0fd90df0e790ebe741859906ba39ec1d78c2b19fe39fc1de8de8875f017c0068e77243e39fc1dd8de9075e13a6012823a89a335bc07e8e82897b0ef473f44918796195a23dc74908bd11c60e181bb033909ae63a826a88db22647de4145828a2ee2234c8411ee61054790444985b6282a21fc0011c4d0afe27a82bf103510f623d848715a510b66308d751d3e2fdc753440d857208ea201c1a713250fae08882c510c2008a145c28b0c210e761ce8578846f) (ReplayFast.packedGroup 6 0x30c0e2859a818707140ff800d01860e4421880d513c6127c4c540d583ba48d43a787df01aa079421d8a21093e2cda0f2ca37093e2dca06aca51093e2eca061c0c703d60b840f2824b04d2173c2d18314807f00344d98b090d6e00fc06180d5049a2c1c36182e108a608ec582805f00e604ec513905d0c5a17c41688add07b2081c3ba859e849b0354061803f136607145098d2705a22b7447584971619035618280c3007e0b844fd81ca81870f84585800d16122bcc29489b3038e036401f8293097207ac4d9800d16122bcc29486b705b62c0460b8b050afa343456e800d211e00147b582fb02822dc420280c30bad00fe07e8519001a2c2435b89b303ba035416682e105ba0ae45858add0ba213c415286210fca1d546588339038a072c50980b1061a3e2c01f8cfa81ab03f41a28b0701aa1afc02e831f091e072c05892850bee093206ac345160e26cc586861305b62c2c1688add0c1a1b0c00680d48c27003458483d9160215f428c86b7038a284c65090ae868b0d1458681c50c0b125c509434593660d1416d82d116162b7429f85430c1a184a1a2c51913660c9418f81cb01624a142e885ef068a2c2a078c1eb001a423c00d8a67000a41f42c986050a7203f43ed80f1254d19fe00d90048cf7006c9d6466998b2012c36e4029897600a2331c1891c8d194617082628763019c54e400180020ec2327c0011bc5190e0008d1687d700041f5440d80021032283c0010a0d0afe00082be832700040c9444b8002112a15cc00105710236000808c80ab000402a44e1800213822efc0010bbd025e0008096815f00040574639800228a2319c0010c7118ae00088828c53000434f45d78002175a02bc00100ad073600081cc8c4b0004794462380023c2230ec0010e55184e000885c8ac300042b04611800222da014c001005115960008564870700041c1460f80022562300c001110115c6000857082b700040ad41b7800206da2fec001105517d600088228bd7000430745d58002205a2e3c0011029171600088128b6f000440745ad8002171a087c001021d0136000804c8b53000430e45a7800218aa2cfc0010b3d168e000876a8b1f000435241d1800207422b5c001119d15a613e927c8a8f13bc2858546872700041c94567863a4c822a3c0010a8e1984412436d80021af432e880e817f0db464a80bf1752125c5d242bb8afa41cc15d87850f8a1e648cb85a28ac7076c861455983ba27ca0e7c1e104fa073a2abc69120f9155628a86b08a9f09e46cb453380022092083c001020d143e1409168857b1d3c3a587390e7e499c15e44d18bce17dc26f4303818e0c0a134c2490aa64a9c13480b10dfd079683e8d5b03c90c5610188be8347252412e411183d240f4833901f034503c62c785eb04b648da075c001062a03ac0788110897b0b84188847a891f000417085ef034e15bc2bb88830a7e21b217cc11d01d233dc09a416b85f205ac5b9908f1b2a0efc1dc8d491b3202449b68657079e0f5c8188d9f04b619bc6c942f982d62dcc2498b6c82d70be402e8a3702d6352405283bd12aa09ac6cc416ba17636541dc8d99012209ac12d909f02d6364a17cc2f905262db44e881df001a2dbc00d9005091e2bca246cd5d23b6366a1c0c3cb07010e861c5926e8223154c08882b284d715741ec934f0cae1c8a064c26b1ac64ac473483a1077e0ee46f08e6d01e63f6c064932107cd0e862ba826b1ac64ac47348e4f077e0ee46f08e6d007609642ae849119d603cc3a387db1cd639bc1c4808a86bb15743ed426b874233fc12e84f704d6459c2cc855f1c7e37841de8e6d0fb630ac737835d1cd509ae1d084f706b617e42ba83a119fe072c6f083bd1cda0f9c1a4826a8743393c1d082211c7d0e86734848d074112c6802808a891b000412c8e4b1c9e38fc1fb870f0d961234735838b009612c47368657239a33ac1e18c591cde13bc2d785bd100d12c638e87d504be022a246c491077239b21d0ce4f1cd238fc1fb87170db6378412e889101ba0e847ce83cb1cd511ee306938f2096081c2f885e311a10c0e123826d04021a5c9c58757060511d63fe8a2a88df076c81f911685fb091c17e81c3046d10c659a82db05a62702047c08f07cd100e30f806e880343ec37643f589163eda1efc005078b003401243b189ea19ec0db43af8d6e372a061c0c30aa609fa1d1c0dd15bd0dbe7d28aa2869f16dc7fa4331952e09dc4aa432983ae2f9a18bc45d1f7a130a083d1f7020e0cc45ea41e5801a079218ac00117190c06272873c825b1354096403386a200ca179c0cd25a105ce0b9843085ab02641d842958ae6208200dc00d0035005e00b87dc851f0ca482741cd9eae07320f2c01b078904b6267840081eb05ec334924e81d346ac11d408b81160714147808b001a2bec07a848d025a079492082db2496077407492491ff6363c24e874f248a1f7c14a82d505ba08ec28c844f23e2490a16ad25b16590a56006812d093a491402f8cbb089e490a147c08b001a03d4246922d038a125c92440f58116003418f80f503ca022c0068afb051e15dc67f803f04990a3e079808a849b003421c41e583ca1aec045800d15f60934170831f07920ad40e58109000202c40558b8d080608ec1b78294849b17bc0f241c5863a07120f2c08b001a123400c84932459072e00680f4838b)) (q (ReplayFast.packedGroup 6 0x9d424f80a685df028412682f907be339410f82ee861f0be41ef821f049a02842d7830319ca0c3c177ccf9094e1294337818d05de1e84250430f89de0ef4684855d19210c0e1df82f885f7156c299932c85f3093410f82f90b5e0bec28592e7060616bc28592e7094e12a4252831508a22ed418789e4862b16bc25584a7094a2e945c7830f87a2151a17dc1ef049a087c17c85af184e0bec0628303895612a422a845317462e2c13e83d912c90bee61684a9094a0c0c18782fb16ed0c3e2d784ef08a24b0a181c4a516da0bee1c580fd17a10be60f783df1842309c1268c3d045a0be42ae855f18663064043877d0e320fdc60942f9814207bc10f8c2707be308461e824d045a0bec17c8c130c3e30e438a87b70af219b42ec42fb8c3e0bec61684cb1826318411f838f0b6a2f448d08c3685f307bc6138c3d07be3084126822d0142187c17d8c2d043e15cc2b685b110da0ee417c8c3285f70e2469e91a285f312ac1e583810526113c5c9421f83de0284126841f184e1044211841518aa343c085849b077a34240e6800519ca321c10f832b19f2095c6548083014e035c06e811d17dd0bbe38c8c87057713ac10f8caa839b16ac2d881cc84d33f148d1424d83de028425584a7094a306c63883bd077e332465f855d256230ac27b908f06be2f84662841118961f240c4870f0e2e1b2c3cf8c590942334c33687da83df028412c8269194a31c40f780f317c200ac3d6870f0d961d8c0438cc90922331467f8237197d07be1348c710142096c12c8ca503de33fc12683e7197e334c5ff84ef0e1e1d8c0438cc91fb60d248c9426983de0964254826919fe00141f383e3200a01ec4b980e90a1a0aea134c1ef04b212940798155081a09a41499005239d09a60798155081a02cc12d81ef0956129c1ec8cff000a310455489ff0692127c55741ef84b202842d781ef194a334c126ccff18e232fc01c87ad0e1e1b2c3b180871992124466281f98712468a0f7c25903de0a4c8028cff0b6216bc2d5800d0952129412d85730ada15d40fc82ef049a25c41388b0e849b00341cc86610a2e2b8c045824d016a051420284671f710936517911d002907e600684a7094a25d41388b1283df028425584a709520f5c2ba81ef172a114c33241ef8aea096c1eb84ab095207bc0fc8a45093e2e620fcc00d17aa16bc227845317b247dc2748ec3056907be0568171264216fc0858654814302846218259196e328c0508c4319ae33fc68d8269181213b4110814f07ee34b438784910ec6021c69c40a199460ef469c855d04d230240f782f9196e006c8d38c751a5a093468d81f9014227bc6a085af0fb60f9c12b8348849b0ef469c82f9196e469c6968269181213b412642f9810607bc0fc83bf1a3507e61de8d3904d230240138f91211e30ac03784111a5a0d0c02581f92602040436742bb88a64b9a134d2b11a360efc621825181e646aa126c14f19ad08de25584a900960e2c1b841f9884e34fa0a7c039095612a4110804b071607e40a78370812f30c404b423385ae27620f2c5ef0bba098a0aac00d09de14342de92e7083214ca08ac5ad0561037e30f91d51ae102ae0f08f348043331c010825f0155006607583db022a03ac06f803f24ae1ff4328803f126e03ac92b8155160e0f5c58080bd01be00644d9806703b611d42f885e308a615b426f8b05040e1bdc1688adc82ab037c075803f24ae1ff4360811503ca08cc0aa831d04760be42c7423385c2037a0f2c60516190456075803f01be03d61ed854524ad03ae01f89371366076c06f80f5059a0b4416b8add14e2183408a8b090d6e079428c853f0a8608cc58692230b5215ec50f85a5160e1f3c07587550e4908ce0f28519022a2c2401f8937136603d416b8a7101be0b4456e84bd15d23d141a541e581be26cc07a82d115ba23ac586811516121adc16b8a71007e24dc25e8ae906120d2c329874d0f8207942e8867083cb045458480df01ea26cc1688add0c1a0b3401f89370c921b0c2b48b06822b037c07a89b305a22b7430682d714e20b3429285e3095d043e09d82ba81eb03d40a88b0681eb03d43a786f9007e24dc4d980df15e608242298b0481eb00fc49b89b303b632c419e8b090d5a15d458640f18dc6457a06fcb0b007e24dc57989b301be0a6458440df88c22c2c579803f126e037c58089b303020f6c2b9835b0d8a4d1c16d91cb160a1acc07885190a7a3eb456e861705ba09447b582fb0ac22dc4235884e81e3009411d80e90ada33dc1d9839481bf037c23040eb95d240ec184805d1619037e06f83d71611037e01f893715e62c2c14c89b2807f02ac01f800d198e037c4d982d7161208cc57940ab8cf6037c063803f04fe49842cd80ab04fe031c9308305145a303c11b9097048e0a1c08a869b0b263d547cf844d01e21172055c27f018e4984006801b04da02ac2bd8a37149e262c13c83748157031c13f80eb08ee09b47aa869719d602ac13f80c724c211dc85d80b1001a231410580f1009e0c3c2a686f505c60502055c0c704da164c13f8f5508ee02c405581eb24c2188c10c8683104e043c87e40eb848e03d45f640df807e29c4063827f24c2280433d80de81ab15f484a40c38b9e0ac201fc03f01860c1418180c7038a28b40e580ab0162035494280eb057103562fb85e70d91030e01f867b007e) (q (ReplayFast.packedGroup 6 0xa40798cf70076020c21485c1016e015425d89490c5e47bc026405580aa020c21484a516da12645c14055805200ec0798cf7016e020c21484a70952129402e8b7716f60f9c20281cd2115010e04184290052010c01d80f319ee02dc04c832500a9026604c80430a3e327c63084210485010e04c8043009208b43b68719036d010e04184290086026411591990956129c252821d046e152c2a6836d16f60f5c5b042378132301464f822119a508ae041863f0c7a33cc1168c050eda1c640db822b19a506de1fb8c9e813302640fc86cb0f7214040218083085217041b28029007603cc28f81b6813307e43b68719010608dc04c8bdb054e30e45f4423783f21b2c3ac876d0e320d0463182370842311a11bc1f90eda1c6463184e5010610a425482a1054e31f4232861b062d026604c8bd6836f0c0480885990c360f9c1f1919900ba163457180b6808713d404140038052000c02184f90105000e00181b7046e31520dbc1b7000600a425593010f1e1d94024824d1a2a03cc62c8bee849b012401484ab1a2a31648d58bee836f000c2088237082e06da11bc0030052093411f878f0eca09a411b8bee84d3020c25584a9009646341bb8d1509f60bb2126c0830542336a10fc083036e0a8421a8cda836f00a4041836318a9000e20980030eb21b2c3c69301043d000e04184ab094e12a40db9301047e0fcc1f8800300121304262835906ee0e241c5876d0e3209345eb82a117c90936126804918d10936041827f054208741fb8c76836f1e3c3b281b7043f07e4041821f183e090e0148c69046f03cc08e421f846e01246028389045906de3c78765046e087c0db8049180906de10f87950e32012464f827f09da087464d4049865e020a014c049077e00a2042c4f50cee16c42bc40498106132404180491a2a13c404285af04e902160428028809300a402481b70e2a09a20dbc791010610cc2148c5500ae343a024c049005206dc5f7838d1a06487c04241b7810606dc80e8632836f00342d5808302b600a425283bd1a12157467b83b518f615d41eb919d07fe06dc233811d1a1e31545ac84171499015e20b93008093012401484ab094e12a4252805716ea2ddc5af83d912ae029451c81fd82e207a40ce40578092025462a8029010612ac25384a9094a015c0c48a35147a28ec1ec83d7077a34241d484f5232619dc32e824c80af025401484ab094a015c12181fd16c5090e04a8049005212ac25381e9033a05c45b081fd879602161de8d0880af012404184ab094e015c02e81e9033a070c0b88b6107ae40c202bc0491496020c25584a7094a2dec5b18bdf02e206740dd84f50f2e163426983d5177210a42308467036d01260148083086a321c04184f5086a01242cc85af02b615b468a84df197e139c27d8c970f11012604184f5009210d425584a5077a34241e5936d232622845b1801100ae017446040498106012421a8d028093020c12181fd09e2012404285af1a1209d68c986730cee16dc9a6930f1a9a0f343004049895612a406f837117de012411c901883fb090c68a91a30eda1c6413a40858ece1dec3b687190956129c04283a7097e07f464342759a2a09a69828cbe849b0f9c1f1805d079a0e6451c4243886a020a116d1a301be3012014c083005230341168435184d08fe2dd810306d508b6116808309ea00a4606843306ae0d4c11f80550c6630f42d585b102b6306c31c861b0c5a304c5498775146108fe116808309ea00a460684330ce619dc1dc8413186630dc2ae934d23b60e642c883b302da2e7a116c08309ea00a460684330956129411691db0b82110c11f86730cee163c1dc858d18663fac5c782d509760e4a11fc029181a020c8ed8441185a10cc2528055233230f4229838916d908b604183b9186608b433986771a9a0f34300858f0a2a4c3a116c08309ea00a4606843300aa464c61e815b05520a8460d930f1826308c12e8eaf04462a241018e06805300a42088083045a1e449808429186d08b638a8c13183608b461384ed047e30cc2ae80830052326c11185e50fb630f211fc22d0772309a116c029085e020a014c083005230f402a863d057d00a60148c2d012a309c04cc421043d025626480828053020c0148417084230dc61385c108823f7427c402980522f4404180950992309a04ac38f045900a60418361184e10840418361184e12ac25283b91866339c1e58095013200a45c7422d89562d741dc83cb1865087e1c48269081107be2ad85a681bf12ac25492fe814334541c68bee810707bc04184f722fa037c97a908f00224ce421380a1001a33bc03f9192814302840f7824d0106037c10f84f722fa157461592f5211e109c11f80dd00224ce463d83cd1f2212a4252822d07ce15d42d8897112b62ee41cc88fd149619840358f3f004a0f7211fc0a3180108b61eb844f23260d2412b900512e5087e27b917d17a230ac616804b0aba12ac25492f51f2200446068c1318f61f241e6870f0d9646341bb8c3d09f616bc04687da81bf020c05081ef1f22423c20880df181a304c3e4870f0f1a4c1c2138c3681bf020c050908f08223e441de8c5f19261f24387878d260e109c698408386060c3c17c83df043e09340508d1519ca138c116861f05de095c6438ca900620aec11f80830e1e1c5426384c50e3a1edc12180df0bb2) (ReplayFast.packedGroup 6 0x13642d4815508aa023a064cdbb033901de4b0895b092e2432037c43d01b62b3201ad36515a6126455a400999fe13dc847872f001e002403b803509ee1cbc00784c91f22002403b806f045608b41eb800d01920e1422f8513004a274a064c07700de00341bc85890e6a16b401282b080ef19e433a84e10706111c3088589205101be6288579070a111c3ba40358b6231441c2844f08a21b1a004c00909ee1cbc0088f9125623d9484784110456065c264811f006a01bc27593130cde33043ec917f0e32135c6a182291bcd01be037818b0202048c31b871522de032403b8d8308c64ce47af40c99ab208a471c403589923e4411592b10012047c84784110192040401a8e291e7a36f40c484e70452128a01ac411006a08746d58f80823f08c408f8def077a30ac75542319bf20ef46158ebe823f3d9408f8ddb077a30ac722411f9982138c6fb83bd18563af2004c197046237d49588d55045638d47c88de518c61c5c379908f082208b41e9800902fe047c0a98ce3004a3872004c231032e132471b8df5256235541158e351f22379463187150f6e1c5c37984e3211e10440048237093e12b42ec8e110c3e0a5c70e42378452128c08f80ff02a6095c7088e1d1eaa21d2004ce371bea355471a8de518c61c543db822909c61044712866f03161764251861b0c3e002470e802501ae003415c81bf1f9d08c67c892b11eca08ac0cb83bd046e30ac73e8189211e10449588f91032e13246158dcf1d7639f477e823109ce0374005c4a30016029a11bcc2b1eb908c610e822904623b0472386631d463e047f482b7069e3a62115c22b1fe1065e2208427032d08b63fd8292845713cc2858f8f0482003c22891868287050c565421f84b633ba108c4ef047500ee13f8331007507e611181ef89ce34820e6c1c30f0d06d60e68ddf03de38f40e68ddf1c9a07e473287890e1e1b2c97a8011077a06d473041f9839a377c2d781f925ea00441de8e610aba31ec99383cd0a1a02320fcc1cd03de377a0dac1b51ac230ac63d90f31cbd07be1df8e5c839b33fc72e81b51ac239341dc8e610922195c72f838b04b212c20dbc6770b1d06d69588e5d036e03cc0da41b7a562397407e807d01d206d61df8dde822316bc08882cd047615cc1668111001a16bc07481b502da0c742fd8051221e15420dac1b500022d620dac2cd0b5e0444006804282230b342d781110d8215b42b9886d0e9200040b68585063a178c4e18b591efa3dd40e882a103d24cac0c88493059d044616687e1036a0a2c821831d0e6a15cc10885b1022204c478c845d16e21fb42304111863a410c0b682cd243615445e7811123a106d616687e10416083418e81b5049236ec1fc8734836b162c13681c923e61cd20cac2d905b626aa0c8d2a11a3905e63bb88a882d704ec0ed806702f1053e3b8853282931fac42b8928828b006c83e410d882a4382083c27f1b390396294891e81bf15841d686c30525036e2498ac6816f1924345860d1b4902a62c786610c3902867668460806b00d442a87170de61c3c3c6917f07ea107204cc913092a127c4bc409584fa44ca043c0bb01c9000e0018530810b000c8814083800606d2038c0030da5015e001870480ab000c3444039807230747464039807200d4728404990d20b2a021c11d047500ee7c9816a805310a40384001805213d483680290c7e00ec2d78029001a0964172827f0ae2096c41e80010be60cb400a8fa71f260cc430c4001805200ec2b6804302b6000427a874904b220f412d87350ae216ac36080ad016a270c2f982ab0aaa259c086931f08b1010e2198f19020d00ee2d78029001a18fc0744029801a15cc2b686c10b5e009443640038092000c014808300aa00ec8b68d028077000c02a8083008600ec1538c5a8077000c02a8c8d1a5200ec210875a8087000c02a8ce91a5200ec1c78c8d0086316c21084fc8087000c02a808300ae10a401491db010a0ee468f80910085015e00180551a5200ec64680951a45015602a80a100ae07cc02a803b243e021c04ac4130eb5021e1dc8d3080af07cc02a803b0052020c25584a70952327c64c838f010e104c623804108662d745b48b6b06f60f2c6c44055812a01540f98d0e80ab025468a803b190e08a4273805519ca015c041809518aa10cc68a803b190e318c387878d047e087a02bc1530202105c8c540558076020c02a863f012a345464382a718aa0264687805725f61e5202ac055014300a41dc84911a69015604182a70c7e00ec04c80a1010e104c02a40a180760e3c6328c990842207c6664099810610a4220845c8077026401d800317ea00a41dc849117f502660018029010602648c286d71a050266014808322da2fba043c41b1fda0d02042c10b00822f8c0c8819501521b540a481d080ab020c1a087590f1a08fc14d8c4c809b01343838054809b31440264055857e19cc2d3404d8e0e13c497381ef09bd010e0858655213d000e02480030076010c1c4838b1809010e04a80a0807709440144003812a000c01480431a1e00ec6988259009232cc69d80870ef207e201dc0290086000c64c80951a1e3334276814f180203cc67b803b06ca020c25484f50aba195c12c8145200a036a021c095008601345f780df0ece1dec04a80830b8200a412c8ca9010e34247ed855d261e119c042880a809b))))) (q (q (q (ReplayFast.packedGroup 6 0x57e0339181035e11ba091c12302be14a456891570f5e1d5412681db01ae25ec0a89081059a05b43f088e926b9048e0af852915a2455c3d787550f521b9c3d386f9049a076c03380d70a5625ec84081230ac6061c0d78596849b269c4d485291335090e4d3892b00ce2a7a120c5e30be21b2208fc2b5007a4a12075d25901d602ec08f911484730c742fd416f82de0a1c3f7405b8bde15dc0f2853f00b508c618f9277244618543d2422d8e963f8c96f42219c1a0ef41df8eff264e3bc2109ca6505b6263a02dc31f177d00f611c8011802213bc01e805b047e4b0c2868241041b13bc92985bd0a65016e0088041802e13bc2ba84b2802f16bc52a401180220104022803d0026005c01e8603001e00446dd8a7704762a5c24d89fc802f3b4477c40138472003c0088dbb14ee00f40208013001a072c692829d002e087462082212656153200bc1cb063e3494006801700b63e9c010405b8476143410d932b25cd005e0e5831f08ee239c00ac1550475004e11c800f002236ec53b803d0082084c009805b002a005c7b5813f1eaa07fc0a5837923e62e842bb9141188200841168740802b010401e800f002229dc11c8213002636ec0228015053a0aa418f820d03fe495c0be823104e209f424e8a188463127456f420d9f7a01ec1069141043108b624e8a0904fa241210cc45908ba04ce361889e802b016c28181ff041a4504099882904f60052099d2770f49016e188934b271e01ec80e823b097a016a00bc013047201040088503053a3ef409f4013842608e400780111b7600f40098219045a090c1188133027e1fa422981ed07ca034c1bc8f810476150c00b81d108f214ca099c041008a00f411c800f04260864116934b048604cc78a8221002236ec53b824d083e38842f782a90c7a29f411d86a0849b1b641df88ac8267003c01e8239042608641168231044201049a58243002236ec53b804504b209a4099831f18e63ae2099c1330f46093412b8f1284d308e400780111b76011402085ef05521e8c4984259827e114c12c85ef0c7a08ec79f425984961104234802111b208ec2a1828e8463003c01e8239042644641164221843a08c2099cf251d4e36cc796813304420e82126c41f121e127c4b74243801e00f411c8213043200446dd8a77048609dc13e8a83119608ec29f8543048209341688a25093a2d0a126c98f093a27d2121c5050486007c478823b0a7e150c120849d1205090e16882d7123a242411d853f0a86090424e894c84830c7c2f78bbe8433084c11c803d008a0864062823a84333e042a688290fc20502109c03d047208fc022800f002229dc2b982130432411c62082410116410c79581408483083439a920d23e508662d782390ada15cc10988c7007a011445289d3041a145c154808b02820cac00a42138aea00f411c823f008a003c0088dbb14ee08c497882191f02084c28a824113a60aa415082fd0d42005417542418fc2050449f423f8b5e08ea11cc0410546072c012423789de411a118d2f1188108b603d823b0a1a086a054c3cd015108ae021827e84531e4c6f8802f1c8107de15281ca8373003446681ca836f1a1c2ce41ab889e2b120cec90300d62582086c32f0475041630f8332818719cc0db404d809a45ac2f084d8817f1084508409183720cbc0488fa30392030c08280bf0b5e0cbc7d1809103390416162832f01223e8c15840bf820a0cbc04880591f4607240dc81c105620ad416285cf10b20c74188831f217a46542e5845308e602fa082c32f012201647d1850d020a332c10c4105865e02447d181c9037216bc082810d03fe0ac42e7819c821b0cbc0864105865e02447d1850d020a0cbc04880591f4607fc42d82b0820b06e40e08104821b02447d181b903821434082cccb0b8902462d78017005714348a0401784723e8c7c6802b1aea36a400b83bf1a9500ae0dc81c91f46016408282390456087428682ed205a3e34118802b1d3a0434020802301220ee4750410d9d3a35a46f680dd083e10b2015c1b903923e8c02c8105047208ac52d821d0a1a0bb48168f8d046200ac0868b41009608a478e410d805608ac7d18059020a16bc11c850d05da40b47c68017115a04344d681ab029a0b140ff83c9063e0c740be849d074506ae22983e6821b08e47d1850d205a3e3400b88ad045608740dc81c900b204142d782ed046213ac0fb87150f6e046409b810d11f625ac0d5896924ae07fc0a6894708a643344b6410d89d63e3421583bf1e421da40864017820a016402080232692104400b402b837207247d18059020a087411c822b0a1a0bb48168f8d0462037401588ad0082008c048822d082211a42ef84450e5108b608280590082008c9a48017820a01640208023037207247d1821d0b5e08e4115850d05da40b47c6823108561da400b402b81ba00ac1148e17008208b40118411085602b40488f211b121a8c8bf42319d4e36cc79291231e5a04cc63083a108223884116c5df015a36ea00bc10509d607dc38a87b70bb645ec2d985b51e0e0b1414e8016845708e410e8fa30a1a3a24176902d1f1a3b9476e8b3d0453107c630419da2d642f20cbc2db13bd048e35c8cc2823f1bac2b141018c8218c405440db8d661ab45e5408f811e1c1c2d780db05f64ad206dc08f0a1a1e92047c4f306b616bc26a916b0c0e) (ReplayFast.packedGroup 6 0x2e64d280e50d5a02e2072c13b08a22afa05cca9d134a019c82e40ab8be61b0416681910b5e227a04fc01f010e124c1cd80870926007c54e806d00de0464494809f017629d40d780b9153a033c4d2806707da320c6ff409f8d5a24a411c809f015626940a48067193a37fc95f40e1959e24a409880e1019e17cc072827d03c227ac9478dff059a0abc0c840e5959e15fc53a80e5193a37fa072cacf0d0e24a407080cf0be6269413e86ad0e4a1d3c3cc8451157e04ec07290e7151903964948acf04fa1ab4392874b0e7e04c411c9357013e0a0484e81ad22b5038613e89a503022a7200fc087090e046403680e102f6115406786a903d204c4884801f01ca2a3c22783091582090c65d40e588aa033c354817b026207a4884801f024a249c227892501ca043a092c455019e1aa40bd813103d2442400f8455019e0a6409b401f91e6268c00f8df31332269c0f081fd067a194c04f874b251e049484e873f0af643044ca417b88aa04c406782db02f503860368087090e046409b811101c105ee2b389a2826f04b454d40e187ae113c22a80cf0d5203844798921124a077489c83670f3a0e1c3aa866f06710386036848701c2268c096c1310acd03861eb844f08aa033c35481db00ce03845538cbb0cde3412070c067089e115406786a903d202f48e58abd02e206041388a73182a2a2c184905d257e04dc04f81cd03a1021e08c892f010e11544d580cf032a038456b844f07ae2a8c56291cb155d038622a80cf13560a645514087823201b4569808715ae08e449781e30d7212dc3d486e71356027c55186b903c6019c07081af022242fa043c9cd15a61ae44979037194e147418282cf026217cc2fd82b3013e0a240439023041629ea08cc1c500d9043e2ff81dd05b61c7c67a808982320c14990406d80062394087806d001a0224243849f140a0934504898113fa11540ee81bf019e071c2ff82db17f233d464e86a08113000c472810f00da00345068ad713561adc0e981ab08aa033c2ff819506de33d40c5808880db043c001812d141a121c0368a04825b043c001849f091201b4566410f8006083a036c00311ca01b44c08455049a241406782db13fa2fc413a406d8006127c472892f035601b44d5892f08aa033c65d8067154501b60ea83050d42060c60793150fae29ec1408a87059e1c02001c1df04f6126c0368cdf156a1974087892903b226940968305195a060c0d28c0f262a033c53a8281050e02ec0018a80825b269408789290aea2b3c13e90850ea61ba41d88f58821f26940e9865d021e0c7c0d2410f8036003456786b7134a033c1cd810f02f632b419c874f0ea21f7c3e18a9d0a52451a087c07f202a043c6569226821f0fa41fd9153157d01b613d8489093601b413f800d021e2b2455b826b043d043e1ec800d025a1154229803f152e0084552899f15620304087412d8aee006c13f83d9001a033c134802104d6113c0968529043e268c5548abd05b64a4210fcc8b20ea10a410f8348825b2a6c045812d0aad09a61348cb9069a2a52134c0cf0a5216843e78755019e0ebc0e38f6904d22662036c27b09361224145865d0aea0a344918a97156e029403680cf0532267a036cab7152e267c0338321009e204418f806d11d50a3613d849b09120a2c2fc828c85172acc54d8927051615d4564428b93460a6422a80ce84f7077c503827b14021204502828b0bde0a32145c9fd05162602146c31f06910a2e146890505160a64067428d819e0034504852b038e19ec5fc427b83be281c4c0827b019e27f4146800d089e0b6c504852b07b2280c3578c1713fd09d60ed80cf04ea45e450483d713fd0a3606789fd120a260416d8261051715d450441cf85b6073a13dc1df08aa281a13ac6af0b32076c03381bf1f5d077e24a8d671a1615d44c081df0cba282413a89fd21ee1ebc3aa827b0d7617b40d2830502aa0a2c32482cd24690a2e0ef8a0921ee09ec34d8609033509ee50480cf037e0b6c4284275896a0f9a126c44f140508a614f89e0841b19ac2c7419383263dda019c0330451036e35b80da803300fc00c412584e604920cdc5770c55061e2eb856a82df027c34041598b5e0832091c5b1101503562ea930e819f033c56a80d504e629e44bd819b0cf625da06ac12301aa0562091c18715a2056402e8a0b0d7e048c1838a910cbe19f42fc8bba82b32a840678ad5030e2b4456c8977135205641264123860a048c06ac0cf15aa061c568805d141642143a986e9135203544968bcd1eb103560678ad5030e2b4402e8a0b07b203545564123860a2a840678ad50d6e061c56889771352077419d87510f864a6c2d0857d02462ab41ec892c819f061c56880cf14f2003449689a907ae2f3455685830c99033e0c38ad102de282c02e8ad91352003449681e1019e044413f8ffb0e9e1be45508bcd04122b0c2278ab9211e0d4c18e8db482df15d40b74269859a08c43f04187830e1254505424d8fea24b20cdcad512f609cc53c827f278d033e182935d05fa320c14680cf2046066a0c3c16d09262b620b7c49f15b1048e2948123049a01741b7815980ba1adc06b897b00ce4b84542815f059a061c18e815902de29e412cc57f0c9905660ed8a9106961d3c3a986f90dd205640718119013e2d620c3c1db035e04ec2b18ac30dce46d43a8935d2101)) (q (ReplayFast.packedGroup 6 0xb402d83e70fda3b3c08e887900ff28fc13e890c805b16bc2cc8395079600b4017c3bf1bda380470c84ff1c3d00b608e81b5072a157467b83b504fe08741eb85b10b5e16641e583cd1c2e3c7476e8f23005e06242808e9d266607e430d80a10e6a048c2338f21005a477a02dc057079e0f341f384b919ee15741da827f1c2e3b7408e81b503fa062404a826d0406095c06a82b480af33dc63d4027872a385c6d4802700fe015c2d58edd243e03740a0805b25e6022a03fce171b52009c1ca855d01ae4d3c391805b9b523c8c1e183cb1e3a0504334822f1db9015e6d48f2307c6015c3b6871918c63a7202bc3c30796316478e405580b64ac467f8005011e423c97a842700ae01540518dd51afe089c6d7405b811e00141fe805a80db001411d405ba562015e002801f011e08ea02ac06d1dbd00d68ed840b055900b605f81b4804b05f424f809480430014158400f801e007c02b805b13bd003e0108117059a0094527805712d6277c46581490c1a015425e9259001e2d3c29f830702ca02b45d885ef01d500860108baf05c200845d7802d0d760c7c2f7809b0cf900b601289df006a2e8c527805712d62ec4857874f0df208245b7402193be00945278057005a1d3c3a9873900fe00840a38bb0806b0094527849f006a2ebc016874f0e721d4c4ef8bb1004201fe02b896b004a293c0ea808505ba01fa010c9df00ae25ac0128a4f03aa021418f802100ff2ccc09c815d010500d6305803517621aec1708263063e17bc43f40358cda01fc2298baa805b1acc02b896b004a293c0ea8329215e0ce492b80e3176100964ef816d17621ab402b896b16de019c02d801f004a2eac7e382650f4e006437c855903fe2cca012c05700b6007c5b7896b00ce05b45d886ad005a05845d1813b018200d45a78309004a4172060c13b16de015c4b5806702da2ec435681e11666232c7e492e120ba0d9c92b830901822e420b0c453005b015c02d801f02da2ec45b7896b175e060492b831d03fe2ccc1c8802d06120a0417e8b4e82bf1be43cc87df0013043c846804b001103068808b4e80af015c5d881c51d6101fe2498bb080af05b45278057092a2eaa02bcb6f02da293c4ef81dd007e0f645c880c100fe2e8c09d90ab23d21e2c599815f00ad01fe01f80c10b061afc0d389df03ba12245d3865d0b1e110c30b807f19162ccc0b187be81c70c645e0405b80b6293c0b08bab0926038a0b0c16100b6293c4b5806505ae09dc0f0805d21fe2ec20b0c05b149e25ac03282d704ee06bc19f8bab00ba46045d8405b92d6029402d40e382da2ec202dc2d712d609dc0f0805b0dce1d4463c833506520cf45d88305060e2ebc3538b4f0bde197c33e405b92d6019413b80e28043016c00f89df05ae008202dc9df00b62ebc16d8021804208c45a7402182da293c010816d0f363b6a010c02105ba05fc80e811e82bf058c0b29175169d05760d481ad12d602ec00c80bd172244045a79005047a0574527859504060adc18388cb057a3fec89e8bb103362eba0aec02502da2ec43568309057a0ce20a3c74f0e721d4c186896b03c202140a38b330292020c09d8ba303fe46d430b9257015a2d3a0a4c0bb03fe00620a3c74f0e7244fa042c16502ce2d3c5d383110fae4c542878b32801f021492b896b03c204dc5d886ad067a1d3c37c89df16de08240078453174502164b580190176495c0f082cd004a045c527813717620c3463c88cb0e96183425e8b4f0ca605940424137863e079208bc197175d02b60f08653069602143a54025919600944ef805585ae07fc00f4025838a05b45d8831d24ae232c4ef82d705b6007c5d78025169e081418480ad211e3b9c1df8e02804b0b3446589df08f60b6c5d7400f82a22eaa004c6ad23e245940fa85ff09c6066428085d30f721b34365870b031e1eec2c08054800b0f1408b8161022e00140ae82b8800b00940068295000a18d43228775192206e2002c00d000a423c00782e308be00246af400f84fe00344668477000a0a54847872f06be003c26484551d862eb410b412984fe3be204dc65b0cb21ecc34540938126026c1ea412589262a7208cc991130102b605a80ad104d043e0ee845b17cd03ae35d831f1fad025604a891481cb3dbc576827112a1038622a86c30c661922069cbad043503268c2810c81733bbc1418ed6815709fc67f8477001a07ac00d825d19de2eb4057409f86fe1a4c2e3867318a1021e00682e880df4ac4206406d9b4e089c1128d56806b0c4c1439203040e3dc4333824480472e7c0098252803f01b40b6806d0232007c01a81e900de05c40118499125e26ac043874104fe04447048aa306a6019c6d4831d05863c649904087935624bc0b881e91c122a8c03e8353010d008e037806d003e00d408c899f1246008c067809f03022a5a04fc01f00da00d408c806f0046161c491899f157600841ed827f182a0f5c847858b15122a5c552806718ae4bcc0b7402395761ab4491899f08a62ac454b813b00ce008c010812902222a2482e402383d22a5c2298ab10d861ab4491899f02e205ac9708aa514fe0f5c55b815f01d60b342ca80d3030e074440e8f7f028e0eac01180b50191021e0338d9480df007c0378abb09022b32037c499090e2aca00fc08709260464036801f00de24a4070809f015602e418280010bf5) (q (ReplayFast.packedGroup 6 0x540058a550055002e0e2800b002a0164016839b00d609e45038977215e1d3c3a887df0f862a7402781b70c4d01ae016839b16ae0034035929d009e2e02035c02d16ae0e6c80d86850af615fc0358b1b213241f45aa823d21d22982035c02d073614d45958a9c80b300b41cd8ad314c62f2413c8535075d008628689ac8017071402d802d001600345e38a5f13da0c3402c806b047601bc16d81b3178a1834102854302864dbc39382890d0633bc010824f01be01d2037c00b005a00340e28a5f061a01ac11d90af0e9e1d2c39c873f012201cc5e2806f167645545db849d08a2003a037c4bd00de4dba039c00d215e1d2c39f830d13da186c23e845f236a01ca035c00d13da0b8416e847d1789016601681c516ae00340e2802d14be2f1c4f6801f05ae42bc3a5873f0e9e1be42438bbd16fe016403581f1176e156459d87d705be01ce7de806f9c622d4a02cc02d001a27b400f8b7f00d60b5c0058bc50a9a14bc0028db08057002c96e802b24220514821402b801600ac02d80731df200b40058e7116ae0034002806f0476314410b821500b2136c0908c03078e200203ac845013900864138021008d01ce0058005047601bc738802d001a0bfa037c005018e051429c85930c7500ae015804d800a04da015c02b0c8e17bc0d385330136007a015c005043a069c2f7800d00561aec0a280b6807f0b44572402d82aa002c0368155015600b4037803f001600340268549009e09ac173404f8a5214b4067404d805a01bc002804d07b2002c006845308aa01d4027860d043201cc81c80c2809f1154006804f026e115422984d901c218cc34a8407025501d61ec80050d86114c006809e805b001401f80ab005901be026808b00b601ba039ca5501c101be01f800b01f1016e2648054809b00fc0f5800b254d00fe0028015006202cc00a800d046e0134058825b08aa4a12018c2e5003d0056002800b002900be23f878303a1008601e8868803713bc11b80010965002e077801b005e03f4005827f05c214e4136868b00e601d407b81c5026e289c361800d18a21364149821b103a209c01081f324aa4ed417980310c5100863d583ab112d002e00580f3063e072a005c02f004203f413f80f300de271c0068c5100e6087406b805b010e3124040803f137e321461a8189001500fe076802f0042021c1ec80fd04fe0874079801b00de016c0068c5100e603dc0778075007e07fc0474081810e0f6407e827f043a008401780f3003601bc076805b001a31440398c4901ee03bc03a803f03fe0adc0e580d70b46021414e8553010210ac046808f94ae14dc097802d077a21cc30f833716cd02364df8c85014e12241df80b8810f09fc00d80f701de03cc03a8073005e008407e806f001a314401f845f029610fc0e281750f55016e017827f00ea03bc07b8411010d00fe10d825f200a0a4c02d803f010f4abc042c1c50c85016e0438184804300bc13f807301e603f400681c503962eb418f800500de016c010808d03fe0214016408d811a00345e5849f14c902361398b23093e286a042c31f0436055c34c849f1f85016e01780fd04fe03cc0378005011607fc261802c804303f413f80f3000a072c18f802f00de071401080f30a5200b416d805a804309fc07981cb063e003400d84d9005e03f40378311038a01d407780f7010a07fc802864f0526008432182e7010f113c17a408581fa09fc079802f00de0b9c13f8073001a03cc0e58bad01fa001410d82b7005e01bc0e28075043a03bc07b83eb0042190c016842b010a38b47a88eb51e1e29b47a6408586aa0efc71c886b1c264cec71a405b801a263c24f89f480630ac416290bc805f00bc07981f6805f407400d84f5005e09fc03980f3001a072c01880870bd2155c0694031805e0034174827f01e600bc0e5820703fe006c18281c500ea01cc2f4930f1b0e10fc0ba80fd04fe01d497a80f3030a00b4173808b0062016c0428caf162e121c5914085801a2f0c2438bca80b7003416d852913d2121c4fa4031801a084c2948273143500be2f780e6804f0e542ae801d005a00bc01385af0fb60c941f383e30d7e0f341e5808d115a14242db83bf0c2219746d488b3031a2c9c1d18ed4804f00bc00e8027077e228a017c02f005a00741ca855d1daa084401883e707c615e41e683cf0d7e022c136820301aa03ea018c01d047e00be016801d072a3b5401880271052166490f802e806316bc414402d9daa0e542ae934f0036003400e872320060f341e5808b028213bc3ed850d0a0d00761ca855d005a003400d80f701de03f413f807300ea2e6c02d83cd07b20f2c8028ed50116023c70b801d0af2079c30881ca803b087426584cf09ea3c9445e889304360fac018801d07560adc7de8f05081e30440818f2080b700b41ca855d04fe01cc07e8075173610fc07b921f010a385c07e8f231dba0a4c6178c7b0aba09fc0398075173610fc10e80ef01ee003402d80a101461974233923d18a23c847928e9d006207ec1a383eb0e1e0adc782872d08ad028e25c844b0b1e0b2445c40a1801a1a5c06c920f10be11541c9405b80b630ba042cc2f1d9e023c045805b828a07fc34b82f5088a217a016c39500ae0e541e5802d01fa016c042808f877e0da2042c02d072a016c1e783cd010a3b3c9ca808a810b0e542ae8cf7076a) (ReplayFast.packedGroup 6 0x1e600180788147000c31740a1800605f204fc003120101ee001807a813b000c92b409b800625ca04cc0031371025e0018b1e8123000c67b408f8006443a046c00303d9022e00189328113000c49d40878006241a042c0031285020e001893c8103000c481407f8006258203ec003126901de001896e80eb000c49c407180062502037c00312fd01ae001897c80c3000c1f14059800218ca02bc0030455014e0018bd8805312e402780030c5e13d402980290886192c3ba80c30a221342029c0010972000c029931107c648f43398c8b10160f3406a4053800646ac08e8001230a013c67b933900a64074174405380020f8c227813f172e17948188471004a0612027c6c3065e18fc316800109ea1dd41ce400980020022022c1e902e200de18e81a1033e4ddc32a400d85ae417a004c037009e0034004805d0bde0c7c1a48284801b2e143598053147e0014004800f00222754006811b19b210040da8b7902722cb48da8fbd169643c414e82a1060e0114789841f1e35014e0b68037970e002424c800e80130024019c00307cd0026001895d08aa2e140088009147e00dc00683290e9e1f7c3cc86f90e9627540eb803316fa059c9258411089e2de409d81f5021e42341f791f100e2018405e813c806f002451f803309162df2004c03708aa2e144ea8011001a01745c388af116200242278b78801307745f3874f0fbe1e6437c8755211a01940044033809e11540278033170e197400681b1000a096c02d80268067013c2278b79006e00cc22a89d5170a1aa409d801105b6014c044840080a72e1435489d503b622bc4588011001a1c9465d874f0eaa01940af404f8a4e00de001895c8067127c51f402b997204cc810401d82320b5c224400da4da00062ba801d0b1200dc02783d503920f5c2d885af000a15cc2b681e7000200f43e6810b073e319c219886c800300742c485b107ae15b42b981e70b1e00040028037009e0f540668f95026a00742c48037009e0f54068800d1f2a16c40e4802b043613541eb856d0ae6079c2c780330da20c445fe4033803a016c0008033001a16bc01b804f1f2a16241ea81c901a216c4015821b09f608742cc861b00a5003600e85890002016c0028037009e0f540dd80cd03863e5413f80af046a011c2aa4001803a16c40028589006e013c1ea80d103920f5c2d7800d0002252422f85eb012e110c869858f17fa08ec8da823480a7285c0f782e6809f013c002823f003a014c1eb811113b600142d785b1003a0f5c02d800d023a15740278cf7076a16242b981e70b1e015c0548203040e014c088805f001a02642f9839704ca05e202bd3630635014e02d804f0b5e003400280e9004d013e13f85af00930014016403b8312108c1918854803b007400285af047e00b6301801e803b4ac40068005003a00b402b91ab030900768d5801c805b16ac2d792b1001a1664002803b009204740198057142e0b9c0fc84fb0059012600691aa807709fc01d80490c36001402885ab001a443c016820704e205e2024c00500a216ac006804e8077186c00280510b56003488788f7040e00b201bcf6b006e162428b800d00a6443c002802c806f00dc2d7806c806f1624002813f06f23e042d8857308d9006e07f8ff5098200da00ac94d05a2240a008c003000a0054008857500d50046008803b002a016400d8049065e118403a8277092e01bc4fe40758cda01dc037c13117b90126336801500b2004403e86031e8100ee00a80590092256a00dc011002a016403e801b0aea01ac30181248037022c00a80110b1601640a7806b00360444037803b009101be48f82d711f1012613b8a9c8077005402c82771b15006e00a808b0b1614cc2a0853b0cc2004402c801b08a22e5c149401ba11e006c0134011802a0164045858b0d8a01bc22984550076423c018853b0a820cbc29986310cc2189423481112042082c2e18011173e0122037c01500b208dc018406b802a0164551827712c10056045882900ea078413e806f00d6021403f8b87002a1cfc3a580871ff50056045882900ea09f4043807500de01ac13e807f170e194c042808b01020bc411e900516ca02f4045882900ea01bc035827d010a01fc5c3808103c21ab419c875301060052040c08107cd020e041813903fe2cb2040c07504fa01fc5c3806f00d605940b48a3f16fa0c740409320810f07fc844407f80ea05b403f827d010e12245be408780ea09f40b6807f063e12545bf865d0362126c36c408586120c1c5c3816d147d01d6414808b00ea258418f8005203a0ab415a92370212004c37f407580ea127c03f40759052022c0428075129d02169a580b500e501d6002816d12c201d4040c13109321b6203ac16d12c20c24329801500ea20a40458bdd0ba233c416881ff128901d60ee801480e7091c18881730402032a037c08b22020f8a035c27d1695016600285af0116162c11d8051009f443c101802d8b621cd40ad8114805700142b68573052100564ea827d11f1002e21281048007001401581c500160054006854d05ca000a005c00b002a007a005c02d001619fc149400b809e0b5c0e2912f0015013e0e2804f043a002c00681510a9e125c5fc404f809e00ae0aa802a809f003410e800b038a013c02c849714ca2fe4423405997962c841378846809f003493d400b801a)))) (q (q (ReplayFast.packedGroup 6 0x120c044402f800601c4017808700ea16e403e402f825a121c044400d96460a6457f4007806a001c041829915f1001e0078b1a8007003c019800308aa0062001c49901aa00d4006808501422c7400381e121021d4c4de86e900ce3d640018a1c801b0c140268b1d060a013400389bd00060c140268007010a019c01a800d003e28740528307064200bc25e803e806b00dc0728001006900de24f80eb006a00dc096848701c100de01a849f01d60064241804501c100d600780ec805f00bc57789af01de022c14c8ae6805f00bc06a8af0805f00bc2498aea805f0004578845509320062006c21d0019008e01582b4801b008c006402d937a127c4c1400d805a007c03d827f000a00344d8402d80fa008e03d805b0066000400b90430251004e0098b9f0046202422e402b8056001402b802b000a00b2015c0330002009e277815901f500760208453027e401410185951f2a024c96e85430201005600080b1013a025404c80970142113c21b830b01360fa490387428013078419e874f0fbe1e6437c813b211a47c40fa80d322a60e9402580630a360dcc3778fb68003000418f8041003a1e941bc804d00110006013831f002a0014026800100562dc422e402b8cbe19cc18f800518e5009e00e87a50d7e202a00ec31f0ade1afc26a84d11fad005618f901d0691002622e80018bf215bc002805d0002014c06e80c50475000602e86bf00b6002406a8005004e005413f80010056027c453801c802b001418f867d0cbe3f5c1038c728013113c09f400793b2001c00a817704663d2425e8aa2800f00540048011169a001c52182331e923da4551874b1fc600ba003c00f000e2e0a00ac01500fe002400886b7006900560088009002a15fc03f84850e963f8c80b401580121adc57f8015001e2e0c0088043171200dc200845516e6046c0038a428087002403f84850e9e1ce457f801503fe44fc5984037827207fc598402f80fe002400881ff25be2bfa007c4b50065001e0b68043000e003c017806f01c62e2435b8067006a038c0378b8900ce0b5c16880cf168a07fc12c8b22805f010c0b6800f05b6001c06d81dd067a00bc0e385350a3203e402180a900b6001476a403583ba0cf43a786f901e100be0b68043001e01ac0c08008801f010c0b680e913b2020400389f7001e065416989c903fe26f405d8522801f05b407489d90102001c13089f6800f1b0c22a804303d205b402c800316e6001c02d8073001e029c15380d7016e3d22007c3df0069001e02f816d00b20014068823b065e2f7478c80cd0f8d000e22a816d001e000c4f1806700ed000e0b6800f0086115402c806903d21b0c02f80d1006e000c03380e90d6e001411d908f065e02d40038453255e26f40938201029a00ba01bc327006d01a6002805f00d2019c03581dd211e4a5c7cb406981d20204242874f017e1ce44de81ff08a627248aa89e6801f01640218069001e02bc06b80d908a6016c6ca80a70842104c24640d98d8611540f4816d05a22cdc05bc32701a200de40181c1006d02be1708058814f367c20f8d94801f0164170800e80e7013c957400f88aa010c0b692b1009e00d400780770d6e4b8459b80fd026501a602c8455008605b44f18069009e0b8402a8035809e114c22a92af016e00d41be406982da11544f1804300b60d4c6ca40598d86010c0b6827f00d201cc00f805901ae0b3c30680a701d2020435b852d09ba07840228835020e26f44ee80f301ea40142ca82470419029e0b6827f00e601a400f805905ae035a039c069008609fc06f8453027e016c77c406984fe010c0b68aa300fe2764002800c80b301a4057404382da029c0508043089e0c7409893210e060102021c16d0142029c06c804300b207fc03982d1000609f4073405985c20c742298059007a049c3a280350dfe09046ad835f08d101ce074827d0101010e0b680a1014e0164021800500e60c740ff87f3099e03dc02b80fe80870a9c197804281b30364007405982da001402c8bdc8003000429040b1800202c2012c0010049003e000800e81ff000421c40db8002036a07dc001258503e6000836e812b000404a40a78002029a07bc00122d5028600080a081eb00042e440f38002133204ec0010139026e000809a8133000404c40978002025a035c00100d503be0008aec81db000458c40eb80022862074c00113e9039e0008b4281cb000459040e380022f2a070c0011629037618f80dc81bf000468040dd80020134002857704fe4b0c01640d984fa01da062c0010fb6035406240bd817a03f406b40bd81b23b747918e9d044602f400f40d9a562035e06b805b1b51035e06b83b91b5a0d7401640d786a2009c000802d018a096c026402d847600b206ac31f009b0134323816d0bde00cc22a811e8153001405440b5816a0b02069c2db021d03460028210819b00048b340cb80022d22063c00118a1030e00091928183000411040bf84e608b2039c03d00e502f602d80050152009a05cc2c70c1d02de0c9808e8167000400284b30c0500ce000803280f7000403d4075889e01d2030c005006101060008060806301040184065880606d200ac9d91546019403f400380060052058c00301c900960018024815f000c0ce40438006010a056c00301e902ae00181a28153000c074409580060252053c0030e81) (ReplayFast.packedGroup 5 0x1840158003002200bc003805b006e186c3188641065e009c2e685b30eea1eca003c00705c2032402a40078056000c0088037009600bc10e861b000e008c8c487bd0ebe0edc019804f004d001e09f84530065000e1708003003e001a001c0070012004c00e800280270c7404680fd00260134149401380920c7412a8045007e004c01e8a770c85004e021853f00b6011c02e88be8013001c02d803301fa004c986806900561154229832f0012019a009c0fd063a016c22a8453027e01a40338013065e002200ec0fd000f001c11d80a3012201441288079011e02ac2f885e30556003c01988bb05ee1b0c4054007862200cc11d8051011e028c0278006802b097c00a4003803a000a000c001137d01ae000928880d3000463f406784be02b2031cf550005017641d800280b3000450b405783fe000a029c25f012d013680280028097000474a40498402000a022c2670005010e1258002807f0924001403b80023ad201bc0011d1900d60008df6805f000471d402d80023a1a014c0011d11009e0008e96804b00046f5402380023a3a00cc0011c85005e0008e90801b3adc000c00d0066000400b8023001b00ac002800d003204341584023801a012200cc05b000a006200fc32f0045006601580250032007c15a4025801a08ec1978023003300ac00c401f801a007c30183c10a95006614f825b052e003400c821d0c0613bc059401980660004006801904ae009200cc019004e00a49578c60805300cc000838f030a0d740604027803200341df8d488033006410e8060803300cc000800d04ae0064012c041200a01ec013823a8033006476e8e511c0a3bcc0a9803a803300cc000831d04ae00346ca8041200a0092006c02b000a4ac401980010a3e007c051809104a20144016800f063a00cc00080510082003400c825720090036019851f003e03f400681ff000200940ff804100020944028802d0122028c06580290c2e061467383cd089e30c425c85fc805309440518001097212ec22e8185005210dc61483cd0562044c23380b90ac900b60de934b0033031c10d400f8a0607fc95e400d8146013c15a8311000d0026158840b0b85001e15885390d8604cc2fa4003800e000c00789b6800f000c0008007137a00244c1812d090e26d2004c003000205fc01640078032001c001849d1306011424189b4800f00044de8003806600040038035010a000c00640078006003c0038487007e00bc24f80370086113c01a829905b609f435b812d142a073c0044043806a0a6457b403f893e006401a802f090600dc14c8af7008a283a01bc0031436011458b402f805e006424e8087008a)) (q (ReplayFast.packedGroup 2 0x440018389000e019400c805300c5001e15a825700660ac4140831117ba00040018421008200540264001800a08ec014804b005e087400192b104a2028c04880370072000426182b72436003c00580270fee0a7c016802f00061174208806b0035000611d8251004a4ac401b80011ed60f2c1dd80168007) (q (ReplayFast.packedGroup 1 0x13d40618058800301540028251000200ec1df803480030ad418882b100be00040018007017a003430f805300ae46542e182290861001e15a82570002) (ReplayFast.packedGroup 0 0x5006200ac001802100da09440009185203a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32606 : (runProg 6 (evenMask 217) (s32606,get4 s32606 0) p32606).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H4_R1_H4_R1.H4 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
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
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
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
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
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
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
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
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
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
  have Z753 := (m.upC 14 1 [10, 46] (by decide))
  have Z754 := (m.upC 14 1 [6, 30] (by decide))
  have Z755 := (m.upC 14 1 [6, 46] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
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
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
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
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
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
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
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
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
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
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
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
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1875 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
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
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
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
  have Z2371 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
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
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [49, 50] (by decide))
  have Z2526 := (m.upC 48 1 [49, 52] (by decide))
  have Z2527 := (m.upC 48 1 [49, 56] (by decide))
  have Z2528 := (m.upC 48 1 [49, 32] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2532 := (m.upC 48 1 [50, 32] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [52, 32] (by decide))
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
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
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2608 := (m.upC 50 0 [48, 58, 34] (by decide))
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
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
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
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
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
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3011 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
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
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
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
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3138 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3139 := (m.upC 60 0 [62, 52, 28] (by decide))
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
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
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
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3370 := (m.bitC 4 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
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
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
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
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3922 := (m.poolC true [26] [16, 32] 0 1 (by decide))
  have Z3934 := (m.poolC true [35] [16, 32] 0 1 (by decide))
  have Z3958 := (m.poolC true [47] [16, 32] 0 1 (by decide))
  have Z3962 := (m.poolC true [55] [16, 32] 0 1 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4208 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4577 := (m.poolC true [35, 55] [16] 0 0 (by decide))
  have Z4579 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 22, 44] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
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
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [19, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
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
  have Z5433 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [22, 35, 44] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5943 := (m.poolC false [51] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5975 := (m.poolC false [3, 23] [46] 0 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5979 := (m.poolC false [3, 24] [46] 0 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5983 := (m.poolC false [3, 27] [46] 0 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6047 := (m.poolC false [5, 23] [46] 0 0 (by decide))
  have Z6048 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6055 := (m.poolC false [5, 27] [46] 0 0 (by decide))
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
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6115 := (m.poolC false [9, 23] [46] 0 0 (by decide))
  have Z6119 := (m.poolC false [9, 24] [46] 0 0 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6179 := (m.poolC false [17, 23] [46] 0 0 (by decide))
  have Z6180 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6183 := (m.poolC false [17, 24] [46] 0 0 (by decide))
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
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6295 := (m.poolC false [20, 23] [46] 0 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6327 := (m.poolC false [20, 40] [46] 0 0 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6347 := (m.poolC false [20, 57] [46] 0 0 (by decide))
  have Z6356 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6360 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [23, 34] [30] 1 0 (by decide))
  have Z6367 := (m.poolC false [23, 34] [46] 0 0 (by decide))
  have Z6368 := (m.poolC false [23, 34] [46] 0 1 (by decide))
  have Z6371 := (m.poolC false [23, 36] [46] 0 0 (by decide))
  have Z6372 := (m.poolC false [23, 36] [46] 0 1 (by decide))
  have Z6379 := (m.poolC false [23, 40] [46] 0 0 (by decide))
  have Z6380 := (m.poolC false [23, 40] [46] 0 1 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6391 := (m.poolC false [23, 51] [46] 0 0 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6418 := (m.poolC false [24, 36] [30] 1 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6459 := (m.poolC false [27, 34] [46] 0 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6498 := (m.poolC false [29, 34] [30] 1 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 23, 40] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 23, 40] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [17, 23, 40] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [23, 24, 40] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [23, 27, 40] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [23, 29, 36] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [23, 34, 40] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [23, 36, 40] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [24, 27, 40] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [27, 34, 40] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  intro h32 h38 h46 h76 h82 h83 h86 h88 h90 h100 h102 h104 h108 h118
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u83 := posOk (f:=f) (i:=83) ((cell (p:=z) (x:=18) (s:=1) (by decide) (by decide)).mpr h83)
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u19 := (R u83 Z917 83)
  have u22 := (R u86 Z1076 86)
  have u26 := (R u90 Z1288 90)
  have u96 := (R u32 Z1606 32)
  have u40 := (R u104 Z2030 104)
  have u44 := (R u108 Z2242 108)
  have u110 := (R u46 Z2348 46)
  have u49 := Z2507
  have u113 := Z2508
  have u54 := (R u118 Z2753 118)
  have u63 := Z3230
  have u127 := Z3231
  have u81 := (R u113 (R u83 (R u65 Z853 65) 83) 113)
  have u31 := (R u63 (R u32 (R u15 Z1563 15) 32) 63)
  have good : Claims4 f s32606 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z3976 u76 76),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u83 Z949 83),Z5066,(R u83 Z949 83),(R u83 Z949 83)⟩,⟨Z2115,Z6007,Z2115,Z2115⟩,⟨(R u63 Z3025 63),(R Z6947 u88 88),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨Z194,(R Z4432 u100 100),Z194,Z194⟩,⟨Z1235,Z5243,Z1235,Z1235⟩,⟨(R u46 (R u38 Z2353 38) 46),(R Z6190 u82 82),(R u46 (R u38 Z2353 38) 46),(R u46 (R u38 Z2353 38) 46)⟩,⟨(R u63 Z3234 63),Z7162,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u1 Z415 1),(R Z4749 u76 76),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1496,Z5481,Z1496,Z1496⟩,⟨(R u49 Z2597 49),Z6534,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3451,(R Z7556 u88 88),Z3451,Z3451⟩⟩,⟨⟨Z676,(R Z4904 u76 76),Z676,Z676⟩,⟨(R Z1813 u100 100),(R Z5784 u100 100),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u63 Z2820 63),(R Z6761 u82 82),(R u63 Z2820 63),(R u63 Z2820 63)⟩,Z3679⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4056 u76 76),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z982,Z5120,Z982,Z982⟩,⟨(R u46 Z2154 46),Z6055,(R u46 Z2154 46),(R u46 Z2154 46)⟩,⟨Z3093,Z6981,Z3093,Z3093⟩⟩,⟨⟨(R u38 Z251 38),Z4508,(R u38 Z251 38),(R u38 Z251 38)⟩,⟨(R u90 Z1324 90),(R Z5275 u100 100),(R u90 Z1324 90),(R u90 Z1324 90)⟩,⟨(R u46 Z2371 46),(R Z6230 u82 82),(R u46 Z2371 46),(R u46 Z2371 46)⟩,⟨(R u127 Z3260 127),(R Z7230 u82 82),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R Z483 u26 26),Z4776,(R Z483 u26 26),(R Z483 u26 26)⟩,⟨(R u90 Z1545 90),Z5507,(R u90 Z1545 90),(R u90 Z1545 90)⟩,⟨Z2656,Z6572,Z2656,Z2656⟩,⟨Z3522,Z7646,Z3522,Z3522⟩⟩,⟨⟨(R Z721 u110 110),(R Z4931 u76 76),(R Z721 u110 110),(R Z721 u110 110)⟩,⟨Z1885,Z5834,Z1885,Z1885⟩,⟨(R (R Z2882 u40 40) u54 54),Z6808,(R (R Z2882 u40 40) u54 54),(R (R Z2882 u40 40) u54 54)⟩,Z3749⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4152 u100 100),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z1045 u22 22),(R Z5155 u100 100),(R Z1045 u22 22),(R Z1045 u22 22)⟩,⟨(R u108 Z2217 108),Z6098,(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨(R u108 Z3114 108),(R Z7043 u82 82),(R u108 Z3114 108),(R u108 Z3114 108)⟩⟩,⟨⟨(R u15 Z320 15),Z4640,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R u83 Z1375 83),Z5300,(R u83 Z1375 83),(R u83 Z1375 83)⟩,⟨(R u49 Z2511 49),(R Z6364 u88 88),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u127 Z3295 127),(R Z7282 u82 82),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨(R u15 Z531 15),Z4811,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5650,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2684,Z6707,Z2684,Z2684⟩,⟨Z3591,Z7735,Z3591,Z3591⟩⟩,⟨⟨(R u79 Z747 79),(R Z4984 u76 76),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R (R (R u38 Z1947 38) u40 40) u54 54),Z5865,(R (R (R u38 Z1947 38) u40 40) u54 54),(R (R (R u38 Z1947 38) u40 40) u54 54)⟩,⟨(R u113 Z2946 113),Z6840,(R u113 Z2946 113),(R u113 Z2946 113)⟩,Z3809⟩⟩,⟨⟨⟨Z146,Z4236,Z146,Z146⟩,⟨Z1132,Z5188,Z1132,Z1132⟩,⟨(R u108 (R (R Z2294 u76 76) u100 100) 108),Z6140,(R u108 (R (R Z2294 u76 76) u100 100) 108),(R u108 (R (R Z2294 u76 76) u100 100) 108)⟩,⟨(R u127 Z3162 127),Z7110,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R Z375 u40 40),Z4704,(R Z375 u40 40),(R Z375 u40 40)⟩,⟨(R u90 Z1435 90),Z5440,(R u90 Z1435 90),(R u90 Z1435 90)⟩,⟨Z2541,Z6418,Z2541,Z2541⟩,⟨Z3375,(R Z7506 u88 88),Z3375,Z3375⟩⟩,⟨⟨(R Z591 u44 44),(R Z4867 u100 100),(R Z591 u44 44),(R Z591 u44 44)⟩,⟨(R Z1762 u100 100),(R Z5763 u100 100),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u113 Z2738 113),Z6736,(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3641,Z7841,Z3641,Z3641⟩⟩,⟨⟨(R u32 (R u15 Z766 15) 32),(R Z5040 u76 76),(R u32 (R u15 Z766 15) 32),(R u32 (R u15 Z766 15) 32)⟩,⟨(R u104 (R (R Z2078 u100 100) u102 102) 104),(R Z5975 u88 88),(R u104 (R (R Z2078 u100 100) u102 102) 104),(R u104 (R (R Z2078 u100 100) u102 102) 104)⟩,⟨Z2992,Z6890,Z2992,Z2992⟩,Z3861⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z4000,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u83 Z953 83),Z5070,(R u83 Z953 83),(R u83 Z953 83)⟩,⟨Z2131,Z6027,Z2131,Z2131⟩,⟨(R u127 Z3049 127),(R Z6951 u88 88),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨Z218,Z4452,Z218,Z218⟩,⟨(R u90 Z1264 90),Z5251,(R u90 Z1264 90),(R u90 Z1264 90)⟩,⟨(R u46 (R u38 Z2357 38) 46),(R Z6196 u82 82),(R u46 (R u38 Z2357 38) 46),(R u46 (R u38 Z2357 38) 46)⟩,⟨(R u63 (R Z3247 u31 31) 63),(R (R Z7203 u82 82) u88 88),(R u63 (R Z3247 u31 31) 63),(R u63 (R Z3247 u31 31) 63)⟩⟩,⟨⟨(R u65 Z440 65),Z4755,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u32 Z1504 32),Z5491,(R u32 Z1504 32),(R u32 Z1504 32)⟩,⟨(R u113 Z2622 113),Z6539,(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3464,Z7588,Z3464,Z3464⟩⟩,⟨⟨(R u46 Z689 46),(R (R Z4911 u76 76) u100 100),(R u46 Z689 46),(R u46 Z689 46)⟩,⟨Z1821,(R Z5788 u100 100),Z1821,Z1821⟩,⟨(R u127 Z2840 127),Z6784,(R u127 Z2840 127),(R u127 Z2840 127)⟩,Z3686⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4092 u76 76),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z986,Z5126,Z986,Z986⟩,⟨(R u108 Z2165 108),Z6064,(R u108 Z2165 108),(R u108 Z2165 108)⟩,⟨(R Z3097 u44 44),Z6991,(R Z3097 u44 44),(R Z3097 u44 44)⟩⟩,⟨⟨Z275,(R Z4568 u100 100),Z275,Z275⟩,⟨(R u90 Z1333 90),Z5287,(R u90 Z1333 90),(R u90 Z1333 90)⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6311,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u63 Z3265 63),(R Z7238 u82 82),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨Z492,Z4780,Z492,Z492⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z5610 u100 100),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨Z2664,Z6591,Z2664,Z2664⟩,⟨Z3542,Z7654,Z3542,Z3542⟩⟩,⟨⟨(R u15 Z728 15),(R Z4935 u76 76),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1911,Z5846,Z1911,Z1911⟩,⟨(R u118 Z2886 118),Z6819,(R u118 Z2886 118),(R u118 Z2886 118)⟩,Z3761⟩⟩,⟨⟨⟨Z88,Z4172,Z88,Z88⟩,⟨(R u86 Z1052 86),Z5169,(R u86 Z1052 86),(R u86 Z1052 86)⟩,⟨(R u108 Z2224 108),(R Z6114 u88 88),(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨Z3119,(R Z7052 u82 82),Z3119,Z3119⟩⟩,⟨⟨(R u79 Z335 79),Z4656,(R u79 Z335 79),(R u79 Z335 79)⟩,⟨(R u83 Z1387 83),Z5304,(R u83 Z1387 83),(R u83 Z1387 83)⟩,⟨(R u49 Z2524 49),(R Z6371 u88 88),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3317,(R Z7408 u88 88),Z3317,Z3317⟩⟩,⟨⟨(R u79 Z556 79),Z4835,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5668 u100 100),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R Z2696 u100 100),(R Z6717 u88 88),(R Z2696 u100 100),(R Z2696 u100 100)⟩,⟨Z3613,Z7745,Z3613,Z3613⟩⟩,⟨⟨(R u79 Z751 79),(R Z4990 u76 76),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R Z2002 u40 40),Z5871,(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R u113 Z2955 113),Z6848,(R u113 Z2955 113),(R u113 Z2955 113)⟩,Z3829⟩⟩,⟨⟨⟨Z160,Z4252,Z160,Z160⟩,⟨(R u83 Z1168 83),Z5192,(R u83 Z1168 83),(R u83 Z1168 83)⟩,⟨Z2339,Z6159,Z2339,Z2339⟩,⟨(R u127 Z3166 127),Z7118,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R Z379 u40 40),Z4720,(R Z379 u40 40),(R Z379 u40 40)⟩,⟨Z1453,Z5447,Z1453,Z1453⟩,⟨(R u49 Z2549 49),Z6459,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3397,(R Z7514 u88 88),Z3397,Z3397⟩⟩,⟨⟨(R u15 Z634 15),Z4885,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1773,(R Z5768 u100 100),Z1773,Z1773⟩,⟨(R u113 Z2745 113),Z6740,(R u113 Z2745 113),(R u113 Z2745 113)⟩,Z3647⟩,⟨⟨(R u79 Z788 79),(R Z5048 u76 76),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z2083,Z5983,Z2083,Z2083⟩,⟨(R u90 Z3001 90),Z6900,(R u90 Z3001 90),(R u90 Z3001 90)⟩,Z3868⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4024,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u83 Z963 83),Z5094,(R u83 Z963 83),(R u83 Z963 83)⟩,⟨Z2136,(R Z6034 u82 82),Z2136,Z2136⟩,⟨(R u127 Z3057 127),Z6965,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u65 Z227 65),Z4468,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u90 Z1271 90),Z5256,(R u90 Z1271 90),(R u90 Z1271 90)⟩,⟨(R u46 Z2361 46),(R Z6202 u82 82),(R u46 Z2361 46),(R u46 Z2361 46)⟩,⟨(R u127 Z3251 127),(R (R Z7207 u82 82) u88 88),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u65 Z449 65),Z4763,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u90 (R u86 Z1531 86) 90),Z5496,(R u90 (R u86 Z1531 86) 90),(R u90 (R u86 Z1531 86) 90)⟩,⟨(R u113 (R u83 Z2633 83) 113),Z6548,(R u113 (R u83 Z2633 83) 113),(R u113 (R u83 Z2633 83) 113)⟩,⟨Z3489,Z7596,Z3489,Z3489⟩⟩,⟨⟨Z702,(R Z4919 u76 76),Z702,Z702⟩,⟨(R (R Z1839 u40 40) u44 44),Z5820,(R (R Z1839 u40 40) u44 44),(R (R Z1839 u40 40) u44 44)⟩,⟨(R u127 Z2849 127),(R Z6794 u88 88),(R u127 Z2849 127),(R u127 Z2849 127)⟩,Z3703⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4108 u76 76),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z990,Z5135,Z990,Z990⟩,⟨(R u108 Z2177 108),Z6070,(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨(R u108 Z3105 108),Z7006,(R u108 Z3105 108),(R u108 Z3105 108)⟩⟩,⟨⟨(R u86 Z285 86),(R Z4579 u100 100),(R u86 Z285 86),(R u86 Z285 86)⟩,⟨(R u90 (R Z1338 u82 82) 90),Z5292,(R u90 (R Z1338 u82 82) 90),(R u90 (R Z1338 u82 82) 90)⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6318,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u63 Z3270 63),(R Z7249 u82 82),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u90 Z504 90),Z4800,(R u90 Z504 90),(R u90 Z504 90)⟩,⟨(R u32 Z1623 32),(R Z5616 u100 100),(R u32 Z1623 32),(R u32 Z1623 32)⟩,⟨Z2669,Z6607,Z2669,Z2669⟩,⟨Z3559,Z7688,Z3559,Z3559⟩⟩,⟨⟨(R u15 Z737 15),(R (R Z4956 u76 76) u100 100),(R u15 Z737 15),(R u15 Z737 15)⟩,⟨(R Z1919 u102 102),Z5851,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u118 (R u104 Z2899 104) 118),Z6826,(R u118 (R u104 Z2899 104) 118),(R u118 (R u104 Z2899 104) 118)⟩,Z3765⟩⟩,⟨⟨⟨(R u83 (R u65 Z117 65) 83),Z4188,(R u83 (R u65 Z117 65) 83),(R u83 (R u65 Z117 65) 83)⟩,⟨Z1063,Z5176,Z1063,Z1063⟩,⟨(R u108 Z2271 108),Z6126,(R u108 Z2271 108),(R u108 Z2271 108)⟩,⟨(R u63 Z3127 63),(R Z7085 u88 88),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u79 Z344 79),Z4672,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R u32 Z1400 32),Z5308,(R u32 Z1400 32),(R u32 Z1400 32)⟩,⟨(R u113 Z2528 113),(R Z6390 u88 88),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3324,Z7450,Z3324,Z3324⟩⟩,⟨⟨Z573,Z4846,Z573,Z573⟩,⟨Z1712,Z5692,Z1712,Z1712⟩,⟨Z2700,Z6722,Z2700,Z2700⟩,⟨Z3617,Z7767,Z3617,Z3617⟩⟩,⟨⟨(R u79 Z757 79),(R (R Z5014 u76 76) u100 100),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R u104 Z2009 104),Z5955,(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨Z2965,Z6860,Z2965,Z2965⟩,Z3842⟩⟩,⟨⟨⟨Z165,Z4344,Z165,Z165⟩,⟨(R u32 Z1190 32),Z5215,(R u32 Z1190 32),(R u32 Z1190 32)⟩,⟨(R Z2343 u110 110),(R (R Z6179 u82 82) u88 88),(R Z2343 u110 110),(R Z2343 u110 110)⟩,⟨(R Z3199 u54 54),Z7128,(R Z3199 u54 54),(R Z3199 u54 54)⟩⟩,⟨⟨Z390,(R Z4733 u76 76),Z390,Z390⟩,⟨(R Z1471 u31 31),Z5453,(R Z1471 u31 31),(R Z1471 u31 31)⟩,⟨(R u113 Z2569 113),Z6482,(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3417,(R Z7528 u88 88),Z3417,Z3417⟩⟩,⟨⟨(R u79 Z648 79),Z4890,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1787,(R Z5772 u100 100),Z1787,Z1787⟩,⟨(R u118 Z2790 118),(R Z6749 u82 82),(R u118 Z2790 118),(R u118 Z2790 118)⟩,Z3654⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R Z5053 u76 76),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z2104,Z5992,Z2104,Z2104⟩,⟨(R u90 Z3006 90),(R Z6907 u82 82),(R u90 Z3006 90),(R u90 Z3006 90)⟩,Z3881⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4040,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u83 (R Z967 u81 81) 83),Z5099,(R u83 (R Z967 u81 81) 83),(R u83 (R Z967 u81 81) 83)⟩,⟨Z2144,Z6043,Z2144,Z2144⟩,⟨Z3068,Z6973,Z3068,Z3068⟩⟩,⟨⟨(R u65 Z238 65),Z4492,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R u90 Z1317 90),(R Z5271 u100 100),(R u90 Z1317 90),(R u90 Z1317 90)⟩,⟨(R u46 (R u38 Z2365 38) 46),(R Z6211 u82 82),(R u46 (R u38 Z2365 38) 46),(R u46 (R u38 Z2365 38) 46)⟩,⟨(R u127 Z3256 127),(R Z7221 u82 82),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨Z459,Z4767,Z459,Z459⟩,⟨(R u86 Z1535 86),Z5503,(R u86 Z1535 86),(R u86 Z1535 86)⟩,⟨Z2647,Z6566,Z2647,Z2647⟩,⟨Z3496,Z7640,Z3496,Z3496⟩⟩,⟨⟨Z714,(R Z4925 u76 76),Z714,Z714⟩,⟨Z1871,Z5827,Z1871,Z1871⟩,⟨Z2859,(R Z6798 u88 88),Z2859,Z2859⟩,Z3719⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4124,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u83 Z1006 83),(R Z5151 u100 100),(R u83 Z1006 83),(R u83 Z1006 83)⟩,⟨Z2189,Z6080,Z2189,Z2189⟩,⟨(R u108 Z3109 108),Z7035,(R u108 Z3109 108),(R u108 Z3109 108)⟩⟩,⟨⟨Z300,Z4624,Z300,Z300⟩,⟨(R (R Z1363 u19 19) u31 31),Z5296,(R (R Z1363 u19 19) u31 31),(R (R Z1363 u19 19) u31 31)⟩,⟨(R u108 (R u104 Z2497 104) 108),(R Z6356 u88 88),(R u108 (R u104 Z2497 104) 108),(R u108 (R u104 Z2497 104) 108)⟩,⟨(R u63 (R u32 Z3274 32) 63),(R Z7262 u82 82),(R u63 (R u32 Z3274 32) 63),(R u63 (R u32 Z3274 32) 63)⟩⟩,⟨⟨(R u15 Z518 15),Z4807,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R u32 (R Z1629 u31 31) 32),Z5640,(R u32 (R Z1629 u31 31) 32),(R u32 (R Z1629 u31 31) 32)⟩,⟨Z2673,Z6627,Z2673,Z2673⟩,⟨Z3575,Z7702,Z3575,Z3575⟩⟩,⟨⟨(R u79 Z743 79),(R Z4963 u76 76),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u46 (R u38 Z1929 38) 46),Z5860,(R u46 (R u38 Z1929 38) 46),(R u46 (R u38 Z1929 38) 46)⟩,⟨(R u49 Z2929 49),Z6833,(R u49 Z2929 49),(R u49 Z2929 49)⟩,Z3793⟩⟩,⟨⟨⟨(R u83 (R u65 Z128 65) 83),(R Z4216 u100 100),(R u83 (R u65 Z128 65) 83),(R u83 (R u65 Z128 65) 83)⟩,⟨(R u118 (R u86 Z1112 86) 118),Z5184,(R u118 (R u86 Z1112 86) 118),(R u118 (R u86 Z1112 86) 118)⟩,⟨(R u108 (R (R Z2290 u76 76) u100 100) 108),Z6134,(R u108 (R (R Z2290 u76 76) u100 100) 108),(R u108 (R (R Z2290 u76 76) u100 100) 108)⟩,⟨(R u127 Z3151 127),(R Z7094 u88 88),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨Z356,Z4688,Z356,Z356⟩,⟨(R u32 Z1412 32),Z5312,(R u32 Z1412 32),(R u32 Z1412 32)⟩,⟨(R u113 Z2534 113),Z6410,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3355,(R Z7495 u88 88),Z3355,Z3355⟩⟩,⟨⟨(R Z587 u44 44),(R Z4863 u100 100),(R Z587 u44 44),(R Z587 u44 44)⟩,⟨Z1736,Z5706,Z1736,Z1736⟩,⟨(R u118 (R u113 Z2727 113) 118),Z6730,(R u118 (R u113 Z2727 113) 118),(R u118 (R u113 Z2727 113) 118)⟩,⟨Z3632,Z7786,Z3632,Z3632⟩⟩,⟨⟨(R u15 Z762 15),(R (R Z5020 u76 76) u100 100),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R u104 Z2065 104),(R Z5962 u82 82),(R u104 Z2065 104),(R u104 Z2065 104)⟩,⟨(R Z2988 u26 26),Z6882,(R Z2988 u26 26),(R Z2988 u26 26)⟩,Z3849⟩⟩,⟨⟨⟨(R (R Z189 u76 76) u100 100),Z4360,(R (R Z189 u76 76) u100 100),(R (R Z189 u76 76) u100 100)⟩,⟨(R u32 Z1200 32),Z5220,(R u32 Z1200 32),(R u32 Z1200 32)⟩,⟨(R u46 Z2349 46),(R Z6184 u82 82),(R u46 Z2349 46),(R u46 Z2349 46)⟩,⟨(R u118 Z3218 118),Z7142,(R u118 Z3218 118),(R u118 Z3218 118)⟩⟩,⟨⟨(R Z400 u88 88),(R (R Z4741 u76 76) u100 100),(R Z400 u88 88),(R Z400 u88 88)⟩,⟨Z1492,(R Z5469 u100 100),Z1492,Z1492⟩,⟨(R u113 Z2575 113),Z6495,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3434,(R Z7536 u88 88),Z3434,Z3434⟩⟩,⟨⟨(R u79 Z659 79),Z4900,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1808,(R Z5776 u100 100),Z1808,Z1808⟩,⟨(R u118 (R Z2800 u102 102) 118),(R Z6754 u82 82),(R u118 (R Z2800 u102 102) 118),(R u118 (R Z2800 u102 102) 118)⟩,Z3663⟩,⟨⟨(R Z887 u22 22),Z5058,(R Z887 u22 22),(R Z887 u22 22)⟩,⟨Z2109,Z5998,Z2109,Z2109⟩,⟨(R u90 Z3010 90),(R Z6916 u82 82),(R u90 Z3010 90),(R u90 Z3010 90)⟩,Z3922⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3980,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u83 Z950 83),Z5067,(R u83 Z950 83),(R u83 Z950 83)⟩,⟨Z2116,Z6018,Z2116,Z2116⟩,⟨(R u63 Z3030 63),(R Z6948 u88 88),(R u63 Z3030 63),(R u63 Z3030 63)⟩⟩,⟨⟨(R u1 Z200 1),Z4440,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R Z1259 u26 26),Z5244,(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨(R u46 Z2354 46),(R Z6192 u82 82),(R u46 Z2354 46),(R u46 Z2354 46)⟩,⟨(R u63 Z3237 63),Z7171,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u1 Z426 1),(R Z4750 u76 76),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1497,Z5487,Z1497,Z1497⟩,⟨(R u49 Z2606 49),Z6535,(R u49 Z2606 49),(R u49 Z2606 49)⟩,⟨Z3454,(R Z7565 u88 88),Z3454,Z3454⟩⟩,⟨⟨(R u46 Z681 46),(R Z4906 u76 76),(R u46 Z681 46),(R u46 Z681 46)⟩,⟨(R Z1814 u100 100),(R Z5785 u100 100),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u63 Z2826 63),(R Z6763 u82 82),(R u63 Z2826 63),(R u63 Z2826 63)⟩,Z3680⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u81 81),(R Z4064 u76 76),(R (R u65 Z34 65) u81 81),(R (R u65 Z34 65) u81 81)⟩,⟨Z983,Z5123,Z983,Z983⟩,⟨(R u46 Z2155 46),Z6059,(R u46 Z2155 46),(R u46 Z2155 46)⟩,⟨(R Z3094 u44 44),Z6982,(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨(R u38 Z256 38),Z4512,(R u38 Z256 38),(R u38 Z256 38)⟩,⟨(R u90 Z1326 90),(R Z5276 u100 100),(R u90 Z1326 90),(R u90 Z1326 90)⟩,⟨Z2401,(R Z6231 u82 82),Z2401,Z2401⟩,⟨(R u127 Z3261 127),(R Z7232 u82 82),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R Z484 u26 26),Z4777,(R Z484 u26 26),(R Z484 u26 26)⟩,⟨(R u86 Z1546 86),Z5508,(R u86 Z1546 86),(R u86 Z1546 86)⟩,⟨Z2657,Z6579,Z2657,Z2657⟩,⟨Z3525,Z7649,Z3525,Z3525⟩⟩,⟨⟨(R Z722 u110 110),(R Z4932 u76 76),(R Z722 u110 110),(R Z722 u110 110)⟩,⟨Z1887,Z5840,Z1887,Z1887⟩,⟨(R (R Z2883 u40 40) u54 54),Z6812,(R (R Z2883 u40 40) u54 54),(R (R Z2883 u40 40) u54 54)⟩,Z3756⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4160,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z1046 u22 22),(R Z5156 u100 100),(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨(R u108 Z2218 108),Z6099,(R u108 Z2218 108),(R u108 Z2218 108)⟩,⟨Z3115,(R Z7044 u82 82),Z3115,Z3115⟩⟩,⟨⟨(R u79 Z328 79),Z4644,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨(R u83 Z1376 83),Z5301,(R u83 Z1376 83),(R u83 Z1376 83)⟩,⟨(R u49 Z2514 49),(R Z6366 u88 88),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u127 Z3296 127),(R Z7291 u82 82),(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨(R u79 Z550 79),Z4812,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5651,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2688,Z6713,Z2688,Z2688⟩,⟨Z3593,Z7738,Z3593,Z3593⟩⟩,⟨⟨(R u79 Z748 79),(R Z4985 u76 76),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1977,Z5866,Z1977,Z1977⟩,⟨(R u113 Z2947 113),Z6842,(R u113 Z2947 113),(R u113 Z2947 113)⟩,Z3823⟩⟩,⟨⟨⟨Z152,Z4240,Z152,Z152⟩,⟨(R (R Z1150 u19 19) u31 31),Z5189,(R (R Z1150 u19 19) u31 31),(R (R Z1150 u19 19) u31 31)⟩,⟨Z2295,Z6146,Z2295,Z2295⟩,⟨(R u127 Z3163 127),Z7112,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R Z376 u40 40),Z4708,(R Z376 u40 40),(R Z376 u40 40)⟩,⟨(R (R Z1445 u76 76) u96 96),Z5441,(R (R Z1445 u76 76) u96 96),(R (R Z1445 u76 76) u96 96)⟩,⟨(R u49 Z2543 49),Z6454,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3378,(R Z7509 u88 88),Z3378,Z3378⟩⟩,⟨⟨Z618,Z4881,Z618,Z618⟩,⟨(R Z1763 u102 102),(R Z5764 u100 100),(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u113 Z2739 113),Z6737,(R u113 Z2739 113),(R u113 Z2739 113)⟩,Z3642⟩,⟨⟨(R u15 Z767 15),(R Z5041 u76 76),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R u104 (R (R Z2079 u100 100) u102 102) 104),Z5978,(R u104 (R (R Z2079 u100 100) u102 102) 104),(R u104 (R (R Z2079 u100 100) u102 102) 104)⟩,⟨(R u90 Z2995 90),Z6891,(R u90 Z2995 90),(R u90 Z2995 90)⟩,Z3863⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4004,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u83 Z960 83),Z5071,(R u83 Z960 83),(R u83 Z960 83)⟩,⟨Z2133,Z6030,Z2133,Z2133⟩,⟨(R u127 Z3050 127),(R Z6953 u88 88),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u65 Z221 65),Z4456,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u90 Z1265 90),Z5252,(R u90 Z1265 90),(R u90 Z1265 90)⟩,⟨(R u46 Z2358 46),(R Z6198 u82 82),(R u46 Z2358 46),(R u46 Z2358 46)⟩,⟨(R u127 Z3248 127),(R (R Z7204 u82 82) u88 88),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u65 Z441 65),Z4756,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1510,Z5492,Z1510,Z1510⟩,⟨(R u113 Z2623 113),Z6540,(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3465,Z7589,Z3465,Z3465⟩⟩,⟨⟨(R u46 Z690 46),(R Z4914 u76 76),(R u46 Z690 46),(R u46 Z690 46)⟩,⟨Z1822,Z5817,Z1822,Z1822⟩,⟨(R u127 Z2841 127),Z6785,(R u127 Z2841 127),(R u127 Z2841 127)⟩,Z3688⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4096 u76 76),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z987,(R Z5128 u100 100),Z987,Z987⟩,⟨(R u108 Z2166 108),Z6066,(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨Z3099,Z6992,Z3099,Z3099⟩⟩,⟨⟨(R u86 Z276 86),(R Z4572 u100 100),(R u86 Z276 86),(R u86 Z276 86)⟩,⟨(R u90 (R Z1335 u82 82) 90),Z5288,(R u90 (R Z1335 u82 82) 90),(R u90 (R Z1335 u82 82) 90)⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6312,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u63 Z3266 63),(R Z7240 u82 82),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u90 Z495 90),Z4781,(R u90 Z495 90),(R u90 Z495 90)⟩,⟨(R u32 Z1617 32),(R Z5613 u100 100),(R u32 Z1617 32),(R u32 Z1617 32)⟩,⟨Z2665,Z6598,Z2665,Z2665⟩,⟨Z3547,Z7657,Z3547,Z3547⟩⟩,⟨⟨(R u15 Z731 15),(R Z4936 u76 76),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1912,Z5847,Z1912,Z1912⟩,⟨(R u118 (R u104 Z2888 104) 118),Z6820,(R u118 (R u104 Z2888 104) 118),(R u118 (R u104 Z2888 104) 118)⟩,Z3762⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4176,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u86 Z1053 86),Z5173,(R u86 Z1053 86),(R u86 Z1053 86)⟩,⟨(R u108 Z2225 108),(R Z6115 u88 88),(R u108 Z2225 108),(R u108 Z2225 108)⟩,⟨Z3124,Z7071,Z3124,Z3124⟩⟩,⟨⟨(R u79 Z340 79),Z4660,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1390,Z5305,Z1390,Z1390⟩,⟨(R u113 Z2525 113),(R Z6372 u88 88),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3318,Z7424,Z3318,Z3318⟩⟩,⟨⟨(R u79 Z557 79),Z4836,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5669 u100 100),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R Z2697 u100 100),Z6719,(R Z2697 u100 100),(R Z2697 u100 100)⟩,⟨Z3614,Z7747,Z3614,Z3614⟩⟩,⟨⟨(R u79 Z753 79),(R Z4999 u76 76),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R u104 Z2004 104),Z5872,(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨(R u113 Z2956 113),Z6850,(R u113 Z2956 113),(R u113 Z2956 113)⟩,Z3830⟩⟩,⟨⟨⟨Z161,Z4320,Z161,Z161⟩,⟨(R u83 Z1174 83),Z5209,(R u83 Z1174 83),(R u83 Z1174 83)⟩,⟨Z2340,Z6166,Z2340,Z2340⟩,⟨Z3175,Z7119,Z3175,Z3175⟩⟩,⟨⟨Z380,Z4724,Z380,Z380⟩,⟨Z1455,Z5450,Z1455,Z1455⟩,⟨(R u49 Z2550 49),Z6460,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3399,(R Z7522 u88 88),Z3399,Z3399⟩⟩,⟨⟨(R u79 Z645 79),Z4886,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1774,(R Z5769 u100 100),Z1774,Z1774⟩,⟨(R u118 Z2781 118),Z6742,(R u118 Z2781 118),(R u118 Z2781 118)⟩,Z3649⟩,⟨⟨(R u79 Z793 79),(R Z5049 u76 76),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z2084,Z5986,Z2084,Z2084⟩,⟨Z3002,(R (R Z6903 u82 82) u88 88),Z3002,Z3002⟩,Z3874⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4028,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u83 (R Z964 u81 81) 83),Z5095,(R u83 (R Z964 u81 81) 83),(R u83 (R Z964 u81 81) 83)⟩,⟨(R u46 Z2141 46),(R Z6035 u82 82),(R u46 Z2141 46),(R u46 Z2141 46)⟩,⟨(R u127 Z3061 127),Z6968,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u65 Z232 65),(R Z4476 u100 100),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1277,Z5257,Z1277,Z1277⟩,⟨(R u46 (R u38 Z2362 38) 46),(R Z6203 u82 82),(R u46 (R u38 Z2362 38) 46),(R u46 (R u38 Z2362 38) 46)⟩,⟨(R u127 Z3252 127),(R (R Z7209 u82 82) u88 88),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u65 Z450 65),Z4764,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u90 Z1532 90),Z5499,(R u90 Z1532 90),(R u90 Z1532 90)⟩,⟨(R u113 Z2634 113),Z6558,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3491,Z7633,Z3491,Z3491⟩⟩,⟨⟨Z703,(R Z4920 u76 76),Z703,Z703⟩,⟨(R (R Z1840 u40 40) u44 44),Z5821,(R (R Z1840 u40 40) u44 44),(R (R Z1840 u40 40) u44 44)⟩,⟨(R u127 Z2850 127),(R Z6795 u88 88),(R u127 Z2850 127),(R u127 Z2850 127)⟩,Z3704⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4112 u76 76),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z995 u19 19),Z5136,(R Z995 u19 19),(R Z995 u19 19)⟩,⟨(R u108 Z2178 108),Z6071,(R u108 Z2178 108),(R u108 Z2178 108)⟩,⟨Z3106,Z7013,Z3106,Z3106⟩⟩,⟨⟨(R u86 Z287 86),(R Z4580 u100 100),(R u86 Z287 86),(R u86 Z287 86)⟩,⟨(R u90 (R Z1339 u82 82) 90),Z5293,(R u90 (R Z1339 u82 82) 90),(R u90 (R Z1339 u82 82) 90)⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6327,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u63 (R u32 Z3271 32) 63),(R Z7251 u82 82),(R u63 (R u32 Z3271 32) 63),(R u63 (R u32 Z3271 32) 63)⟩⟩,⟨⟨(R u90 Z505 90),Z4801,(R u90 Z505 90),(R u90 Z505 90)⟩,⟨(R u32 Z1624 32),Z5635,(R u32 Z1624 32),(R u32 Z1624 32)⟩,⟨Z2670,Z6618,Z2670,Z2670⟩,⟨Z3560,Z7689,Z3560,Z3560⟩⟩,⟨⟨(R u15 Z739 15),(R Z4959 u76 76),(R u15 Z739 15),(R u15 Z739 15)⟩,⟨(R Z1920 u102 102),Z5852,(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨Z2912,Z6828,Z2912,Z2912⟩,Z3767⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4196,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R Z1075 u81 81),Z5177,(R Z1075 u81 81),(R Z1075 u81 81)⟩,⟨(R u108 Z2274 108),Z6130,(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨(R u63 Z3128 63),(R Z7086 u88 88),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u79 Z346 79),Z4676,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R u32 Z1401 32),Z5309,(R u32 Z1401 32),(R u32 Z1401 32)⟩,⟨(R u113 Z2530 113),(R Z6391 u88 88),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3325,Z7452,Z3325,Z3325⟩⟩,⟨⟨Z579,Z4848,Z579,Z579⟩,⟨(R u38 Z1723 38),Z5702,(R u38 Z1723 38),(R u38 Z1723 38)⟩,⟨(R u49 Z2712 49),Z6723,(R u49 Z2712 49),(R u49 Z2712 49)⟩,⟨Z3618,Z7770,Z3618,Z3618⟩⟩,⟨⟨(R u15 Z759 15),(R (R Z5017 u76 76) u100 100),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R u104 Z2010 104),Z5956,(R u104 Z2010 104),(R u104 Z2010 104)⟩,⟨Z2966,Z6862,Z2966,Z2966⟩,Z3843⟩⟩,⟨⟨⟨Z173,Z4348,Z173,Z173⟩,⟨(R u32 Z1191 32),Z5216,(R u32 Z1191 32),(R u32 Z1191 32)⟩,⟨(R Z2344 u110 110),(R (R Z6180 u82 82) u88 88),(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨(R u118 Z3208 118),Z7131,(R u118 Z3208 118),(R u118 Z3208 118)⟩⟩,⟨⟨(R u104 Z392 104),(R Z4734 u76 76),(R u104 Z392 104),(R u104 Z392 104)⟩,⟨Z1483,(R Z5466 u100 100),Z1483,Z1483⟩,⟨(R u113 Z2570 113),Z6483,(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3418,(R Z7530 u88 88),Z3418,Z3418⟩⟩,⟨⟨(R u79 Z656 79),Z4891,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1788,(R Z5773 u100 100),Z1788,Z1788⟩,⟨(R u118 (R u86 Z2792 86) 118),(R (R Z6750 u82 82) u88 88),(R u118 (R u86 Z2792 86) 118),(R u118 (R u86 Z2792 86) 118)⟩,Z3656⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R Z5054 u76 76),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z2105,Z5994,Z2105,Z2105⟩,⟨(R u90 Z3007 90),(R Z6909 u82 82),(R u90 Z3007 90),(R u90 Z3007 90)⟩,Z3883⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4044,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u83 (R Z969 u81 81) 83),Z5100,(R u83 (R Z969 u81 81) 83),(R u83 (R Z969 u81 81) 83)⟩,⟨Z2145,(R Z6047 u88 88),Z2145,Z2145⟩,⟨Z3071,Z6974,Z3071,Z3071⟩⟩,⟨⟨(R u65 Z239 65),Z4496,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u90 Z1318 90),(R Z5272 u100 100),(R u90 Z1318 90),(R u90 Z1318 90)⟩,⟨(R u46 (R u38 Z2366 38) 46),(R Z6212 u82 82),(R u46 (R u38 Z2366 38) 46),(R u46 (R u38 Z2366 38) 46)⟩,⟨(R u127 Z3257 127),(R Z7227 u82 82),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z472,Z4769,Z472,Z472⟩,⟨Z1536,Z5504,Z1536,Z1536⟩,⟨Z2652,Z6567,Z2652,Z2652⟩,⟨Z3510,Z7642,Z3510,Z3510⟩⟩,⟨⟨Z718,(R (R Z4927 u76 76) u100 100),Z718,Z718⟩,⟨(R u38 Z1873 38),Z5828,(R u38 Z1873 38),(R u38 Z1873 38)⟩,⟨Z2866,(R Z6800 u88 88),Z2866,Z2866⟩,Z3722⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4132,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R (R Z1022 u82 82) u88 88),(R Z5152 u100 100),(R (R Z1022 u82 82) u88 88),(R (R Z1022 u82 82) u88 88)⟩,⟨(R Z2211 u44 44),Z6090,(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨Z3110,(R (R Z7039 u82 82) u88 88),Z3110,Z3110⟩⟩,⟨⟨(R u15 Z308 15),Z4628,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R Z1364 u31 31),Z5297,(R Z1364 u31 31),(R Z1364 u31 31)⟩,⟨(R u108 (R u104 Z2498 104) 108),(R Z6360 u88 88),(R u108 (R u104 Z2498 104) 108),(R u108 (R u104 Z2498 104) 108)⟩,⟨(R u127 Z3291 127),(R Z7266 u82 82),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R u15 Z519 15),Z4808,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R u32 (R Z1630 u31 31) 32),Z5647,(R u32 (R Z1630 u31 31) 32),(R u32 (R Z1630 u31 31) 32)⟩,⟨Z2678,Z6663,Z2678,Z2678⟩,⟨Z3578,Z7720,Z3578,Z3578⟩⟩,⟨⟨(R u79 Z744 79),(R Z4964 u76 76),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u38 Z1931 38),Z5861,(R u38 Z1931 38),(R u38 Z1931 38)⟩,⟨(R u49 Z2932 49),Z6836,(R u49 Z2932 49),(R u49 Z2932 49)⟩,Z3794⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4224,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u118 (R u86 Z1122 86) 118),Z5185,(R u118 (R u86 Z1122 86) 118),(R u118 (R u86 Z1122 86) 118)⟩,⟨(R u108 (R Z2291 u76 76) 108),Z6135,(R u108 (R Z2291 u76 76) 108),(R u108 (R Z2291 u76 76) 108)⟩,⟨(R u127 Z3152 127),Z7107,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨Z359,Z4692,Z359,Z359⟩,⟨(R u32 Z1413 32),(R Z5433 u100 100),(R u32 Z1413 32),(R u32 Z1413 32)⟩,⟨(R u113 Z2535 113),Z6411,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3357,(R Z7501 u88 88),Z3357,Z3357⟩⟩,⟨⟨(R Z588 u44 44),(R Z4864 u100 100),(R Z588 u44 44),(R Z588 u44 44)⟩,⟨(R (R Z1759 u100 100) u102 102),Z5707,(R (R Z1759 u100 100) u102 102),(R (R Z1759 u100 100) u102 102)⟩,⟨(R u118 (R u113 Z2731 113) 118),(R Z6731 u82 82),(R u118 (R u113 Z2731 113) 118),(R u118 (R u113 Z2731 113) 118)⟩,⟨Z3633,Z7795,Z3633,Z3633⟩⟩,⟨⟨(R u15 Z763 15),(R Z5032 u76 76),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R u104 Z2066 104),(R Z5963 u82 82),(R u104 Z2066 104),(R u104 Z2066 104)⟩,⟨(R Z2989 u26 26),(R Z6884 u82 82),(R Z2989 u26 26),(R Z2989 u26 26)⟩,Z3854⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u100 100),Z4364,(R (R Z191 u76 76) u100 100),(R (R Z191 u76 76) u100 100)⟩,⟨Z1201,Z5221,Z1201,Z1201⟩,⟨(R u46 (R u38 Z2350 38) 46),(R Z6186 u82 82),(R u46 (R u38 Z2350 38) 46),(R u46 (R u38 Z2350 38) 46)⟩,⟨(R u118 Z3221 118),Z7144,(R u118 Z3221 118),(R u118 Z3221 118)⟩⟩,⟨⟨Z406,(R Z4744 u76 76),Z406,Z406⟩,⟨Z1493,(R Z5470 u100 100),Z1493,Z1493⟩,⟨Z2594,Z6498,Z2594,Z2594⟩,⟨Z3436,(R Z7538 u88 88),Z3436,Z3436⟩⟩,⟨⟨(R u79 Z660 79),Z4901,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1809,(R Z5779 u100 100),Z1809,Z1809⟩,⟨Z2806,(R Z6755 u82 82),Z2806,Z2806⟩,Z3665⟩,⟨⟨(R Z888 u26 26),Z5061,(R Z888 u26 26),(R Z888 u26 26)⟩,⟨Z2110,Z5999,Z2110,Z2110⟩,⟨(R u90 Z3011 90),(R Z6932 u88 88),(R u90 Z3011 90),(R u90 Z3011 90)⟩,(R Z3934 u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3984,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u83 Z951 83),Z5068,(R u83 Z951 83),(R u83 Z951 83)⟩,⟨Z2122,Z6019,Z2122,Z2122⟩,⟨(R u63 Z3037 63),(R Z6949 u88 88),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u1 Z201 1),Z4444,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R Z1260 u26 26),Z5245,(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨(R u46 Z2355 46),(R Z6194 u82 82),(R u46 Z2355 46),(R u46 Z2355 46)⟩,⟨(R u63 Z3238 63),(R (R Z7188 u82 82) u88 88),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u65 Z434 65),Z4751,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1500,Z5488,Z1500,Z1500⟩,⟨(R u49 Z2608 49),Z6536,(R u49 Z2608 49),(R u49 Z2608 49)⟩,⟨Z3460,Z7568,Z3460,Z3460⟩⟩,⟨⟨Z682,(R Z4908 u76 76),Z682,Z682⟩,⟨(R Z1815 u100 100),(R Z5786 u100 100),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u127 Z2834 127),(R Z6779 u88 88),(R u127 Z2834 127),(R u127 Z2834 127)⟩,Z3683⟩⟩,⟨⟨⟨Z35,(R Z4072 u76 76),Z35,Z35⟩,⟨Z984,Z5124,Z984,Z984⟩,⟨Z2156,Z6062,Z2156,Z2156⟩,⟨(R Z3095 u44 44),Z6986,(R Z3095 u44 44),(R Z3095 u44 44)⟩⟩,⟨⟨(R u38 Z262 38),(R Z4560 u100 100),(R u38 Z262 38),(R u38 Z262 38)⟩,⟨(R u90 Z1327 90),Z5285,(R u90 Z1327 90),(R u90 Z1327 90)⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z6295 u88 88),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u127 Z3263 127),(R Z7235 u82 82),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R Z485 u26 26),Z4778,(R Z485 u26 26),(R Z485 u26 26)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5594,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨Z2659,Z6580,Z2659,Z2659⟩,⟨Z3536,Z7651,Z3536,Z3536⟩⟩,⟨⟨(R Z723 u110 110),(R Z4933 u76 76),(R Z723 u110 110),(R Z723 u110 110)⟩,⟨Z1891,Z5843,Z1891,Z1891⟩,⟨(R Z2884 u40 40),Z6817,(R Z2884 u40 40),(R Z2884 u40 40)⟩,Z3758⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4164,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z1048 u22 22),Z5166,(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨(R u108 Z2219 108),(R Z6102 u82 82),(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨(R u108 Z3116 108),(R Z7045 u82 82),(R u108 Z3116 108),(R u108 Z3116 108)⟩⟩,⟨⟨(R u79 Z331 79),Z4648,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨(R u83 Z1381 83),Z5302,(R u83 Z1381 83),(R u83 Z1381 83)⟩,⟨(R u49 Z2515 49),(R Z6367 u88 88),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u127 Z3298 127),(R Z7401 u88 88),(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩,⟨⟨(R u79 Z551 79),(R Z4828 u100 100),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5652,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2691,(R Z6714 u82 82),Z2691,Z2691⟩,⟨Z3595,Z7740,Z3595,Z3595⟩⟩,⟨⟨(R u79 Z749 79),(R Z4987 u76 76),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1996,Z5869,Z1996,Z1996⟩,⟨(R u113 Z2952 113),Z6845,(R u113 Z2952 113),(R u113 Z2952 113)⟩,Z3826⟩⟩,⟨⟨⟨Z158,Z4244,Z158,Z158⟩,⟨(R (R Z1154 u19 19) u31 31),Z5190,(R (R Z1154 u19 19) u31 31),(R (R Z1154 u19 19) u31 31)⟩,⟨(R u46 Z2300 46),Z6147,(R u46 Z2300 46),(R u46 Z2300 46)⟩,⟨(R u127 Z3164 127),Z7115,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R Z377 u40 40),Z4712,(R Z377 u40 40),(R Z377 u40 40)⟩,⟨Z1447,Z5442,Z1447,Z1447⟩,⟨(R u49 Z2544 49),Z6455,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3392,(R Z7511 u88 88),Z3392,Z3392⟩⟩,⟨⟨(R u15 Z621 15),Z4883,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1765,(R Z5765 u100 100),Z1765,Z1765⟩,⟨(R u113 Z2743 113),Z6738,(R u113 Z2743 113),(R u113 Z2743 113)⟩,Z3644⟩,⟨⟨(R u32 (R u15 Z768 15) 32),(R Z5043 u76 76),(R u32 (R u15 Z768 15) 32),(R u32 (R u15 Z768 15) 32)⟩,⟨(R u104 (R Z2081 u100 100) 104),Z5979,(R u104 (R Z2081 u100 100) 104),(R u104 (R Z2081 u100 100) 104)⟩,⟨Z2997,Z6895,Z2997,Z2997⟩,Z3864⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4012 u100 100),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u83 Z961 83),Z5072,(R u83 Z961 83),(R u83 Z961 83)⟩,⟨Z2134,Z6031,Z2134,Z2134⟩,⟨(R u127 Z3051 127),(R Z6956 u88 88),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u65 Z225 65),Z4460,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u90 Z1267 90),Z5254,(R u90 Z1267 90),(R u90 Z1267 90)⟩,⟨(R u46 (R u38 Z2359 38) 46),(R Z6199 u82 82),(R u46 (R u38 Z2359 38) 46),(R u46 (R u38 Z2359 38) 46)⟩,⟨(R u127 Z3249 127),(R (R Z7205 u82 82) u88 88),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4758 u100 100),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u32 Z1516 32),Z5493,(R u32 Z1516 32),(R u32 Z1516 32)⟩,⟨(R u113 (R u83 Z2624 83) 113),Z6546,(R u113 (R u83 Z2624 83) 113),(R u113 (R u83 Z2624 83) 113)⟩,⟨Z3467,Z7591,Z3467,Z3467⟩⟩,⟨⟨(R u46 Z691 46),(R Z4917 u76 76),(R u46 Z691 46),(R u46 Z691 46)⟩,⟨Z1828,Z5818,Z1828,Z1828⟩,⟨(R u127 Z2846 127),Z6790,(R u127 Z2846 127),(R u127 Z2846 127)⟩,Z3697⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4100 u76 76),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z988,Z5131,Z988,Z988⟩,⟨Z2172,Z6067,Z2172,Z2172⟩,⟨(R u108 Z3100 108),Z6998,(R u108 Z3100 108),(R u108 Z3100 108)⟩⟩,⟨⟨(R u86 Z281 86),(R Z4576 u100 100),(R u86 Z281 86),(R u86 Z281 86)⟩,⟨(R u90 (R Z1336 u82 82) 90),Z5290,(R u90 (R Z1336 u82 82) 90),(R u90 (R Z1336 u82 82) 90)⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6314,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u63 (R u32 Z3268 32) 63),(R Z7245 u82 82),(R u63 (R u32 Z3268 32) 63),(R u63 (R u32 Z3268 32) 63)⟩⟩,⟨⟨(R u90 Z502 90),Z4782,(R u90 Z502 90),(R u90 Z502 90)⟩,⟨(R u32 Z1620 32),(R Z5614 u100 100),(R u32 Z1620 32),(R u32 Z1620 32)⟩,⟨Z2666,Z6599,Z2666,Z2666⟩,⟨Z3553,Z7659,Z3553,Z3553⟩⟩,⟨⟨(R u15 Z732 15),(R Z4953 u76 76),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1913,Z5849,Z1913,Z1913⟩,⟨(R u118 Z2896 118),Z6821,(R u118 Z2896 118),(R u118 Z2896 118)⟩,Z3763⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4180,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u86 Z1057 86),Z5174,(R u86 Z1057 86),(R u86 Z1057 86)⟩,⟨Z2241,Z6119,Z2241,Z2241⟩,⟨(R u63 Z3125 63),(R Z7083 u88 88),(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨(R u79 Z341 79),Z4664,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1394,Z5306,Z1394,Z1394⟩,⟨(R u113 Z2526 113),(R Z6379 u88 88),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3320,Z7426,Z3320,Z3320⟩⟩,⟨⟨(R Z562 u76 76),Z4837,(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5671 u100 100),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R Z2698 u100 100),Z6720,(R Z2698 u100 100),(R Z2698 u100 100)⟩,⟨Z3615,Z7756,Z3615,Z3615⟩⟩,⟨⟨(R u79 Z754 79),(R Z5000 u76 76),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R u104 Z2006 104),Z5943,(R u104 Z2006 104),(R u104 Z2006 104)⟩,⟨(R u113 Z2958 113),Z6855,(R u113 Z2958 113),(R u113 Z2958 113)⟩,Z3831⟩⟩,⟨⟨⟨Z162,(R Z4332 u100 100),Z162,Z162⟩,⟨(R Z1179 u88 88),Z5210,(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2341,(R Z6174 u82 82),Z2341,Z2341⟩,⟨Z3177,Z7120,Z3177,Z3177⟩⟩,⟨⟨(R u104 Z383 104),Z4728,(R u104 Z383 104),(R u104 Z383 104)⟩,⟨Z1456,Z5451,Z1456,Z1456⟩,⟨(R u49 Z2551 49),Z6464,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3412,(R Z7523 u88 88),Z3412,Z3412⟩⟩,⟨⟨(R u79 Z646 79),Z4887,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1785,(R Z5770 u100 100),Z1785,Z1785⟩,⟨(R u118 (R u86 Z2783 86) 118),Z6745,(R u118 (R u86 Z2783 86) 118),(R u118 (R u86 Z2783 86) 118)⟩,Z3651⟩,⟨⟨(R (R Z810 u76 76) u96 96),(R Z5051 u76 76),(R (R Z810 u76 76) u96 96),(R (R Z810 u76 76) u96 96)⟩,⟨Z2086,Z5990,Z2086,Z2086⟩,⟨Z3003,(R Z6905 u82 82),Z3003,Z3003⟩,Z3875⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4032,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u83 (R Z965 u81 81) 83),Z5096,(R u83 (R Z965 u81 81) 83),(R u83 (R Z965 u81 81) 83)⟩,⟨(R u46 Z2142 46),(R Z6036 u82 82),(R u46 Z2142 46),(R u46 Z2142 46)⟩,⟨(R u127 Z3062 127),Z6971,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u65 Z233 65),Z4484,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R Z1287 u81 81),(R Z5269 u100 100),(R Z1287 u81 81),(R Z1287 u81 81)⟩,⟨(R u46 (R u38 Z2363 38) 46),(R Z6204 u82 82),(R u46 (R u38 Z2363 38) 46),(R u46 (R u38 Z2363 38) 46)⟩,⟨(R u127 Z3253 127),(R (R Z7212 u82 82) u88 88),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u65 Z452 65),Z4765,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u90 Z1533 90),Z5500,(R u90 Z1533 90),(R u90 Z1533 90)⟩,⟨(R u113 (R u83 Z2635 83) 113),Z6559,(R u113 (R u83 Z2635 83) 113),(R u113 (R u83 Z2635 83) 113)⟩,⟨Z3493,Z7634,Z3493,Z3493⟩⟩,⟨⟨Z708,(R Z4922 u76 76),Z708,Z708⟩,⟨(R (R Z1843 u40 40) u44 44),Z5823,(R (R Z1843 u40 40) u44 44),(R (R Z1843 u40 40) u44 44)⟩,⟨(R u127 Z2852 127),(R Z6796 u88 88),(R u127 Z2852 127),(R u127 Z2852 127)⟩,Z3706⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4116 u76 76),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u83 Z1004 83),(R Z5149 u100 100),(R u83 Z1004 83),(R u83 Z1004 83)⟩,⟨Z2182,Z6072,Z2182,Z2182⟩,⟨(R u108 Z3107 108),Z7024,(R u108 Z3107 108),(R u108 Z3107 108)⟩⟩,⟨⟨(R u86 Z290 86),(R Z4584 u100 100),(R u86 Z290 86),(R u86 Z290 86)⟩,⟨(R u90 (R Z1340 u82 82) 90),Z5294,(R u90 (R Z1340 u82 82) 90),(R u90 (R Z1340 u82 82) 90)⟩,⟨Z2454,Z6338,Z2454,Z2454⟩,⟨(R u63 Z3272 63),(R Z7254 u82 82),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R Z507 u76 76),(R Z4803 u100 100),(R Z507 u76 76),(R Z507 u76 76)⟩,⟨(R u32 (R Z1627 u31 31) 32),Z5636,(R u32 (R Z1627 u31 31) 32),(R u32 (R Z1627 u31 31) 32)⟩,⟨Z2671,Z6619,Z2671,Z2671⟩,⟨Z3561,Z7691,Z3561,Z3561⟩⟩,⟨⟨(R (R u15 Z741 15) u31 31),(R Z4961 u76 76),(R (R u15 Z741 15) u31 31),(R (R u15 Z741 15) u31 31)⟩,⟨(R Z1922 u102 102),Z5853,(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u49 Z2920 49),Z6829,(R u49 Z2920 49),(R u49 Z2920 49)⟩,Z3771⟩⟩,⟨⟨⟨(R u83 (R u65 Z126 65) 83),Z4204,(R u83 (R u65 Z126 65) 83),(R u83 (R u65 Z126 65) 83)⟩,⟨(R u86 Z1110 86),Z5180,(R u86 Z1110 86),(R u86 Z1110 86)⟩,⟨(R u108 Z2280 108),Z6131,(R u108 Z2280 108),(R u108 Z2280 108)⟩,⟨(R u63 Z3138 63),(R Z7089 u88 88),(R u63 Z3138 63),(R u63 Z3138 63)⟩⟩,⟨⟨Z349,Z4680,Z349,Z349⟩,⟨Z1404,Z5310,Z1404,Z1404⟩,⟨(R u113 Z2531 113),(R Z6398 u88 88),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3335,Z7458,Z3335,Z3335⟩⟩,⟨⟨Z582,(R Z4861 u100 100),Z582,Z582⟩,⟨(R u38 Z1725 38),Z5703,(R u38 Z1725 38),(R u38 Z1725 38)⟩,⟨(R u49 Z2719 49),Z6725,(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3619,Z7773,Z3619,Z3619⟩⟩,⟨⟨(R u15 Z760 15),(R (R Z5018 u76 76) u100 100),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z2029,Z5958,Z2029,Z2029⟩,⟨Z2977,Z6871,Z2977,Z2977⟩,Z3847⟩⟩,⟨⟨⟨Z179,Z4352,Z179,Z179⟩,⟨Z1192,Z5218,Z1192,Z1192⟩,⟨(R Z2345 u110 110),(R Z6182 u82 82),(R Z2345 u110 110),(R Z2345 u110 110)⟩,⟨(R u118 Z3212 118),Z7134,(R u118 Z3212 118),(R u118 Z3212 118)⟩⟩,⟨⟨(R u104 Z394 104),(R Z4736 u76 76),(R u104 Z394 104),(R u104 Z394 104)⟩,⟨Z1490,(R Z5467 u100 100),Z1490,Z1490⟩,⟨(R u118 (R u113 Z2572 113) 118),Z6490,(R u118 (R u113 Z2572 113) 118),(R u118 (R u113 Z2572 113) 118)⟩,⟨Z3420,(R Z7531 u88 88),Z3420,Z3420⟩⟩,⟨⟨(R u79 Z657 79),Z4894,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1789,(R Z5774 u100 100),Z1789,Z1789⟩,⟨(R u118 (R u86 Z2794 86) 118),(R Z6752 u82 82),(R u118 (R u86 Z2794 86) 118),(R u118 (R u86 Z2794 86) 118)⟩,Z3658⟩,⟨⟨(R (R Z885 u22 22) u26 26),(R Z5055 u76 76),(R (R Z885 u22 22) u26 26),(R (R Z885 u22 22) u26 26)⟩,⟨Z2107,Z5995,Z2107,Z2107⟩,⟨Z3008,(R Z6911 u82 82),Z3008,Z3008⟩,Z3885⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4048,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z970,Z5101,Z970,Z970⟩,⟨Z2146,(R Z6048 u88 88),Z2146,Z2146⟩,⟨Z3082,Z6976,Z3082,Z3082⟩⟩,⟨⟨Z244,Z4500,Z244,Z244⟩,⟨(R u90 Z1320 90),(R Z5273 u100 100),(R u90 Z1320 90),(R u90 Z1320 90)⟩,⟨(R u46 Z2367 46),(R Z6222 u82 82),(R u46 Z2367 46),(R u46 Z2367 46)⟩,⟨(R u127 Z3258 127),(R Z7228 u82 82),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R Z480 u26 26),Z4771,(R Z480 u26 26),(R Z480 u26 26)⟩,⟨(R u90 (R u86 Z1543 86) 90),Z5505,(R u90 (R u86 Z1543 86) 90),(R u90 (R u86 Z1543 86) 90)⟩,⟨Z2653,Z6570,Z2653,Z2653⟩,⟨Z3517,Z7643,Z3517,Z3517⟩⟩,⟨⟨(R Z719 u110 110),(R Z4929 u76 76),(R Z719 u110 110),(R Z719 u110 110)⟩,⟨(R u38 Z1874 38),Z5830,(R u38 Z1874 38),(R u38 Z1874 38)⟩,⟨(R (R Z2880 u40 40) u54 54),(R Z6803 u88 88),(R (R Z2880 u40 40) u54 54),(R (R Z2880 u40 40) u54 54)⟩,Z3724⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4140,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1023,(R Z5153 u100 100),Z1023,Z1023⟩,⟨(R Z2212 u44 44),Z6091,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u108 Z3111 108),(R Z7041 u82 82),(R u108 Z3111 108),(R u108 Z3111 108)⟩⟩,⟨⟨(R u15 Z309 15),Z4632,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R (R Z1366 u19 19) u31 31),Z5298,(R (R Z1366 u19 19) u31 31),(R (R Z1366 u19 19) u31 31)⟩,⟨(R u49 Z2509 49),(R Z6362 u88 88),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u127 Z3292 127),(R Z7269 u82 82),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R u15 Z525 15),Z4809,(R u15 Z525 15),(R u15 Z525 15)⟩,⟨(R u32 (R Z1631 u31 31) 32),Z5648,(R u32 (R Z1631 u31 31) 32),(R u32 (R Z1631 u31 31) 32)⟩,⟨Z2680,Z6670,Z2680,Z2680⟩,⟨Z3579,Z7731,Z3579,Z3579⟩⟩,⟨⟨(R u79 Z745 79),(R Z4965 u76 76),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u46 (R u38 Z1933 38) 46),Z5863,(R u46 (R u38 Z1933 38) 46),(R u46 (R u38 Z1933 38) 46)⟩,⟨(R u113 Z2940 113),Z6838,(R u113 Z2940 113),(R u113 Z2940 113)⟩,Z3799⟩⟩,⟨⟨⟨(R u83 (R u65 Z130 65) 83),Z4228,(R u83 (R u65 Z130 65) 83),(R u83 (R u65 Z130 65) 83)⟩,⟨(R (R u86 (R Z1123 u82 82) 86) u88 88),Z5186,(R (R u86 (R Z1123 u82 82) 86) u88 88),(R (R u86 (R Z1123 u82 82) 86) u88 88)⟩,⟨(R u108 (R (R Z2292 u76 76) u100 100) 108),Z6138,(R u108 (R (R Z2292 u76 76) u100 100) 108),(R u108 (R (R Z2292 u76 76) u100 100) 108)⟩,⟨(R u127 Z3153 127),Z7108,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨Z365,Z4696,Z365,Z365⟩,⟨(R u90 Z1422 90),Z5436,(R u90 Z1422 90),(R u90 Z1422 90)⟩,⟨(R u113 Z2537 113),Z6414,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3359,(R Z7502 u88 88),Z3359,Z3359⟩⟩,⟨⟨(R Z589 u44 44),(R Z4865 u100 100),(R Z589 u44 44),(R Z589 u44 44)⟩,⟨(R (R Z1760 u100 100) u102 102),(R Z5761 u100 100),(R (R Z1760 u100 100) u102 102),(R (R Z1760 u100 100) u102 102)⟩,⟨(R u118 (R u113 Z2732 113) 118),(R Z6734 u88 88),(R u118 (R u113 Z2732 113) 118),(R u118 (R u113 Z2732 113) 118)⟩,⟨Z3637,Z7805,Z3637,Z3637⟩⟩,⟨⟨(R u32 (R u15 Z764 15) 32),(R Z5035 u76 76),(R u32 (R u15 Z764 15) 32),(R u32 (R u15 Z764 15) 32)⟩,⟨(R u104 Z2076 104),Z5970,(R u104 Z2076 104),(R u104 Z2076 104)⟩,⟨(R Z2990 u26 26),(R Z6887 u88 88),(R Z2990 u26 26),(R Z2990 u26 26)⟩,Z3858⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u100 100),Z4368,(R (R Z192 u76 76) u100 100),(R (R Z192 u76 76) u100 100)⟩,⟨(R u32 Z1202 32),(R Z5237 u100 100),(R u32 Z1202 32),(R u32 Z1202 32)⟩,⟨(R u46 Z2351 46),(R Z6187 u82 82),(R u46 Z2351 46),(R u46 Z2351 46)⟩,⟨(R Z3226 u110 110),Z7146,(R Z3226 u110 110),(R Z3226 u110 110)⟩⟩,⟨⟨(R u1 Z411 1),(R Z4747 u76 76),(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1494,(R Z5471 u100 100),Z1494,Z1494⟩,⟨(R u49 Z2595 49),Z6500,(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3437,(R Z7540 u88 88),Z3437,Z3437⟩⟩,⟨⟨Z669,Z4902,Z669,Z669⟩,⟨Z1810,(R Z5780 u100 100),Z1810,Z1810⟩,⟨(R u63 Z2814 63),(R Z6756 u82 82),(R u63 Z2814 63),(R u63 Z2814 63)⟩,Z3670⟩,⟨⟨(R (R Z889 u22 22) u26 26),(R Z5063 u100 100),(R (R Z889 u22 22) u26 26),(R (R Z889 u22 22) u26 26)⟩,⟨Z2112,Z6000,Z2112,Z2112⟩,⟨Z3012,Z6937,Z3012,Z3012⟩,Z3958⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3992,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u83 Z952 83),Z5069,(R u83 Z952 83),(R u83 Z952 83)⟩,⟨Z2130,Z6026,Z2130,Z2130⟩,⟨(R u127 Z3045 127),(R Z6950 u88 88),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u1 Z213 1),Z4448,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R u90 Z1262 90),Z5246,(R u90 Z1262 90),(R u90 Z1262 90)⟩,⟨(R u46 (R u38 Z2356 38) 46),(R Z6195 u82 82),(R u46 (R u38 Z2356 38) 46),(R u46 (R u38 Z2356 38) 46)⟩,⟨(R u63 Z3241 63),(R (R Z7202 u82 82) u88 88),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u65 Z437 65),Z4753,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u32 Z1503 32),Z5490,(R u32 Z1503 32),(R u32 Z1503 32)⟩,⟨(R u113 Z2621 113),Z6538,(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3463,Z7572,Z3463,Z3463⟩⟩,⟨⟨Z688,(R Z4909 u76 76),Z688,Z688⟩,⟨Z1817,(R Z5787 u100 100),Z1817,Z1817⟩,⟨(R u127 Z2837 127),Z6783,(R u127 Z2837 127),(R u127 Z2837 127)⟩,Z3684⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4084 u76 76) u100 100),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z985,Z5125,Z985,Z985⟩,⟨(R u108 Z2164 108),Z6063,(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨(R Z3096 u44 44),Z6989,(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨(R Z268 u22 22),(R Z4564 u100 100),(R Z268 u22 22),(R Z268 u22 22)⟩,⟨(R u90 Z1330 90),Z5286,(R u90 Z1330 90),(R u90 Z1330 90)⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6310,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3264,(R Z7237 u82 82),Z3264,Z3264⟩⟩,⟨⟨(R u90 Z491 90),Z4779,(R u90 Z491 90),(R u90 Z491 90)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5597,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨Z2661,Z6590,Z2661,Z2661⟩,⟨Z3539,Z7652,Z3539,Z3539⟩⟩,⟨⟨(R u15 Z727 15),(R Z4934 u76 76),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1897,Z5844,Z1897,Z1897⟩,⟨(R (R Z2885 u40 40) u54 54),Z6818,(R (R Z2885 u40 40) u54 54),(R (R Z2885 u40 40) u54 54)⟩,Z3760⟩⟩,⟨⟨⟨(R Z87 u82 82),Z4168,(R Z87 u82 82),(R Z87 u82 82)⟩,⟨(R u86 Z1051 86),Z5168,(R u86 Z1051 86),(R u86 Z1051 86)⟩,⟨(R u108 Z2223 108),(R Z6103 u82 82),(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨(R u108 Z3117 108),(R Z7047 u82 82),(R u108 Z3117 108),(R u108 Z3117 108)⟩⟩,⟨⟨(R u79 Z334 79),Z4652,(R u79 Z334 79),(R u79 Z334 79)⟩,⟨(R u83 Z1382 83),Z5303,(R u83 Z1382 83),(R u83 Z1382 83)⟩,⟨(R u49 Z2518 49),(R Z6368 u88 88),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R Z3316 u96 96),(R Z7403 u88 88),(R Z3316 u96 96),(R Z3316 u96 96)⟩⟩,⟨⟨(R u79 Z555 79),Z4831,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5665 u100 100),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R Z2694 u100 100),Z6716,(R Z2694 u100 100),(R Z2694 u100 100)⟩,⟨Z3602,Z7742,Z3602,Z3602⟩⟩,⟨⟨(R u79 Z750 79),(R Z4989 u76 76),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R Z2001 u40 40),Z5870,(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R u113 Z2953 113),Z6847,(R u113 Z2953 113),(R u113 Z2953 113)⟩,Z3828⟩⟩,⟨⟨⟨Z159,Z4248,Z159,Z159⟩,⟨(R u83 Z1167 83),Z5191,(R u83 Z1167 83),(R u83 Z1167 83)⟩,⟨Z2338,Z6158,Z2338,Z2338⟩,⟨(R u127 Z3165 127),Z7117,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R Z378 u40 40),Z4716,(R Z378 u40 40),(R Z378 u40 40)⟩,⟨Z1452,(R Z5444 u100 100),Z1452,Z1452⟩,⟨(R u49 Z2545 49),Z6458,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3395,(R Z7512 u88 88),Z3395,Z3395⟩⟩,⟨⟨(R u15 Z622 15),Z4884,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1770,(R Z5766 u100 100),Z1770,Z1770⟩,⟨(R u113 Z2744 113),Z6739,(R u113 Z2744 113),(R u113 Z2744 113)⟩,Z3645⟩,⟨⟨(R u79 Z786 79),(R Z5046 u76 76),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R u104 (R (R Z2082 u100 100) u102 102) 104),Z5982,(R u104 (R (R Z2082 u100 100) u102 102) 104),(R u104 (R (R Z2082 u100 100) u102 102) 104)⟩,⟨(R u90 Z2998 90),Z6898,(R u90 Z2998 90),(R u90 Z2998 90)⟩,Z3866⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4020,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u83 Z962 83),(R Z5092 u100 100),(R u83 Z962 83),(R u83 Z962 83)⟩,⟨Z2135,Z6032,Z2135,Z2135⟩,⟨(R u127 Z3056 127),(R Z6958 u88 88),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u65 Z226 65),Z4464,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u90 Z1268 90),Z5255,(R u90 Z1268 90),(R u90 Z1268 90)⟩,⟨(R u46 Z2360 46),(R Z6200 u82 82),(R u46 Z2360 46),(R u46 Z2360 46)⟩,⟨(R u127 Z3250 127),(R (R Z7206 u82 82) u88 88),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u65 Z447 65),Z4761,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R (R Z1525 u22 22) u26 26),Z5495,(R (R Z1525 u22 22) u26 26),(R (R Z1525 u22 22) u26 26)⟩,⟨(R u113 Z2632 113),Z6547,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3488,Z7594,Z3488,Z3488⟩⟩,⟨⟨Z692,(R Z4918 u76 76),Z692,Z692⟩,⟨Z1834,Z5819,Z1834,Z1834⟩,⟨(R u127 Z2847 127),Z6792,(R u127 Z2847 127),(R u127 Z2847 127)⟩,Z3699⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4104 u76 76),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z989,Z5134,Z989,Z989⟩,⟨(R u108 Z2176 108),Z6068,(R u108 Z2176 108),(R u108 Z2176 108)⟩,⟨Z3101,Z7001,Z3101,Z3101⟩⟩,⟨⟨Z284,(R Z4577 u100 100),Z284,Z284⟩,⟨(R u90 Z1337 90),Z5291,(R u90 Z1337 90),(R u90 Z1337 90)⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6316,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u63 Z3269 63),(R Z7248 u82 82),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨Z503,Z4783,Z503,Z503⟩,⟨(R u32 Z1621 32),(R Z5615 u100 100),(R u32 Z1621 32),(R u32 Z1621 32)⟩,⟨Z2667,Z6600,Z2667,Z2667⟩,⟨Z3557,Z7677,Z3557,Z3557⟩⟩,⟨⟨(R u15 Z735 15),(R Z4954 u76 76),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R Z1918 u102 102),Z5850,(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R u118 (R u104 Z2897 104) 118),Z6823,(R u118 (R u104 Z2897 104) 118),(R u118 (R u104 Z2897 104) 118)⟩,Z3764⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4184,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u86 Z1059 86),Z5175,(R u86 Z1059 86),(R u86 Z1059 86)⟩,⟨(R u108 Z2269 108),Z6122,(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨(R u63 Z3126 63),(R Z7084 u88 88),(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨(R u79 Z343 79),Z4668,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R u32 Z1399 32),Z5307,(R u32 Z1399 32),(R u32 Z1399 32)⟩,⟨(R u113 Z2527 113),(R Z6380 u88 88),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3323,Z7444,Z3323,Z3323⟩⟩,⟨⟨Z567,(R Z4839 u100 100),Z567,Z567⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5690,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R Z2699 u100 100),Z6721,(R Z2699 u100 100),(R Z2699 u100 100)⟩,⟨Z3616,Z7758,Z3616,Z3616⟩⟩,⟨⟨(R u79 Z755 79),(R Z5001 u76 76),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R u104 Z2007 104),Z5954,(R u104 Z2007 104),(R u104 Z2007 104)⟩,⟨Z2961,Z6857,Z2961,Z2961⟩,Z3832⟩⟩,⟨⟨⟨Z164,Z4340,Z164,Z164⟩,⟨(R u32 Z1187 32),(R Z5212 u100 100),(R u32 Z1187 32),(R u32 Z1187 32)⟩,⟨(R Z2342 u110 110),(R (R Z6178 u82 82) u88 88),(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨(R u46 Z3196 46),Z7125,(R u46 Z3196 46),(R u46 Z3196 46)⟩⟩,⟨⟨(R u104 Z386 104),Z4732,(R u104 Z386 104),(R u104 Z386 104)⟩,⟨(R Z1470 u31 31),Z5452,(R Z1470 u31 31),(R Z1470 u31 31)⟩,⟨(R u118 (R u113 Z2568 113) 118),Z6472,(R u118 (R u113 Z2568 113) 118),(R u118 (R u113 Z2568 113) 118)⟩,⟨Z3413,(R Z7525 u88 88),Z3413,Z3413⟩⟩,⟨⟨(R u79 Z647 79),Z4888,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1786,(R Z5771 u100 100),Z1786,Z1786⟩,⟨(R u118 (R u86 Z2788 86) 118),Z6747,(R u118 (R u86 Z2788 86) 118),(R u118 (R u86 Z2788 86) 118)⟩,Z3652⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R Z5052 u76 76),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z2095,Z5991,Z2095,Z2095⟩,⟨(R u90 Z3004 90),(R Z6906 u82 82),(R u90 Z3004 90),(R u90 Z3004 90)⟩,Z3880⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4036,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u83 (R Z966 u81 81) 83),Z5098,(R u83 (R Z966 u81 81) 83),(R u83 (R Z966 u81 81) 83)⟩,⟨(R u46 Z2143 46),Z6042,(R u46 Z2143 46),(R u46 Z2143 46)⟩,⟨(R u127 Z3063 127),Z6972,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u65 Z237 65),Z4488,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u90 Z1315 90),(R Z5270 u100 100),(R u90 Z1315 90),(R u90 Z1315 90)⟩,⟨(R u46 Z2364 46),(R Z6210 u82 82),(R u46 Z2364 46),(R u46 Z2364 46)⟩,⟨(R u127 Z3254 127),(R (R Z7214 u82 82) u88 88),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z455,Z4766,Z455,Z455⟩,⟨(R u86 Z1534 86),Z5501,(R u86 Z1534 86),(R u86 Z1534 86)⟩,⟨(R u113 (R u83 Z2636 83) 113),Z6560,(R u113 (R u83 Z2636 83) 113),(R u113 (R u83 Z2636 83) 113)⟩,⟨Z3495,Z7635,Z3495,Z3495⟩⟩,⟨⟨Z709,(R Z4924 u76 76),Z709,Z709⟩,⟨(R (R Z1844 u40 40) u44 44),Z5824,(R (R Z1844 u40 40) u44 44),(R (R Z1844 u40 40) u44 44)⟩,⟨Z2855,(R Z6797 u88 88),Z2855,Z2855⟩,Z3716⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4120 u76 76),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u83 Z1005 83),(R Z5150 u100 100),(R u83 Z1005 83),(R u83 Z1005 83)⟩,⟨(R Z2187 u110 110),Z6079,(R Z2187 u110 110),(R Z2187 u110 110)⟩,⟨Z3108,Z7026,Z3108,Z3108⟩⟩,⟨⟨(R Z295 u102 102),(R Z4588 u100 100),(R Z295 u102 102),(R Z295 u102 102)⟩,⟨Z1341,Z5295,Z1341,Z1341⟩,⟨(R (R Z2479 u40 40) u44 44),Z6347,(R (R Z2479 u40 40) u44 44),(R (R Z2479 u40 40) u44 44)⟩,⟨(R u63 (R u32 Z3273 32) 63),(R Z7256 u82 82),(R u63 (R u32 Z3273 32) 63),(R u63 (R u32 Z3273 32) 63)⟩⟩,⟨⟨Z512,Z4806,Z512,Z512⟩,⟨(R u32 (R Z1628 u31 31) 32),Z5637,(R u32 (R Z1628 u31 31) 32),(R u32 (R Z1628 u31 31) 32)⟩,⟨Z2672,Z6620,Z2672,Z2672⟩,⟨Z3572,Z7694,Z3572,Z3572⟩⟩,⟨⟨(R u79 Z742 79),(R Z4962 u76 76),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1923,Z5857,Z1923,Z1923⟩,⟨(R u49 Z2921 49),Z6830,(R u49 Z2921 49),(R u49 Z2921 49)⟩,Z3774⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4208,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u118 (R u86 Z1111 86) 118),Z5183,(R u118 (R u86 Z1111 86) 118),(R u118 (R u86 Z1111 86) 118)⟩,⟨(R u108 (R Z2289 u100 100) 108),Z6132,(R u108 (R Z2289 u100 100) 108),(R u108 (R Z2289 u100 100) 108)⟩,⟨(R u63 Z3139 63),(R Z7092 u88 88),(R u63 Z3139 63),(R u63 Z3139 63)⟩⟩,⟨⟨Z353,Z4684,Z353,Z353⟩,⟨(R u32 Z1411 32),Z5311,(R u32 Z1411 32),(R u32 Z1411 32)⟩,⟨(R u113 Z2532 113),(R Z6399 u88 88),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3352,(R Z7491 u88 88),Z3352,Z3352⟩⟩,⟨⟨Z586,(R Z4862 u100 100),Z586,Z586⟩,⟨(R u38 Z1730 38),Z5704,(R u38 Z1730 38),(R u38 Z1730 38)⟩,⟨(R Z2724 u54 54),Z6728,(R Z2724 u54 54),(R Z2724 u54 54)⟩,⟨Z3620,Z7784,Z3620,Z3620⟩⟩,⟨⟨(R u32 (R u15 Z761 15) 32),(R (R Z5019 u76 76) u100 100),(R u32 (R u15 Z761 15) 32),(R u32 (R u15 Z761 15) 32)⟩,⟨(R u104 Z2064 104),Z5959,(R u104 Z2064 104),(R u104 Z2064 104)⟩,⟨(R Z2987 u26 26),Z6873,(R Z2987 u26 26),(R Z2987 u26 26)⟩,Z3848⟩⟩,⟨⟨⟨(R Z188 u76 76),Z4356,(R Z188 u76 76),(R Z188 u76 76)⟩,⟨(R u32 Z1199 32),Z5219,(R u32 Z1199 32),(R u32 Z1199 32)⟩,⟨Z2347,(R Z6183 u82 82),Z2347,Z2347⟩,⟨(R u118 Z3214 118),Z7136,(R u118 Z3214 118),(R u118 Z3214 118)⟩⟩,⟨⟨(R u104 Z397 104),(R Z4738 u76 76),(R u104 Z397 104),(R u104 Z397 104)⟩,⟨Z1491,(R Z5468 u100 100),Z1491,Z1491⟩,⟨(R u118 (R u113 Z2573 113) 118),Z6494,(R u118 (R u113 Z2573 113) 118),(R u118 (R u113 Z2573 113) 118)⟩,⟨Z3432,(R Z7533 u88 88),Z3432,Z3432⟩⟩,⟨⟨(R u79 Z658 79),Z4898,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1791,(R Z5775 u100 100),Z1791,Z1791⟩,⟨(R u118 (R u86 Z2797 86) 118),(R Z6753 u82 82),(R u118 (R u86 Z2797 86) 118),(R u118 (R u86 Z2797 86) 118)⟩,Z3661⟩,⟨⟨(R (R Z886 u22 22) u26 26),(R Z5056 u76 76),(R (R Z886 u22 22) u26 26),(R (R Z886 u22 22) u26 26)⟩,⟨Z2108,Z5996,Z2108,Z2108⟩,⟨(R u90 Z3009 90),(R Z6914 u82 82),(R u90 Z3009 90),(R u90 Z3009 90)⟩,Z3886⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z4052 u76 76),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z981,(R Z5117 u100 100),Z981,Z981⟩,⟨(R u46 Z2153 46),Z6050,(R u46 Z2153 46),(R u46 Z2153 46)⟩,⟨Z3086,Z6979,Z3086,Z3086⟩⟩,⟨⟨Z247,Z4504,Z247,Z247⟩,⟨(R u90 Z1321 90),(R Z5274 u100 100),(R u90 Z1321 90),(R u90 Z1321 90)⟩,⟨(R u46 (R u38 Z2368 38) 46),(R Z6223 u82 82),(R u46 (R u38 Z2368 38) 46),(R u46 (R u38 Z2368 38) 46)⟩,⟨(R u127 Z3259 127),(R Z7229 u82 82),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R Z482 u26 26),(R Z4774 u100 100),(R Z482 u26 26),(R Z482 u26 26)⟩,⟨(R u90 (R u86 Z1544 86) 90),Z5506,(R u90 (R u86 Z1544 86) 90),(R u90 (R u86 Z1544 86) 90)⟩,⟨Z2655,Z6571,Z2655,Z2655⟩,⟨Z3521,Z7644,Z3521,Z3521⟩⟩,⟨⟨(R Z720 u110 110),(R Z4930 u76 76),(R Z720 u110 110),(R Z720 u110 110)⟩,⟨(R u38 Z1875 38),Z5831,(R u38 Z1875 38),(R u38 Z1875 38)⟩,⟨(R Z2881 u54 54),(R Z6805 u88 88),(R Z2881 u54 54),(R Z2881 u54 54)⟩,Z3747⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4144,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1043,(R Z5154 u100 100),Z1043,Z1043⟩,⟨(R Z2214 u44 44),Z6092,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R u108 Z3113 108),(R Z7042 u82 82),(R u108 Z3113 108),(R u108 Z3113 108)⟩⟩,⟨⟨(R u15 Z317 15),Z4636,(R u15 Z317 15),(R u15 Z317 15)⟩,⟨(R u83 Z1369 83),Z5299,(R u83 Z1369 83),(R u83 Z1369 83)⟩,⟨(R u49 Z2510 49),(R Z6363 u88 88),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u127 Z3293 127),(R Z7271 u82 82),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨(R u15 Z530 15),Z4810,(R u15 Z530 15),(R u15 Z530 15)⟩,⟨Z1659,Z5649,Z1659,Z1659⟩,⟨Z2682,Z6671,Z2682,Z2682⟩,⟨Z3589,Z7733,Z3589,Z3589⟩⟩,⟨⟨(R u79 Z746 79),(R (R Z4981 u76 76) u100 100),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u46 (R u38 Z1942 38) 46),Z5864,(R u46 (R u38 Z1942 38) 46),(R u46 (R u38 Z1942 38) 46)⟩,⟨(R u113 Z2943 113),Z6839,(R u113 Z2943 113),(R u113 Z2943 113)⟩,Z3800⟩⟩,⟨⟨⟨Z141,Z4232,Z141,Z141⟩,⟨Z1129,Z5187,Z1129,Z1129⟩,⟨(R u108 (R (R Z2293 u76 76) u100 100) 108),Z6139,(R u108 (R (R Z2293 u76 76) u100 100) 108),(R u108 (R (R Z2293 u76 76) u100 100) 108)⟩,⟨(R u127 Z3154 127),Z7109,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨Z370,Z4700,Z370,Z370⟩,⟨(R u90 Z1424 90),Z5439,(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨(R u113 (R Z2540 u81 81) 113),Z6416,(R u113 (R Z2540 u81 81) 113),(R u113 (R Z2540 u81 81) 113)⟩,⟨Z3370,(R Z7503 u88 88),Z3370,Z3370⟩⟩,⟨⟨(R Z590 u44 44),(R Z4866 u100 100),(R Z590 u44 44),(R Z590 u44 44)⟩,⟨(R (R Z1761 u100 100) u102 102),(R Z5762 u100 100),(R (R Z1761 u100 100) u102 102),(R (R Z1761 u100 100) u102 102)⟩,⟨(R u118 (R u113 Z2733 113) 118),Z6735,(R u118 (R u113 Z2733 113) 118),(R u118 (R u113 Z2733 113) 118)⟩,⟨Z3639,Z7816,Z3639,Z3639⟩⟩,⟨⟨(R u15 Z765 15),(R Z5039 u76 76),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R u104 (R (R Z2077 u100 100) u102 102) 104),(R Z5974 u88 88),(R u104 (R (R Z2077 u100 100) u102 102) 104),(R u104 (R (R Z2077 u100 100) u102 102) 104)⟩,⟨(R Z2991 u26 26),Z6889,(R Z2991 u26 26),(R Z2991 u26 26)⟩,Z3860⟩⟩,⟨⟨⟨(R (R Z193 u76 76) u100 100),Z4424,(R (R Z193 u76 76) u100 100),(R (R Z193 u76 76) u100 100)⟩,⟨(R Z1205 u22 22),Z5240,(R Z1205 u22 22),(R Z1205 u22 22)⟩,⟨(R u46 Z2352 46),(R Z6188 u82 82),(R u46 Z2352 46),(R u46 Z2352 46)⟩,⟨(R u63 Z3233 63),Z7151,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u1 Z414 1),(R Z4748 u76 76),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1495,(R Z5472 u100 100),Z1495,Z1495⟩,⟨(R u49 Z2596 49),Z6522,(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3439,(R Z7543 u88 88),Z3439,Z3439⟩⟩,⟨⟨Z671,Z4903,Z671,Z671⟩,⟨(R Z1812 u100 100),(R Z5783 u100 100),(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R u63 Z2815 63),(R Z6758 u82 82),(R u63 Z2815 63),(R u63 Z2815 63)⟩,Z3674⟩,⟨⟨(R u83 Z948 83),Z5065,(R u83 Z948 83),(R u83 Z948 83)⟩,⟨Z2113,Z6006,Z2113,Z2113⟩,⟨(R u63 Z3024 63),Z6943,(R u63 Z3024 63),(R u63 Z3024 63)⟩,Z3962⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32606 ok32606)
