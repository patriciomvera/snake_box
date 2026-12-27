import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H4_R1_H3_R1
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
private def s19868 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 1080962874132037656) (lf 155653) (lf 155653)) (node (lf 11745419407) (lf 1044909887320260616) (lf 11745419407) (lf 11745419407)) (node (lf 1876131) (lf 891806191956049962) (lf 1876131) (lf 1876131)) (lf 3391803)) (node (node (lf 5033287691) (lf 7527091336166825705524) (lf 5033287691) (lf 5033287691)) (node (lf 135801968418967) (lf 108856349065228) (lf 135801968418967) (lf 135801968418967)) (node (lf 1126030764498567338) (lf 1044943972181180486) (lf 1126030764498567338) (lf 1126030764498567338)) (lf 3408241)) (node (node (lf 1677910035) (lf 981897974504931406) (lf 1677910035) (lf 1677910035)) (node (lf 1728707) (lf 127550328897548) (lf 1728707) (lf 1728707)) (lf 16577781943) (lf 85766739091484)) (node (node (lf 2214830105) (lf 12818677796) (lf 2214830105) (lf 2214830105)) (node (lf 13893198023) (lf 103366038798372) (lf 13893198023) (lf 13893198023)) (lf 3260675) (lf 810727101253746704))) (node (node (node (lf 1335435) (lf 138546787188760) (lf 1335435) (lf 1335435)) (node (lf 100617462112403) (lf 7305739390291907379208) (lf 100617462112403) (lf 100617462112403)) (node (lf 7852630117) (lf 9003056040948131495986) (lf 7852630117) (lf 7852630117)) (lf 3162439)) (node (node (lf 81000833945388945089052676) (lf 8855419039062914973748) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 8120639513) (lf 828755793682972684) (lf 8120639513) (lf 8120639513)) (lf 7449731119) (lf 3187075)) (node (node (lf 10330428900450345598996) (lf 105013292728332) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 98531217821732469624815622) (lf 81371108507668) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 16980599019) (lf 1080971125033140276)) (node (node (lf 10846928735012479320070) (lf 12819333228) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 12470404365078690807826) (lf 101162317971492) (lf 12470404365078690807826) (lf 12470404365078690807826)) (lf 3440913) (lf 783705504831881232))) (node (node (node (lf 13221568645) (lf 810733699665920028) (lf 13221568645) (lf 13221568645)) (node (lf 64324987412501) (lf 9002902895471056437256) (lf 64324987412501) (lf 64324987412501)) (node (lf 6912794663) (lf 945857084065988664) (lf 6912794663) (lf 6912794663)) (lf 3539279)) (node (node (lf 1224996691971784712) (lf 102260353335354) (lf 1224996691971784712) (lf 1224996691971784712)) (node (lf 138001394393243) (lf 909828284765110284) (lf 138001394393243) (lf 138001394393243)) (lf 1974505) (lf 79169669324816)) (node (node (lf 8043618171440365453450) (lf 6376095756) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 99739700883462732043010058) (lf 1098981673104474132) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 14020102025498824900700) (lf 138546787188771)) (node (node (lf 1908921) (lf 1099005865245966440) (lf 1908921) (lf 1908921)) (node (lf 12618104422856248573974) (lf 1098987168514752548) (lf 12618104422856248573974) (lf 12618104422856248573974)) (lf 3359007) (lf 79170609152016))) (node (node (node (lf 13355901063) (lf 810743595270570030) (lf 13355901063) (lf 13355901063)) (node (lf 1098981675520925874) (lf 765693303332175884) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 66528037642313) (lf 891820484533469252) (lf 66528037642313) (lf 66528037642313)) (lf 3318163)) (node (node (lf 14161436819) (lf 1135020364117164104) (lf 14161436819) (lf 14161436819)) (node (lf 138551150149788) (lf 107759387836428) (lf 138551150149788) (lf 138551150149788)) (lf 68727597867061) (lf 10939334680)) (node (node (lf 270351) (lf 81371108990996) (lf 270351) (lf 270351)) (node (lf 59929625469003) (lf 945847186716147748) (lf 59929625469003) (lf 59929625469003)) (lf 2056431) (lf 113262784872526)) (node (node (lf 7315218469) (lf 1098953083653816328) (lf 7315218469) (lf 7315218469)) (node (lf 1567320846287716428) (lf 846770199574429734) (lf 1567320846287716428) (lf 1567320846287716428)) (lf 3162411) (lf 1134986279256768528)))) (node (node (node (node (lf 286739) (lf 918834384642424856) (lf 286739) (lf 286739)) (node (lf 8781505959233624260750) (lf 846770197561163784) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1892515) (lf 1098971775352274986) (lf 1892515) (lf 1892515)) (lf 3408193)) (node (node (lf 13624270987) (lf 927840484519903284) (lf 13624270987) (lf 13624270987)) (node (lf 9076653869361651925142) (lf 127550328438796) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 68727060930637) (lf 945866978596896842) (lf 68727060930637) (lf 68727060930637)) (lf 3506545)) (node (node (lf 5838659603) (lf 1135020364117508174) (lf 5838659603) (lf 5838659603)) (node (lf 11953940559313576148996) (lf 1099005860212703244) (lf 11953940559313576148996) (lf 11953940559313576148996)) (lf 66528306077753) (lf 878300895061114926)) (node (node (lf 270361) (lf 105014501408806) (lf 270361) (lf 270361)) (node (lf 1071970524325265550) (lf 945853783786012708) (lf 1071970524325265550) (lf 1071970524325265550)) (lf 3326211) (lf 918813493921251344))) (node (node (node (lf 1089541) (lf 112158239719448) (lf 1089541) (lf 1089541)) (node (lf 133602945163411) (lf 882808890184990728) (lf 133602945163411) (lf 133602945163411)) (node (lf 7852564517) (lf 1098981675520393272) (lf 7852564517) (lf 7852564517)) (lf 3342663)) (node (node (lf 3154255887) (lf 1135006070466347060) (lf 3154255887) (lf 3154255887)) (node (lf 32439015923739) (lf 909820588183601164) (lf 32439015923739) (lf 32439015923739)) (lf 16040943791) (lf 3473789)) (node (node (lf 6107144219) (lf 105014500835340) (lf 6107144219) (lf 6107144219)) (node (lf 1035941177349128326) (lf 6567806583544469602324) (lf 1035941177349128326) (lf 1035941177349128326)) (lf 16846250203) (lf 112155286896675)) (node (node (lf 11745419399) (lf 107759388057668) (lf 11745419399) (lf 11745419399)) (node (lf 1728709) (lf 115461338054692) (lf 1728709) (lf 1728709)) (lf 3195157) (lf 810727102596153360))) (node (node (node (lf 1006706695) (lf 819740902141902876) (lf 1006706695) (lf 1006706695)) (node (lf 64324987297813) (lf 945830694713180168) (lf 64324987297813) (lf 64324987297813)) (node (lf 15638257831) (lf 1098979471933669432) (lf 15638257831) (lf 15638257831)) (lf 3342675)) (node (node (lf 1204243) (lf 981886981401952314) (lf 1204243) (lf 1204243)) (node (lf 7010609527555859234970) (lf 101162317971468) (lf 7010609527555859234970) (lf 7010609527555859234970)) (lf 7718199347) (lf 927831143100301328)) (node (node (lf 51129505521685) (lf 134153237331980) (lf 51129505521685) (lf 51129505521685)) (node (lf 120410416455883) (lf 909808495837659156) (lf 120410416455883) (lf 120410416455883)) (lf 139105000128700) (lf 927853684363739212)) (node (node (lf 3959808043) (lf 74769206706184) (lf 3959808043) (lf 3959808043)) (node (lf 104576584825608357357895706) (lf 111057922768932) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 3522847) (lf 1134986279256653840))) (node (node (node (lf 13745036271623) (lf 837765193034842158) (lf 13745036271623) (lf 13745036271623)) (node (lf 1499191) (lf 909808493555515404) (lf 1499191) (lf 1499191)) (node (lf 13282196226605860044872) (lf 8560199085085080240196) (lf 13282196226605860044872) (lf 13282196226605860044872)) (lf 3228003)) (node (node (lf 10182728842672787832836) (lf 131949449314376) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 21475295264) (lf 1044943972181000204) (lf 21475295264) (lf 21475295264)) (lf 13724936103172250566708) (lf 112163272884248)) (node (node (lf 778267) (lf 105015306240036) (lf 778267) (lf 778267)) (node (lf 51132458639373) (lf 1098969576328445988) (lf 51132458639373) (lf 51132458639373)) (lf 137455464202430) (lf 131954482479190)) (node (node (lf 1351139264657915916) (lf 666607517815701512) (lf 1351139264657915916) (lf 1351139264657915916)) (node (lf 778327) (lf 891803992932794406) (lf 778327) (lf 778327)) (lf 3359023) (lf 1134986279257047056)))) (node (node (node (node (lf 1204357) (lf 1135007169977434136) (lf 1204357) (lf 1204357)) (node (lf 16107552912) (lf 765686710691774472) (lf 16107552912) (lf 16107552912)) (node (lf 1990851) (lf 1098981675117740082) (lf 1990851) (lf 1990851)) (lf 3522881)) (node (node (lf 909820593553129611) (lf 7600977391653600460852) (lf 909820593553129611) (lf 909820593553129611)) (node (lf 3825655861) (lf 828753594659684364) (lf 3825655861) (lf 3825655861)) (node (lf 110016824881924623630630988) (lf 1098989367538319434) (lf 110016824881924623630630988) (lf 110016824881924623630630988)) (lf 3309941)) (node (node (lf 100065692762246) (lf 12818571276) (lf 100065692762246) (lf 100065692762246)) (node (lf 125907840311429) (lf 828743699055018004) (lf 125907840311429) (lf 125907840311429)) (lf 2056315) (lf 98960878764067)) (node (node (lf 319523) (lf 105015306715186) (lf 319523) (lf 319523)) (node (lf 1974479) (lf 1098976173398310948) (lf 1974479) (lf 1974479)) (lf 3260681) (lf 1080943082922508304))) (node (node (node (lf 4630585349) (lf 113257751363608) (lf 4630585349) (lf 4630585349)) (node (lf 8929061900174174208146) (lf 7453367386077380771848) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 16443547845) (lf 8560172056890246201400) (lf 16443547845) (lf 16443547845)) (lf 3260747)) (node (node (lf 11745222795) (lf 8855355989767643299894) (lf 11745222795) (lf 11745222795)) (node (lf 1414197357163462698) (lf 828760191729549324) (lf 1414197357163462698) (lf 1414197357163462698)) (lf 8855513644349823500462) (lf 3383707)) (node (node (lf 10537361555) (lf 12819333132) (lf 10537361555) (lf 10537361555)) (node (lf 57729259986953) (lf 846774596413046804) (lf 57729259986953) (lf 57729259986953)) (lf 2072701) (lf 113254932742179)) (node (node (lf 127005875364007) (lf 111057050501194) (lf 127005875364007) (lf 127005875364007)) (node (lf 16443400341) (lf 134153036005412) (lf 16443400341) (lf 16443400341)) (lf 3326229) (lf 819734301850910736))) (node (node (node (lf 4765048839) (lf 1080949679992668188) (lf 4765048839) (lf 4765048839)) (node (lf 103915996995733) (lf 1044909887320719368) (lf 103915996995733) (lf 103915996995733)) (node (lf 16577781927) (lf 107764756873284) (lf 16577781927) (lf 16577781927)) (lf 3490135)) (node (node (lf 5570453523) (lf 112155958018120) (lf 5570453523) (lf 5570453523)) (node (lf 103916399665309) (lf 12617220108) (lf 103916399665309) (lf 103916399665309)) (lf 16577880275) (lf 1080971122617221136)) (node (node (lf 103914386186389) (lf 747678908379611156) (lf 103914386186389) (lf 103914386186389)) (node (lf 8043708269824413548682) (lf 1044916484659019796) (lf 8043708269824413548682) (lf 8043708269824413548682)) (lf 1056879) (lf 1080976071694614604)) (node (node (lf 102816082649227) (lf 103363219914760) (lf 102816082649227) (lf 102816082649227)) (node (lf 120410617757850) (lf 115455969345572) (lf 120410617757850) (lf 120410617757850)) (lf 3260709) (lf 918813496874467344))) (node (node (node (lf 9739988966106397196292) (lf 95665565270062) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 11437512781245968695318) (lf 81371108376588) (lf 11437512781245968695318) (lf 11437512781245968695318)) (node (lf 7315742795) (lf 1044942872938086468) (lf 7315742795) (lf 7315742795)) (lf 3178857)) (node (node (lf 10182836931263069331460) (lf 8855365009061525962828) (lf 10182836931263069331460) (lf 10182836931263069331460)) (node (lf 175930450837536) (lf 111056849027084) (lf 175930450837536) (lf 175930450837536)) (lf 16443547829) (lf 13086933016)) (node (node (lf 10551960966120767406094) (lf 107758515421220) (lf 10551960966120767406094) (lf 10551960966120767406094)) (node (lf 12249124496039062568972) (lf 882798990016725028) (lf 12249124496039062568972) (lf 12249124496039062568972)) (lf 8658034801) (lf 119859854639194)) (node (node (lf 25841409253391) (lf 801715503818375176) (lf 25841409253391) (lf 25841409253391)) (node (lf 942181) (lf 846777896424374314) (lf 942181) (lf 942181)) (lf 3162419) (lf 918820090991050776)))) (node (node (node (node (lf 1204359) (lf 113254932742168) (lf 1204359) (lf 1204359)) (node (lf 92487031319406406334308386) (lf 8560090965708674318344) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 7315726437) (lf 8560181060790966075442) (lf 7315726437) (lf 7315726437)) (lf 3227973)) (node (node (lf 42333143965709) (lf 9298077846437966217268) (lf 42333143965709) (lf 42333143965709)) (node (lf 66524279136281) (lf 945847186716147724) (lf 66524279136281) (lf 66524279136281)) (node (lf 7584211023) (lf 1098993765584830546) (lf 7584211023) (lf 7584211023)) (lf 3424633)) (node (node (lf 18143619751945) (lf 666607518017028104) (lf 18143619751945) (lf 18143619751945)) (node (lf 47834058006599) (lf 909808493555646484) (lf 47834058006599) (lf 47834058006599)) (lf 8389615675) (lf 918841538447507508)) (node (node (lf 1400995) (lf 1098983324787834936) (lf 1400995) (lf 1400995)) (node (lf 1974417) (lf 909828284765110308) (lf 1974417) (lf 1974417)) (lf 3293453) (lf 702640711539064848))) (node (node (node (lf 2483200005) (lf 131949449314328) (lf 2483200005) (lf 2483200005)) (node (lf 31339638579221) (lf 7453376393276635529224) (lf 31339638579221) (lf 31339638579221)) (node (lf 7986815079) (lf 8560181064089500958776) (lf 7986815079) (lf 7986815079)) (lf 3490125)) (node (node (lf 1187857) (lf 1080963974181027894) (lf 1187857) (lf 1187857)) (node (lf 103916399648923) (lf 1098976173398310924) (lf 103916399648923) (lf 103916399648923)) (lf 1657395039200723052) (lf 89619861536784)) (node (node (lf 12550627475) (lf 111063492804620) (lf 12550627475) (lf 12550627475)) (node (lf 50033081294923) (lf 801722104780570644) (lf 50033081294923) (lf 50033081294923)) (lf 68727329366109) (lf 131948912115747)) (node (node (lf 1368201) (lf 115455969452114) (lf 1368201) (lf 1368201)) (node (lf 16443285653) (lf 107759387836452) (lf 16443285653) (lf 16443285653)) (lf 3490073) (lf 837748700360425488))) (node (node (node (lf 13355786375) (lf 1080949679992782876) (lf 13355786375) (lf 13355786375)) (node (lf 134702859493557) (lf 9003056017858387312648) (lf 134702859493557) (lf 134702859493557)) (node (lf 66528037642343) (lf 12617351260) (lf 66528037642343) (lf 66528037642343)) (lf 3244381)) (node (node (lf 12013723795) (lf 1135019264605519944) (lf 12013723795) (lf 12013723795)) (node (lf 103916332548252) (lf 891820483057057804) (lf 103916332548252) (lf 103916332548252)) (lf 16309182643) (lf 1134986279256612880)) (node (node (lf 12617752730) (lf 909808494965243924) (lf 12617752730) (lf 12617752730)) (node (lf 1679437) (lf 828753594659684388) (lf 1679437) (lf 1679437)) (lf 974959) (lf 1135019269370642508)) (node (node (lf 1053937981793255562) (lf 945830694041518088) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 68725718605901) (lf 134148203970596) (lf 68725718605901) (lf 68725718605901)) (lf 3211559) (lf 927820696129224720))) (node (node (node (lf 79174032212100) (lf 8855355985369596788782) (lf 79174032212100) (lf 79174032212100)) (node (lf 135802102669491) (lf 97859890610188) (lf 135802102669491) (lf 135802102669491)) (node (lf 16040943787) (lf 8560199086184591867974) (lf 16040943787) (lf 16040943787)) (lf 3178861)) (node (node (lf 12147990677) (lf 1135019264605601868) (lf 12147990677) (lf 12147990677)) (node (lf 680003) (lf 115454895603724) (lf 680003) (lf 680003)) (lf 8121147479) (lf 131954482479128)) (node (node (lf 1237135) (lf 115461539381284) (lf 1237135) (lf 1237135)) (node (lf 61028197556295) (lf 93464662720548) (lf 61028197556295) (lf 61028197556295)) (lf 3187075) (lf 1135039060579942512)) (node (node (lf 1360147563759845390) (lf 891787497707962376) (lf 1360147563759845390) (lf 1360147563759845390)) (node (lf 1892581) (lf 7305793452179133595690) (lf 1892581) (lf 1892581)) (lf 3326259) (lf 918829986595848216))))) (node (node (node (node (node (lf 90119) (lf 98964099989528) (lf 90119) (lf 90119)) (node (lf 16040452263) (lf 74774038741000) (lf 16040452263) (lf 16040452263)) (node (lf 1925351) (lf 945849387484594218) (lf 1925351) (lf 1925351)) (lf 3473723)) (node (node (lf 2885902347) (lf 819754096281436212) (lf 2885902347) (lf 2885902347)) (node (lf 135801968320663) (lf 111055640756236) (lf 135801968320663) (lf 135801968320663)) (node (lf 68727060930667) (lf 108858899660870) (lf 68727060930667) (lf 68727060930667)) (lf 3441009)) (node (node (lf 1677910023) (lf 1080977167783477326) (lf 1677910023) (lf 1677910023)) (node (lf 1613893) (lf 7248510988) (lf 1613893) (lf 1613893)) (lf 135805928259766) (lf 89620667236380)) (node (node (lf 2214830097) (lf 7248535588) (lf 2214830097) (lf 2214830097)) (node (lf 16040714443) (lf 882803388063301668) (lf 16040714443) (lf 16040714443)) (lf 3285391) (lf 819734300642705424))) (node (node (node (lf 1597579) (lf 927853678659469336) (lf 1597579) (lf 1597579)) (node (lf 133602945179827) (lf 828737104401334280) (lf 133602945179827) (lf 133602945179827)) (node (lf 7315693637) (lf 1098976173398786098) (lf 7315693637) (lf 7315693637)) (lf 3211591)) (node (node (lf 1171471) (lf 981883682867068980) (lf 1171471) (lf 1171471)) (node (lf 12416639157) (lf 103365501861900) (lf 12416639157) (lf 12416639157)) (lf 16175194347) (lf 3219847)) (node (node (lf 10330428900450345598984) (lf 81370235961356) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 98531217821735768159698950) (lf 1098959680723779604) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 16980599003) (lf 100066497577014)) (node (node (lf 10847144907794593103878) (lf 134153237921908) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 12470512451469747699730) (lf 1098979471933243428) (lf 12470512451469747699730) (lf 12470512451469747699730)) (lf 3457297) (lf 7527055287578597376016))) (node (node (node (lf 13221666949) (lf 810733700605444124) (lf 13221666949) (lf 13221666949)) (node (lf 31339638464533) (lf 909801897694150664) (lf 31339638464533) (lf 31339638464533)) (node (lf 16040927463) (lf 1044936275599786040) (lf 16040927463) (lf 16040927463)) (lf 3162451)) (node (node (lf 1224996691971768328) (lf 102262635036730) (lf 1224996691971768328) (lf 1224996691971768328)) (node (lf 102816351084699) (lf 945857082320945164) (lf 102816351084699) (lf 102816351084699)) (lf 1990771) (lf 89619861930000)) (node (node (lf 1286173) (lf 127556167467020) (lf 1286173) (lf 1286173)) (node (lf 99740291179273090748661770) (lf 9002893894868871446548) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 139105067245757) (lf 138549404860488)) (node (node (lf 1908873) (lf 134153237332076) (lf 1908873) (lf 1908873)) (node (lf 1794139) (lf 945866977925742628) (lf 1794139) (lf 1794139)) (lf 3408159) (lf 981863889644355600))) (node (node (node (lf 13356032135) (lf 7527082325669036064814) (lf 13356032135) (lf 13356032135)) (node (lf 1098979476296319124) (lf 801722100888010764) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 13282196226605860044900) (lf 891820485607211076) (lf 13282196226605860044900) (lf 13282196226605860044900)) (lf 3514795)) (node (node (lf 1220629) (lf 131948912230472) (lf 1220629) (lf 1220629)) (node (lf 1564859) (lf 909835981346619404) (lf 1564859) (lf 1564859)) (lf 13724936103172250681396) (lf 4832387096)) (node (node (lf 778273) (lf 1098983322371915796) (lf 778273) (lf 778273)) (node (lf 51132458688525) (lf 91265639432228) (lf 51132458688525) (lf 51132458688525)) (lf 2056383) (lf 1135020368882270286)) (node (node (lf 7315218445) (lf 666607514057605128) (lf 7315218445) (lf 7315218445)) (node (lf 1567303803656044572) (lf 765703203366191142) (lf 1567303803656044572) (lf 1567303803656044572)) (lf 3326251) (lf 9298140877041540218896)))) (node (node (node (node (lf 77978150488493595035746308) (lf 927841584031383576) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1433745) (lf 7231889363602151653384) (lf 1433745) (lf 1433745)) (node (lf 1990891) (lf 846777896961245234) (lf 1990891) (lf 1990891)) (lf 3440961)) (node (node (lf 11476885643) (lf 1080962874132201524) (lf 11476885643) (lf 11476885643)) (node (lf 9076653869361651826838) (lf 7248052236) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 8389533805) (lf 945866979670638666) (lf 8389533805) (lf 8389533805)) (lf 3539313)) (node (node (lf 5838921751) (lf 1080983764853276758) (lf 5838921751) (lf 5838921751)) (node (lf 11953940561512599404548) (lf 134148204101644) (lf 11953940561512599404548) (lf 11953940561512599404548)) (lf 13872528070710259515496) (lf 95668450951214)) (node (node (lf 270353) (lf 105014769844266) (lf 270353) (lf 270353)) (node (lf 1695949) (lf 97862709297188) (lf 1695949) (lf 1695949)) (lf 3350935) (lf 927820693310210064))) (node (node (node (lf 872488965) (lf 1135019264605519896) (lf 872488965) (lf 872488965)) (node (lf 6863008549520194945170) (lf 891816089439748104) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 6778560549) (lf 7305793459875714990136) (lf 6778560549) (lf 6778560549)) (lf 3375433)) (node (node (lf 5301739535) (lf 100061330079798) (lf 5301739535) (lf 5301739535)) (node (lf 67623924949035) (lf 93464662720524) (lf 67623924949035) (lf 67623924949035)) (lf 16040911055) (lf 3506557)) (node (node (lf 3959644179) (lf 105014769303564) (lf 3959644179) (lf 3959644179)) (node (lf 126457193447558) (lf 765693307761541140) (lf 126457193447558) (lf 126457193447558)) (lf 16846250171) (lf 112161125400648)) (node (node (lf 15503581351) (lf 108864469827654) (lf 15503581351) (lf 15503581351)) (node (lf 2007251) (lf 12617220132) (lf 2007251) (lf 2007251)) (lf 3227925) (lf 7527082309176361648144))) (node (node (node (lf 1543577607) (lf 918820090991411228) (lf 1543577607) (lf 1543577607)) (node (lf 103916265447603) (lf 8560235080896750436360) (lf 103916265447603) (lf 103916265447603)) (node (lf 16040911047) (lf 891820490975920196) (lf 16040911047) (lf 16040911047)) (lf 3359063)) (node (node (lf 3422724115) (lf 1080966173204283450) (lf 3422724115) (lf 3422724115)) (node (lf 9224227824150620029098) (lf 1098979471933243404) (lf 9224227824150620029098) (lf 9224227824150620029098)) (lf 16577896691) (lf 107212048089104)) (node (node (lf 51129237020685) (lf 134148203995148) (lf 51129237020685) (lf 51129237020685)) (node (lf 129206509478091) (lf 945837292856688660) (lf 129206509478091) (lf 129206509478091)) (lf 16980590780) (lf 112163272966220)) (node (node (lf 32438747488267) (lf 747672307484426248) (lf 32438747488267) (lf 32438747488267)) (node (lf 138003407855819) (lf 1098989367538040868) (lf 138003407855819) (lf 138003407855819)) (lf 3178789) (lf 7600977371862391160848))) (node (node (node (lf 40133315338247) (lf 918829986596061230) (lf 40133315338247) (lf 40133315338247)) (node (lf 31339772796967) (lf 945837291111350284) (lf 31339772796967) (lf 31339772796967)) (node (lf 13282196226605860028488) (lf 909834884116725828) (lf 13282196226605860028488) (lf 13282196226605860028488)) (lf 3260771)) (node (node (lf 10182836931263069331474) (lf 1135039055815114824) (lf 10182836931263069331474) (lf 10182836931263069331474)) (node (lf 21475885112) (lf 108858899480588) (lf 21475885112) (lf 21475885112)) (lf 16980549875) (lf 113260637044760)) (node (node (lf 188431) (lf 105015708942372) (lf 188431) (lf 188431)) (node (lf 59928551661581) (lf 801734195516096548) (lf 59928551661581) (lf 59928551661581)) (lf 8658067577) (lf 13087211606)) (node (node (lf 164933992267788) (lf 666607518889443336) (lf 164933992267788) (lf 164933992267788)) (node (lf 778319) (lf 91266713616422) (lf 778319) (lf 778319)) (lf 3408175) (lf 810733698323546136)))) (node (node (node (node (lf 1335429) (lf 102259413696536) (lf 1335429) (lf 1335429)) (node (lf 1466419) (lf 7231925392399170682888) (lf 1466419) (lf 1466419)) (node (lf 1990819) (lf 7305793456577180106802) (lf 1990819) (lf 1990819)) (lf 3547567)) (node (node (lf 1140957195) (lf 918833285802065972) (lf 1140957195) (lf 1140957195)) (node (lf 66524279136309) (lf 103365233393676) (lf 66524279136309) (lf 66524279136309)) (node (lf 1957999) (lf 1044950569250947154) (lf 1957999) (lf 1957999)) (lf 3342709)) (node (node (lf 13745439023113) (lf 108864469721158) (lf 13745439023113) (lf 13745439023113)) (node (lf 15369543813) (lf 103364025417748) (lf 15369543813) (lf 15369543813)) (lf 8389615731) (lf 98966985834548)) (node (node (lf 352291) (lf 1098983324385181746) (lf 352291) (lf 352291)) (node (lf 1695889) (lf 103366441500708) (lf 1695889) (lf 1695889)) (lf 3293449) (lf 79172890460176))) (node (node (node (lf 1409392645) (lf 131948912230424) (lf 1409392645) (lf 1409392645)) (node (lf 8929061901273685835922) (lf 882780299929878536) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 134155989721284) (lf 882806689282687032) (lf 134155989721284) (lf 134155989721284)) (lf 3293515)) (node (node (lf 11745222791) (lf 918834387595395126) (lf 11745222791) (lf 11745222791)) (node (lf 1414197357163462682) (lf 882803388063301644) (lf 1414197357163462682) (lf 1414197357163462682)) (lf 1974385) (lf 3506559)) (node (node (lf 10537361547) (lf 107764957872140) (lf 10537361547) (lf 10537361547)) (node (lf 57729259970569) (lf 7231925398996240449556) (lf 57729259970569) (lf 57729259970569)) (lf 68727732084845) (lf 113260637044808)) (node (node (lf 127005338427527) (lf 111063493083210) (lf 127005338427527) (lf 127005338427527)) (node (lf 2007237) (lf 891820483057057828) (lf 2007237) (lf 2007237)) (lf 3375385) (lf 8855256889685120040976))) (node (node (node (lf 9597689991) (lf 1134992876326420508) (lf 9597689991) (lf 9597689991)) (node (lf 134702859460787) (lf 74774039199752) (lf 134702859460787) (lf 134702859460787)) (node (lf 15503777959) (lf 1098986073835339844) (lf 15503777959) (lf 15503777959)) (lf 3359067)) (node (node (lf 10134659219) (lf 981896874993221704) (lf 10134659219) (lf 10134659219)) (node (lf 139100906021045) (lf 127555966140428) (lf 139100906021045) (lf 139100906021045)) (lf 16577880243) (lf 89619862323216)) (node (node (lf 103364630364308) (lf 860285395295158292) (lf 103364630364308) (lf 103364630364308)) (node (lf 8634004080183119200394) (lf 9003056024455457079316) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 1007735) (lf 112161125761100)) (node (node (lf 129205167055019) (lf 882780298318807048) (lf 129205167055019) (lf 129205167055019)) (node (lf 137453652033690) (lf 1098993765584617508) (lf 137453652033690) (lf 137453652033690)) (lf 3309861) (lf 9298077826646756917264))) (node (node (node (lf 9740205138888510980100) (lf 1135002771931070510) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 11437512781245968597014) (lf 1098959680723648524) (lf 11437512781245968597014) (lf 11437512781245968597014)) (node (lf 7315742763) (lf 9003056050843736145988) (lf 7315742763) (lf 7315742763)) (lf 3211625)) (node (node (lf 10537312403) (lf 927853681478058060) (lf 10537312403) (lf 10537312403)) (node (lf 565315) (lf 1044946171204288524) (lf 565315) (lf 565315)) (lf 1135041812513980596) (lf 119859854393368)) (node (node (lf 1269911) (lf 108864469516324) (lf 1269911) (lf 1269911)) (node (lf 13758980293) (lf 891806189405683748) (lf 13758980293) (lf 13758980293)) (lf 1056889) (lf 131952335061104)) (node (node (lf 61026049810471) (lf 828737101985251336) (lf 61026049810471) (lf 61026049810471)) (node (lf 942183) (lf 828755797172748330) (lf 942183) (lf 942183)) (lf 3195187) (lf 1080949679992307736)))) (node (node (node (node (lf 1335431) (lf 5771952152) (lf 1335431) (lf 1335431)) (node (lf 92487031301390908245950482) (lf 801715507710803976) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 7852597349) (lf 9002902918560800620594) (lf 7852597349) (lf 7852597349)) (lf 3260741)) (node (node (lf 5167521805) (lf 8855364995867386429492) (lf 5167521805) (lf 5167521805)) (node (lf 3825639449) (lf 1044926379994693644) (lf 3825639449) (lf 3825639449)) (node (lf 7584210991) (lf 127550597431388) (lf 7584210991) (lf 7584210991)) (lf 3449251)) (node (node (lf 31337759285257) (lf 105012487553032) (lf 31337759285257) (lf 31337759285257)) (node (lf 98531217821735768226848834) (lf 945837291111481364) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (lf 8255266875) (lf 927848737702264884)) (node (node (lf 1466531) (lf 115461540249682) (lf 1466531) (lf 1466531)) (node (lf 131955221430416) (lf 945857082320945188) (lf 131955221430416) (lf 131955221430416)) (lf 3326221) (lf 7600761199080276983824))) (node (node (node (lf 4630683653) (lf 1135039055815114776) (lf 4630683653) (lf 4630683653)) (node (lf 64325255864371) (lf 7748524298456525225992) (lf 64325255864371) (lf 64325255864371)) (node (lf 7047274567) (lf 891813888537444408) (lf 7047274567) (lf 7047274567)) (lf 3359055)) (node (node (lf 9346855575561) (lf 1135007169977974838) (lf 9346855575561) (lf 9346855575561)) (node (lf 138001394393267) (lf 103366441500684) (lf 138001394393267) (lf 138001394393267)) (lf 1657395039200723048) (lf 734172510832263184)) (node (node (lf 12550627467) (lf 115461539381260) (lf 12550627467) (lf 12550627467)) (node (lf 58829174317131) (lf 846777894947979284) (lf 58829174317131) (lf 58829174317131)) (lf 14020102025499227619436) (lf 131952334995528)) (node (node (lf 1908903) (lf 12818677852) (lf 1908903) (lf 1908903)) (node (lf 134154513055892) (lf 1098986069003108388) (lf 134154513055892) (lf 134154513055892)) (lf 3244315) (lf 9297996761853464100880))) (node (node (node (lf 11208351879) (lf 1134992876326535196) (lf 11208351879) (lf 11208351879)) (node (lf 134702591025301) (lf 1098953083654602760) (lf 134702591025301) (lf 134702591025301)) (node (lf 66527500755017) (lf 127555966173288) (lf 66527500755017) (lf 66527500755017)) (lf 3277149)) (node (node (lf 14161207443) (lf 113255469662280) (lf 14161207443) (lf 14161207443)) (node (lf 138551150198964) (lf 909834881834975244) (lf 138551150198964) (lf 138551150198964)) (lf 2007157) (lf 1135014318145765392)) (node (node (lf 12617752724) (lf 105013293318164) (lf 12617752724) (lf 12617752724)) (node (lf 51132458688581) (lf 103365233393700) (lf 51132458688581) (lf 51132458688581)) (lf 909407) (lf 113262784593998)) (node (node (lf 1053944578863022218) (lf 74772964802568) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 51133398229021) (lf 127550597431332) (lf 51133398229021) (lf 51133398229021)) (lf 3260711) (lf 9298086833846011674640))) (node (node (node (lf 1138699) (lf 918829989548884014) (lf 1138699) (lf 1138699)) (node (lf 135802102669463) (lf 101158828146700) (lf 135802102669463) (lf 135802102669463)) (node (lf 16846250187) (lf 909835983628353606) (lf 16846250187) (lf 16846250187)) (lf 3244397)) (node (node (lf 12147925125) (lf 1080976068808933452) (lf 12147925125) (lf 12147925125)) (node (lf 1614019) (lf 1044950569250865164) (lf 1614019) (lf 1614019)) (lf 8121147447) (lf 13087211544)) (node (node (lf 1564823) (lf 12818546724) (lf 1564823) (lf 1564823)) (node (lf 12322848423038629232654) (lf 1044928579017981988) (lf 12322848423038629232654) (lf 12322848423038629232654)) (lf 3195139) (lf 138551552344184)) (node (node (lf 11745452199) (lf 909801896485879816) (lf 11745452199) (lf 11745452199)) (node (lf 1925349) (lf 8560172049193664806954) (lf 1925349) (lf 1925349)) (lf 3359031) (lf 819754091852234776))))) (node (node (node (node (node (lf 155655) (lf 1135006070465789976) (lf 155655) (lf 155655)) (node (lf 16040452239) (lf 1098953083654012936) (lf 16040452239) (lf 16040452239)) (node (lf 1990887) (lf 93465736871978) (lf 1990887) (lf 1990887)) (lf 3350935)) (node (node (lf 5033517067) (lf 837768491569725492) (lf 5033517067) (lf 5033517067)) (node (lf 7010591510958326464662) (lf 115454224138252) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 7315742797) (lf 1044943972449714246) (lf 7315742797) (lf 7315742797)) (lf 3457393)) (node (node (lf 3691192343) (lf 1135020364117229646) (lf 3691192343) (lf 3691192343)) (node (lf 11953832472922519257092) (lf 134148203970572) (lf 11953832472922519257092) (lf 11953832472922519257092)) (lf 66528440393833) (lf 918823944650850332)) (node (node (lf 270365) (lf 134153237332004) (lf 270365) (lf 270365)) (node (lf 13893197967) (lf 891810587452260388) (lf 13893197967) (lf 13893197967)) (lf 3293443) (lf 837748699420622864))) (node (node (node (lf 1597587) (lf 112155958018072) (lf 1597587) (lf 1597587)) (node (lf 102816619585683) (lf 8560117987306438590472) (lf 102816619585683) (lf 102816619585683)) (node (lf 7315693605) (lf 103366441795640) (lf 7315693605) (lf 7315693605)) (lf 3260743)) (node (node (lf 1140973579) (lf 1080962874669400116) (lf 1140973579) (lf 1140973579)) (node (lf 12416630964) (lf 882798990016725004) (lf 12416630964) (lf 12416630964)) (lf 16175194343) (lf 3391869)) (node (node (lf 1269787) (lf 12818087948) (lf 1269787) (lf 1269787)) (node (lf 126457663250626) (lf 747678908178284564) (lf 126457663250626) (lf 126457663250626)) (lf 16980598971) (lf 102265520717882)) (node (node (lf 10847144912192639614982) (lf 1044942878508122180) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 12470512453668770955282) (lf 107764756545572) (lf 12470512453668770955282) (lf 12470512453668770955282)) (lf 3490065) (lf 8043564121643404345360))) (node (node (node (lf 107762072748165) (lf 8855247889082935050268) (lf 107762072748165) (lf 107762072748165)) (node (lf 64325255864357) (lf 8560199052099731406856) (lf 64325255864357) (lf 64325255864357)) (node (lf 16577798375) (lf 101162318266424) (lf 16577798375) (lf 16577798375)) (lf 3227987)) (node (node (lf 1187983) (lf 8855355991966666555450) (lf 1187983) (lf 1187983)) (node (lf 138001260109995) (lf 101161244229644) (lf 138001260109995) (lf 138001260109995)) (lf 7852679251) (lf 79169669586960)) (node (node (lf 15944730714125) (lf 12818677772) (lf 15944730714125) (lf 15944730714125)) (node (lf 99740291233316286277107722) (lf 891794097328144404) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (lf 16980590836) (lf 138546787188803)) (node (node (lf 127555698213000) (lf 134148204101727) (lf 127555698213000) (lf 127555698213000)) (node (lf 51133398278219) (lf 111056849027108) (lf 51133398278219) (lf 51133398278219)) (lf 3473695) (lf 1080943082922901520))) (node (node (node (lf 7305658333200028598407) (lf 8855247898978539700270) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 1098981675319574676) (lf 828743699054886924) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 13282160193960349040712) (lf 9002902928456405270596) (lf 13282160193960349040712) (lf 13282160193960349040712)) (lf 3162467)) (node (node (lf 29138736029715) (lf 138546787303496) (lf 29138736029715) (lf 29138736029715)) (node (lf 1564855) (lf 945864778902454284) (lf 1564855) (lf 1564855)) (lf 13724918087124272316468) (lf 13086818328)) (node (node (lf 221207) (lf 105014500835364) (lf 221207) (lf 221207)) (node (lf 59928551710733) (lf 1044926379994693668) (lf 59928551710733) (lf 59928551710733)) (lf 2023663) (lf 119859854393430)) (node (node (lf 7315169293) (lf 6567707497755597504520) (lf 7315169293) (lf 7315169293)) (node (lf 1567320846287601692) (lf 891816091453014054) (lf 1567320846287601692) (lf 1567320846287601692)) (lf 3391789) (lf 1080943083460100112)))) (node (node (node (node (lf 1106053) (lf 1080963973643681816) (lf 1106053) (lf 1106053)) (node (lf 1974447) (lf 7305676339897124077576) (lf 1974447) (lf 1974447)) (node (lf 1925315) (lf 828760195219259442) (lf 1925315) (lf 1925315)) (lf 3473729)) (node (node (lf 13624369291) (lf 98964100153396) (lf 13624369291) (lf 13624369291)) (node (lf 9076653868811560468630) (lf 134148203511820) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 7584194637) (lf 1044946171204436042) (lf 7584194637) (lf 7584194637)) (lf 3178869)) (node (node (lf 12282159251) (lf 131949449314390) (lf 12282159251) (lf 12282159251)) (node (lf 15369609413) (lf 765693303332306964) (lf 15369609413) (lf 15369609413)) (lf 13872528070710259515448) (lf 918829992434565166)) (node (node (lf 1335331) (lf 105015978377266) (lf 1335331) (lf 1335331)) (node (lf 16174932173) (lf 1044932977064558628) (lf 16174932173) (lf 16174932173)) (lf 3178761) (lf 79170608758800))) (node (node (node (lf 1409359877) (lf 113255469662232) (lf 1409359877) (lf 1409359877)) (node (lf 8929061901273753084066) (lf 1044938476770623496) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 16443580645) (lf 7453367412465659838520) (lf 16443580645) (lf 16443580645)) (lf 3162443)) (node (node (lf 5301985295) (lf 100063611781174) (lf 5301985295) (lf 5301985295)) (node (lf 67623924883483) (lf 1044928579017981964) (lf 67623924883483) (lf 67623924883483)) (lf 16040911023) (lf 3539325)) (node (node (lf 6107389979) (lf 105015306240012) (lf 6107389979) (lf 6107389979)) (node (lf 57729259987013) (lf 9002776801278559600660) (lf 57729259987013) (lf 57729259987013)) (lf 16846119099) (lf 112155286896707)) (node (node (lf 12282290311) (lf 108858899685446) (lf 12282290311) (lf 12282290311)) (node (lf 1728661) (lf 127555966140452) (lf 1728661) (lf 1728661)) (lf 3277077) (lf 8855247882485865283600))) (node (node (node (lf 2617319431) (lf 927827290380369948) (lf 2617319431) (lf 2617319431)) (node (lf 101716973740181) (lf 945830695786921992) (lf 101716973740181) (lf 101716973740181)) (node (lf 16040911015) (lf 107764756742212) (lf 16040911015) (lf 16040911015)) (lf 3424599)) (node (node (lf 5570207763) (lf 1135009369001230394) (lf 5570207763) (lf 5570207763)) (node (lf 9224227824150620029082) (lf 107764756545548) (lf 9224227824150620029082) (lf 9224227824150620029082)) (lf 16846332147) (lf 981891930814890000)) (node (node (lf 10477894764999764770828) (lf 105013292859412) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 129207314800843) (lf 1044916484390486036) (lf 129207314800843) (lf 129207314800843)) (lf 16980541628) (lf 981896874993221667)) (node (node (lf 58827831894059) (lf 765686706262343688) (lf 58827831894059) (lf 58827831894059)) (node (lf 120410684874907) (lf 115454895603748) (lf 120410684874907) (lf 120410684874907)) (lf 3195173) (lf 918813494592765968))) (node (node (node (lf 13745036271621) (lf 927837185985019950) (lf 13745036271621) (lf 13745036271621)) (node (lf 30239992635415) (lf 81370034634764) (lf 30239992635415) (lf 30239992635415)) (node (lf 131957033582820) (lf 1044942872669552708) (lf 131957033582820) (lf 131957033582820)) (lf 3309923)) (node (node (lf 10182836929063844724740) (lf 138546787582024) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 175930450837536) (lf 1098987168514752524) (lf 175930450837536) (lf 175930450837536)) (lf 16980549861) (lf 113262784528408)) (node (node (lf 778263) (lf 12819333156) (lf 778263) (lf 778263)) (node (lf 59929625468941) (lf 828755793682972708) (lf 59929625468941) (lf 59929625468941)) (lf 8658067569) (lf 138551552344150)) (node (node (lf 164933992218636) (lf 9002677715489687502856) (lf 164933992218636) (lf 164933992218636)) (node (lf 843877) (lf 1098969576329019430) (lf 843877) (lf 843877)) (lf 3457327) (lf 819740897712504856)))) (node (node (node (node (lf 1597573) (lf 918836583665713176) (lf 1597573) (lf 1597573)) (node (lf 32439284441139) (lf 7305712368694143107080) (lf 32439284441139) (lf 32439284441139)) (node (lf 8929278100447367282850) (lf 8560172053591711318066) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3178821)) (node (node (lf 1140957189) (lf 8855355988668131672116) (lf 1140957189) (lf 1140957189)) (node (lf 3825655833) (lf 891803990382395404) (lf 3825655833) (lf 3825655833)) (node (lf 7584211051) (lf 115455969427538) (lf 7584211051) (lf 7584211051)) (lf 3252619)) (node (node (lf 31337759301653) (lf 111063492976714) (lf 31337759301653) (lf 31337759301653)) (node (lf 1026932878448541828) (lf 882786895388770324) (lf 1026932878448541828) (lf 1026932878448541828)) (lf 8389615723) (lf 98960878886964)) (node (node (lf 417827) (lf 105015978426424) (lf 417827) (lf 417827)) (node (lf 1974477) (lf 882806686598234148) (lf 1974477) (lf 1974477)) (lf 3326217) (lf 1134986279256260624))) (node (node (node (lf 2483134469) (lf 8053768216) (lf 2483134469) (lf 2483134469)) (node (lf 1482805) (lf 882780301003620360) (lf 1482805) (lf 1482805)) (node (lf 1892455) (lf 7453376419664914595896) (lf 1892455) (lf 1892455)) (lf 3342667)) (node (node (lf 13892968591) (lf 927841586850152502) (lf 13892968591) (lf 13892968591)) (node (lf 1414197357163397146) (lf 945853783786012684) (lf 1414197357163397146) (lf 1414197357163397146)) (lf 70926084186217) (lf 3539327)) (node (node (lf 12550643867) (lf 107758515421196) (lf 12550643867) (lf 12550643867)) (node (lf 1477237857281687560) (lf 7305712375291212873748) (lf 1477237857281687560) (lf 1477237857281687560)) (lf 68727732084829) (lf 113254932742211)) (node (node (lf 8486322024707295297670) (lf 115455097012306) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1613973) (lf 909834881834975268) (lf 1613973) (lf 1613973)) (lf 3424537) (lf 819734305072136208))) (node (node (node (lf 10134560903) (lf 918820091662532636) (lf 10134560903) (lf 10134560903)) (node (lf 134702322573461) (lf 1098953083654471688) (lf 134702322573461) (lf 134702322573461)) (node (lf 9076870068535266164902) (lf 1044943977818423366) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3490139)) (node (node (lf 10403094675) (lf 1080976068271767624) (lf 10403094675) (lf 10403094675)) (node (lf 139100906021021) (lf 12617351180) (lf 139100906021021) (lf 139100906021021)) (lf 16846315731) (lf 107212048367632)) (node (node (lf 10537353364) (lf 105015978131476) (lf 10537353364) (lf 10537353364)) (node (lf 8634058123378647646346) (lf 1098959680724369428) (lf 8634058123378647646346) (lf 8634058123378647646346)) (lf 1007727) (lf 112163273244748)) (node (node (lf 837765199679471754) (lf 891787497707765768) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 137453651968154) (lf 127550328897572) (lf 137453651968154) (lf 137453651968154)) (lf 3326245) (lf 927820693847523344))) (node (node (node (lf 9740205143286557491204) (lf 7600977388355065577518) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 101717107957927) (lf 91262015537164) (lf 101717107957927) (lf 101717107957927)) (node (lf 7181262891) (lf 1098986069003436100) (lf 7181262891) (lf 7181262891)) (lf 3260777)) (node (node (lf 12147925139) (lf 981896874993303628) (lf 12147925139) (lf 12147925139)) (node (lf 581699) (lf 111057922768908) (lf 581699) (lf 581699)) (lf 2023543) (lf 131948911812632)) (node (node (lf 1269903) (lf 111063492804644) (lf 1269903) (lf 1269903)) (node (lf 13758972100) (lf 909820588183601188) (lf 13758972100) (lf 13758972100)) (lf 1056881) (lf 131954482544752)) (node (node (lf 1360112928808026126) (lf 103363220111368) (lf 1360112928808026126) (lf 1360112928808026126)) (node (lf 942187) (lf 882808892466692138) (lf 942187) (lf 942187)) (lf 3277107) (lf 85769960259608)))) (node (node (node (node (lf 1597575) (lf 131948912115736) (lf 1597575) (lf 1597575)) (node (lf 92487031319405306755432466) (lf 9002812823478508863496) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 7047258181) (lf 945853785531105330) (lf 7047258181) (lf 7047258181)) (lf 3293509)) (node (node (lf 5167489029) (lf 927840487338524724) (lf 5167489029) (lf 5167489029)) (node (lf 8120639541) (lf 91266713174028) (lf 8120639541) (lf 8120639541)) (node (lf 7449960527) (lf 134148204101724) (lf 7449960527) (lf 7449960527)) (lf 3506553)) (node (node (lf 31338296188937) (lf 882810539452432392) (lf 31338296188937) (lf 31338296188937)) (node (lf 98530627489893313900199942) (lf 81370034765844) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 8255135803) (lf 107214464008244)) (node (node (lf 10773348927598900822020) (lf 12819333212) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 1728595) (lf 101161244229668) (lf 1728595) (lf 1728595)) (lf 3375377) (lf 702640714760290320))) (node (node (node (lf 4630814725) (lf 138546787581976) (lf 4630814725) (lf 4630814725)) (node (lf 29140480991253) (lf 891787499184635912) (lf 29140480991253) (lf 29140480991253)) (node (lf 7047274535) (lf 909828285973217336) (lf 7047274535) (lf 7047274535)) (lf 3440975)) (node (node (lf 1224988445433233416) (lf 918836583665827898) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 103916399583387) (lf 882806686598234124) (lf 103916399583387) (lf 103916399583387)) (lf 1657395039200706664) (lf 783715955024183312)) (node (node (lf 14698111115) (lf 115455096930316) (lf 14698111115) (lf 14698111115)) (node (lf 58829979623499) (lf 828743702544842772) (lf 58829979623499) (lf 58829979623499)) (lf 14020102025499227553884) (lf 131948912115779)) (node (node (lf 15637733513) (lf 7248535644) (lf 15637733513) (lf 15637733513)) (node (lf 12618104422856248672326) (lf 1044943972181000228) (lf 12618104422856248672326) (lf 12618104422856248672326)) (lf 3473693) (lf 918813493921644560))) (node (node (node (lf 13355835527) (lf 1080949680529866780) (lf 13355835527) (lf 13355835527)) (node (lf 134702859460757) (lf 81366276538380) (lf 134702859460757) (lf 134702859460757)) (node (lf 66528037642341) (lf 134153036005484) (lf 66528037642341) (lf 66528037642341)) (lf 3293533)) (node (node (lf 12013756563) (lf 1080977167783411784) (lf 12013756563) (lf 12013756563)) (node (lf 1135011022429913244) (lf 107758314094604) (lf 1135011022429913244) (lf 1135011022429913244)) (lf 68727597867123) (lf 107214463729688)) (node (node (lf 270363) (lf 1044916484390510612) (lf 270363) (lf 270363)) (node (lf 59928551710789) (lf 891803990382395428) (lf 59928551710789) (lf 59928551710789)) (lf 14093889000144529899614) (lf 1080977171206242382)) (node (node (lf 8633913991695749628042) (lf 1044909887320064008) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 68725718605853) (lf 1099005860212703268) (lf 68725718605853) (lf 68725718605853)) (lf 3309863) (lf 1080943082923016208))) (node (node (node (lf 2885787659) (lf 9298077843139431333934) (lf 2885787659) (lf 2885787659)) (node (lf 100617327796375) (lf 12616761356) (lf 100617327796375) (lf 100617327796375)) (node (lf 16846250155) (lf 8560235114981610897478) (lf 16846250155) (lf 16846250155)) (lf 3285391)) (node (node (lf 810733704834072708) (lf 9298239989218691383372) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 1630403) (lf 115455969345548) (lf 1630403) (lf 1630403)) (lf 7986667575) (lf 138551552344088)) (node (node (lf 1564815) (lf 6376095780) (lf 1564815) (lf 1564815)) (node (lf 12322920488879339945998) (lf 1098971775351734308) (lf 12322920488879339945998) (lf 12322920488879339945998)) (lf 3219847) (lf 702640708586242064)) (node (node (lf 11745452175) (lf 945830694041714696) (lf 11745452175) (lf 11745452175)) (node (lf 1990885) (lf 882798992701292586) (lf 1990885) (lf 1990885)) (lf 3424567) (lf 98960878764056))))) (node (node (node (node (node (lf 155659) (lf 100060390408216) (lf 155659) (lf 155659)) (node (lf 96218744414351) (lf 747672312182259720) (lf 96218744414351) (lf 96218744414351)) (node (lf 1892547) (lf 1044928579286925354) (lf 1892547) (lf 1892547)) (lf 3375425)) (node (node (lf 11476787339) (lf 918833285130944564) (lf 11476787339) (lf 11476787339)) (node (lf 9076653869361651925158) (lf 6174310412) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 7584194661) (lf 9003056051943247773766) (lf 7584194661) (lf 7584194661)) (lf 3482023)) (node (node (lf 5838675991) (lf 1080977168320561230) (lf 5838675991) (lf 5838675991)) (node (lf 97926681079912863791333380) (lf 127550597431308) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 70926621122665) (lf 89620667629596)) (node (node (lf 2214797329) (lf 134148203995172) (lf 2214797329) (lf 2214797329)) (node (lf 16040714439) (lf 909824986230177828) (lf 16040714439) (lf 16040714439)) (lf 3318163) (lf 79169669234704))) (node (node (node (lf 7158066364012550996100) (lf 1080976068271767576) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 133603213631667) (lf 828737105475076104) (lf 133603213631667) (lf 133603213631667)) (node (lf 7852564549) (lf 103366441926712) (lf 7852564549) (lf 7852564549)) (lf 3293511)) (node (node (lf 1140973575) (lf 9298239976024551850036) (lf 1140973575) (lf 1140973575)) (node (lf 1531963) (lf 891806189405683724) (lf 1531963) (lf 1531963)) (lf 16040943823) (lf 3416479)) (node (node (lf 3959660571) (lf 6375637004) (lf 3959660571) (lf 3959660571)) (node (lf 113263053914246) (lf 747678909252026388) (lf 113263053914246) (lf 113263053914246)) (lf 16846315707) (lf 918836589504331834)) (node (node (lf 12282355879) (lf 107764958199876) (lf 12282355879) (lf 12282355879)) (node (lf 1089990970752647314) (lf 111063291478052) (lf 1089990970752647314) (lf 1089990970752647314)) (lf 3178773) (lf 9297942718657935556624))) (node (node (node (lf 1105927) (lf 810733702887145500) (lf 1105927) (lf 1105927)) (node (lf 64325255864341) (lf 909801898767892488) (lf 64325255864341) (lf 64325255864341)) (node (lf 15638257863) (lf 1044936275868319800) (lf 15638257863) (lf 15638257863)) (lf 3277139)) (node (node (lf 1187977) (lf 927843785873408058) (lf 1187977) (lf 1187977)) (node (lf 138001260044443) (lf 1044936275599491084) (lf 138001260044443) (lf 138001260044443)) (lf 7852679219) (lf 918823943845543952)) (node (node (lf 51129237069845) (lf 7248535564) (lf 51129237069845) (lf 51129237069845)) (node (lf 99740291233317385788735498) (lf 9002902902068126203924) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (lf 139105000128700) (lf 138551552344136)) (node (node (lf 1400875) (lf 666607512983797768) (lf 1400875) (lf 1400875)) (node (lf 67626072694811) (lf 1044946171204288548) (lf 67626072694811) (lf 67626072694811)) (lf 3490079) (lf 79172890853392))) (node (node (node (lf 1122313) (lf 810743598491795502) (lf 1122313) (lf 1122313)) (node (lf 1098981675520925844) (lf 103364025286668) (lf 1098981675520925844) (lf 1098981675520925844)) (node (lf 13282196222757368004680) (lf 909834883042984004) (lf 13282196222757368004680) (lf 13282196222757368004680)) (lf 3195235)) (node (node (lf 29139004497941) (lf 119854821228616) (lf 29139004497941) (lf 29139004497941)) (node (lf 1564847) (lf 108857825738764) (lf 1564847) (lf 1564847)) (lf 13724936101522781798452) (lf 112161125400600)) (node (node (lf 221199) (lf 105014769303588) (lf 221199) (lf 221199)) (node (lf 59929625468997) (lf 91266713174052) (lf 59929625468997) (lf 59929625468997)) (lf 1958079) (lf 131952334995542)) (node (node (lf 164933992267812) (lf 7231790284410349322248) (lf 164933992267812) (lf 164933992267812)) (node (lf 778331) (lf 103365233967142) (lf 778331) (lf 778331)) (lf 3457325) (lf 9298239956233342550032)))) (node (node (node (node (lf 1138821) (lf 100063611633688) (lf 1138821) (lf 1138821)) (node (lf 1974417) (lf 8560054936911655288840) (lf 1974417) (lf 1974417)) (node (lf 1925283) (lf 882808893003563058) (lf 1925283) (lf 1925283)) (lf 3506497)) (node (node (lf 13624500363) (lf 1135006070465953844) (lf 13624500363) (lf 13624500363)) (node (lf 1515577) (lf 765703198936973324) (lf 1515577) (lf 1515577)) (node (lf 8389501005) (lf 111057922916426) (lf 8389501005) (lf 8389501005)) (lf 3277173)) (node (node (lf 12282159239) (lf 1135039055815180400) (lf 12282159239) (lf 12282159239)) (node (lf 13758931077) (lf 801722100888141844) (lf 13758931077) (lf 13758931077)) (lf 13872528070710259417144) (lf 107214061633582)) (node (node (lf 303139) (lf 105015306584114) (lf 303139) (lf 303139)) (node (lf 13893214353) (lf 97863783039012) (lf 13893214353) (lf 13893214353)) (lf 3211529) (lf 981863889643962384))) (node (node (node (lf 2483101701) (lf 1080977167783411736) (lf 2483101701) (lf 2483101701)) (node (lf 8929043885775664726162) (lf 103363220701192) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 15638241477) (lf 882806688208945208) (lf 15638241477) (lf 15638241477)) (lf 3244363)) (node (node (lf 13892722831) (lf 1135007169977581622) (lf 13892722831) (lf 13892722831)) (node (lf 1414162721943142426) (lf 1098971775351734284) (lf 1414162721943142426) (lf 1414162721943142426)) (lf 16040714415) (lf 3359103)) (node (node (lf 85232590957988797898440714) (lf 105015708942348) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 40136939708425) (lf 6789203541226405904404) (lf 40136939708425) (lf 40136939708425)) (lf 9298289549712696230074) (lf 112163272884296)) (node (node (lf 15503646887) (lf 945866978798223434) (lf 15503646887) (lf 15503646887)) (node (lf 16443400389) (lf 12617351204) (lf 16443400389) (lf 16443400389)) (lf 3293461) (lf 810727105817378832))) (node (node (node (lf 4764803079) (lf 85767678918684) (lf 4764803079) (lf 4764803079)) (node (lf 134702591025331) (lf 9002956938666584981512) (lf 134702591025331) (lf 134702591025331)) (node (lf 16577781959) (lf 1044942878306795588) (lf 16577781959) (lf 16577781959)) (lf 3473751)) (node (node (lf 5570256915) (lf 927853678659469384) (lf 5570256915) (lf 5570256915)) (node (lf 9224227823600260169882) (lf 115461338054668) (lf 9224227823600260169882) (lf 9224227823600260169882)) (lf 16443662515) (lf 1080953530431176720)) (node (node (lf 10478164982626875817996) (lf 81370236092436) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 8634058124478226456770) (lf 81371108966420) (lf 8634058124478226456770) (lf 8634058124478226456770)) (lf 1056891) (lf 981896879892283468)) (node (node (lf 90068884532267569981440010) (lf 828737101985054728) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 137453652033738) (lf 1044950569250865188) (lf 137453652033738) (lf 137453652033738)) (lf 3227941) (lf 8855355968876922372112))) (node (node (node (lf 40133852274697) (lf 95663283568686) (lf 40133852274697) (lf 40133852274697)) (node (lf 65424633258023) (lf 1044916484389896204) (lf 65424633258023) (lf 65424633258023)) (node (lf 1925227) (lf 107759388033092) (lf 1925227) (lf 1925227)) (lf 3342691)) (node (node (lf 10182836931262867980292) (lf 927853679196356684) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 21475885088) (lf 945866977925742604) (lf 21475885088) (lf 21475885088)) (lf 16980549813) (lf 10939449368)) (node (node (lf 778255) (lf 107764957872164) (lf 778255) (lf 778255)) (node (lf 12249052438445024641036) (lf 103365501861924) (lf 12249052438445024641036) (lf 12249052438445024641036)) (lf 1056893) (lf 1080983770423492698)) (node (node (lf 1433647) (lf 765686706262540296) (lf 1433647) (lf 1433647)) (node (lf 876645) (lf 9002812842170206535722) (lf 876645) (lf 876645)) (lf 3506479) (lf 85766739034136)))) (node (node (node (node (lf 1138823) (lf 112155286896664) (lf 1138823) (lf 1138823)) (node (lf 32439150206995) (lf 7748434226463977652232) (lf 32439150206995) (lf 32439150206995)) (node (lf 1876069) (lf 9002893911361545863218) (lf 1876069) (lf 1876069)) (lf 3195205)) (node (node (lf 1946296333) (lf 918833288083767348) (lf 1946296333) (lf 1946296333)) (node (lf 8120639543) (lf 909818389160312844) (lf 8120639543) (lf 8120639543)) (node (lf 7584211047) (lf 1044950569519480914) (lf 7584211047) (lf 7584211047)) (lf 3375481)) (node (node (lf 31337759301641) (lf 105012487356424) (lf 31337759301641) (lf 31337759301641)) (node (lf 1630279) (lf 891794094777729044) (lf 1630279) (lf 1630279)) (lf 8389615707) (lf 107214463893556)) (node (node (lf 1368227) (lf 105015709368376) (lf 1368227) (lf 1368227)) (node (lf 1679505) (lf 891813885987192868) (lf 1679505) (lf 1679505)) (lf 3178765) (lf 6420169578360718196752))) (node (node (node (lf 4630618117) (lf 1080983764853276696) (lf 4630618117) (lf 4630618117)) (node (lf 31339638579237) (lf 9002893888271801679880) (lf 31339638579237) (lf 31339638579237)) (node (lf 7449944167) (lf 891813887463702584) (lf 7449944167) (lf 7449944167)) (lf 3375437)) (node (node (lf 7600842263877932630150) (lf 1080963973643943990) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 103916399648939) (lf 1044932977064558604) (lf 103916399648939) (lf 103916399648939)) (lf 1657386792662171752) (lf 10939334723)) (node (node (lf 14698127515) (lf 108864469516300) (lf 14698127515) (lf 14698127515)) (node (lf 1663051) (lf 8560090972305744085012) (lf 1663051) (lf 1663051)) (lf 70926889558125) (lf 13086933064)) (node (node (lf 1515687) (lf 115461539594322) (lf 1515687) (lf 1515687)) (node (lf 2007189) (lf 1044942872669356068) (lf 2007189) (lf 2007189)) (lf 3473689) (lf 9297978747454954586128))) (node (node (node (lf 11208302727) (lf 918820093944234012) (lf 11208302727) (lf 11208302727)) (node (lf 103916265447573) (lf 1044909887589253128) (lf 103916265447573) (lf 103916265447573)) (node (lf 1908841) (lf 108864268501062) (lf 1908841) (lf 1908841)) (lf 3178845)) (node (node (lf 12013707411) (lf 112158239719496) (lf 12013707411) (lf 12013707411)) (node (lf 139100905971869) (lf 134153036005388) (lf 139100905971869) (lf 139100905971869)) (lf 16846315699) (lf 1134986279256350736)) (node (node (lf 103364630364308) (lf 891794096455729172) (lf 103364630364308) (lf 103364630364308)) (node (lf 8634058124478159274122) (lf 765703198936973348) (lf 8634058124478159274122) (lf 8634058124478159274122)) (lf 1007711) (lf 1135019267223158860)) (node (node (lf 1053944579064422562) (lf 909801896485683208) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 1126020317460381850) (lf 7248511012) (lf 1126020317460381850) (lf 1126020317460381850)) (lf 3162407) (lf 8043708236831480463376))) (node (node (node (lf 9740205143287027277828) (lf 918829987267182638) (lf 9740205143287027277828) (lf 9740205143287027277828)) (node (lf 101717107957911) (lf 93461307228172) (lf 101717107957911) (lf 101717107957911)) (node (lf 16040943819) (lf 909835982554611782) (lf 16040943819) (lf 16040943819)) (lf 3309929)) (node (node (lf 10537312389) (lf 112158239801420) (lf 10537312389) (lf 10537312389)) (node (lf 614467) (lf 1098989367538040844) (lf 614467) (lf 614467)) (lf 8121147507) (lf 131952334995480)) (node (node (lf 1564827) (lf 111057050353700) (lf 1564827) (lf 1564827)) (node (lf 1695823) (lf 945849385739436068) (lf 1695823) (lf 1695823)) (lf 3162371) (lf 1135039055815114787)) (node (node (lf 1360147563759878158) (lf 882780298319003656) (lf 1360147563759878158) (lf 1360147563759878158)) (node (lf 106994141370981130044981282) (lf 103365502402602) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3309875) (lf 95662343831576)))) (node (node (node (node (lf 1204363) (lf 8053653528) (lf 1204363) (lf 1204363)) (node (lf 102816619602099) (lf 7231952413996934955016) (lf 102816619602099) (lf 102816619602099)) (node (lf 7047258149) (lf 1044932977333436466) (lf 7047258149) (lf 7047258149)) (lf 3342661)) (node (node (lf 5167620109) (lf 1080962874132316212) (lf 5167620109) (lf 5167620109)) (node (lf 66524279119897) (lf 1098969576328445964) (lf 66524279119897) (lf 66524279119897)) (node (lf 7449927759) (lf 1099005860212736104) (lf 7449927759) (lf 7449927759)) (lf 3539321)) (node (node (lf 10330320810210796666888) (lf 105012488142856) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 98531217785703672605851654) (lf 1044916484390027284) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 16980599027) (lf 981891933230809140)) (node (node (lf 1368103) (lf 127556168155240) (lf 1368103) (lf 1368103)) (node (lf 12470512453668972421186) (lf 1044936275599491108) (lf 12470512453668972421186) (lf 12470512453668972421186)) (lf 3408145) (lf 9297861653864642740240))) (node (node (node (lf 10000343173) (lf 9297942725255005323292) (lf 10000343173) (lf 10000343173)) (node (lf 64324987412517) (lf 891787500258377736) (lf 64324987412517) (lf 64324987412517)) (node (lf 7449927719) (lf 909828287046959160) (lf 7449927719) (lf 7449927719)) (lf 3490127)) (node (node (lf 1224996691971784716) (lf 927843783054786618) (lf 1224996691971784716) (lf 1224996691971784716)) (node (lf 138001394393259) (lf 891813885987192844) (lf 138001394393259) (lf 138001394393259)) (lf 1974511) (lf 878300893047848976)) (node (node (lf 14698373275) (lf 12818546700) (lf 14698373275) (lf 14698373275)) (node (lf 99740291233317385855918146) (lf 103364026007572) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (lf 14020088513050675347548) (lf 13087211592)) (node (node (lf 1515657) (lf 127556167499880) (lf 1515657) (lf 1515657)) (node (lf 12618104422856248672278) (lf 108858899480612) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 3490077) (lf 927820693310603280))) (node (node (node (lf 11208417415) (lf 1134992876326813724) (lf 11208417415) (lf 11208417415)) (node (lf 846777897163571348) (lf 747678904554258444) (lf 846777897163571348) (lf 846777897163571348)) (node (lf 66527500738633) (lf 7453376426261984362564) (lf 66527500738633) (lf 66527500738633)) (lf 3342685)) (node (node (lf 14161240211) (lf 113257751363656) (lf 14161240211) (lf 14161240211)) (node (lf 138551150198940) (lf 1044942872669356044) (lf 138551150198940) (lf 138551150198940)) (lf 66528306159669) (lf 4832124952)) (node (node (lf 270359) (lf 105013293449236) (lf 270359) (lf 270359)) (node (lf 42336231399437) (lf 909818389160312868) (lf 42336231399437) (lf 42336231399437)) (lf 2056439) (lf 113260637388878)) (node (node (lf 2885984269) (lf 74774038544392) (lf 2885984269) (lf 2885984269)) (node (lf 68725718491165) (lf 134148204101668) (lf 68725718491165) (lf 68725718491165)) (lf 3326247) (lf 79172890968080))) (node (node (node (lf 5033271307) (lf 9298140893534214635566) (lf 5033271307) (lf 5033271307)) (node (lf 135801968418983) (lf 107756703219724) (lf 135801968418983) (lf 135801968418983)) (node (lf 15772246187) (lf 945864780647383110) (lf 15772246187) (lf 15772246187)) (lf 3375473)) (node (node (lf 1237015) (lf 1135019264605880396) (lf 1237015) (lf 1237015)) (node (lf 1663171) (lf 1098993765584617484) (lf 1663171) (lf 1663171)) (lf 16577880247) (lf 878300893853155356)) (node (node (lf 104463940632718) (lf 127556167467044) (lf 104463940632718) (lf 104463940632718)) (node (lf 12322920488879339913230) (lf 828760191729549348) (lf 12322920488879339913230) (lf 12322920488879339913230)) (lf 3227907) (lf 783705503086870544)) (node (node (lf 16040452267) (lf 74772964999176) (lf 16040452267) (lf 16040452267)) (node (lf 1876163) (lf 8560181056392919564330) (lf 1876163) (lf 1876163)) (lf 3359035) (lf 918833285130780696))))))
set_option maxRecDepth 524288 in
private def p19868 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x338c0fb44bd827e14b41ea44b7897a154425b4d1b830a34662ba82ee9a2f169430741ed85de07b42f3c5e70c1934262d180c09a0f19f425d4cfd89320c641bf4cf18c221a2a676c09f091a07b2673c5b90c1d0cd618c833499af059c15a4cd18182030c0558099113a0e2c44b4cb78c761672654c4a103f116f62d185bc98df191c30d4af580a601540bf48838b0a171235ac1710cd51a4621386908d672274358c0ab01811abe0e382b48d4f0bfc441422985ca08a2352c3311a0d1a8e17f8cec8d4315b4678469b8842334234ac36518dd1a3e1b58cfc8d0f00c457a430b85e60c2a342c2f319cd198e01d8cd68cc30bd465b4655831e1a8a0e7c193039d0d1e17b83468c27062c654431b85ea0c6a190c2f5064106960c881a4834706440d141a1832206821a1c2f7068506760c7819c843b065410e4219832a0862183c2f3060d0e8e17c83a2863b0bd418e431f85ea0c7a191c2f506450e7e17c839e87430be41d043c987ce0f221bec3eb06f916ee30985ba8c23184c30841718cc605c22dfc6630b7d18e633186388c7f198c31f46058cc619522d2c6630b4916e633185b88017181400545d58c0a17522cdc6050b35165630285948bf318142fc45858cc2161232ec6610cb9166633085988cfb1a1c34245ed8d0e17b22f3c6870bcd193634d864c8cdf1a9c35246018d4e18022f2c6a70bc919a635886688b131ac42c446538d62194a325c6b10c9518ee358863a8bff1ac42ff45fb8d6217ea336c67d0d1d196e33e865a825f1a5409746598d2a1962317c6950c5d172635085c88aef1a842bb46438d42190a2aec6b50ab919ae359855c8cd31abc2ae43f78cd60fda333c66907ed199633383f68b9319941fb45c78cde0fda2e2c66d07ed05c62e381708b8317140b845bb8b9205c22c4c5c102e104be2dd812e8017162400545858b0a002a2c0c581001515fe2bf800a8af715ec00545778aee002a1dec3e907790efe1f483be87830fa41e0437b87d60dea1bfc3eb06fd0d0617b8340868b0bdc1a2433f85ee0cfa1d2c2f9074906ce1718d08816702cc0d94ce585fe3392665c2f31995010e17d804284130b9c10441d5833207520ecc19903b1075e0cc81d6862b0bec18a435785fe0d5a1a8c2ff06a10d3e17f834e850f0b94143428b85ca0a2a146c2e505190b3e17182ce85970b8c16542c985c60b220dac1970369076e0cc81da8457066c115422f833608ba1d3c301074d0cae17e832a850b0b94142428985ca0a22119c19b046508b60cd822c8463066c11841dd83320772194c2fd06510c9617e8324864f0bf4193435385fe0d4a1aac2ff06a930fe17f8c3e9a0306646804d15885a13ca2dac69b0b69170e2e181709a2700ec1844d11880a13ca328c6630ca117f634d85fc8d231394184861d0d21343e2d78690894b02cc058802686130bcc18444a3894a128c20a46998d361a62686c0ab10e9342e2af85448bc70bcc01d80ed19f60c22166c2e30599114630285e2889b114422685688437065410d4d098a4a0b32683c43b009e119c03a86778cee164e330859299770bf422383288bd332ec2f44d05815207e2681c13502b1340623f808f03b533fe20e846695b712b42548414901f1ef404b884a86b7203c1ad8add06ba2c0a1adc80f15b60d6c5704af5866610741844adb86c2203a441c38306ad203e57a8af106ce2b6a3fdc80f0ff60a5415088828ff7203c40182970ff531be1b1835f18dd33f601b830b88460c2a30ec6610c3916be33085ae99af0bcc1b4814b1996335c67dc61f0b6318142d84cf986ce0da44ef4cf7880610142974cf58ac615842af81b1051a05e410441b38ac615840d9820899e7126c05481f699e3126c24584b899df15bc1764ced8412022405a83528be31a842f84ceb99d610a42128c7499d72ee42108bba99d315f430b4ce780620c1a114c027195e08a41444ce5826e04cc1a84ce38d6217a2670c4bb19bf32ec31d4cdd8a42147c20a4cdb8a46152a295c2e30a56128c2b44cd985c614b42b4404380860c5266bc241019603ba351c41f033919ce039858f8b9a15f6351858e81ab185c2be867301a93356292856899a715e430a4cd18a72139a667c2f30615333615e817e8cf71a5433d45838b061a3c273462d8c5a1a842e54ccb884e00ec1854cc9819a03ba663c2f9098a03341d24cc581de330e2e885ad8cfa16b2660c10709f2048c2878cbf8b72198c34e4cb98a460f4a1f9c2ff08fe023c1a940d587e6119a069c0d501a605fa2ebccb90bad329e25783888bbf066c12a8ca68b17162c2ef4cbd8bba189e330862699771ac433f46218d4218b22bcc5790c4132e6350867096eb11cc2388b748bc31a842f046478b06191a65bc43b063d32d62be86728beb160c2fa46238afa188a319c031005e00ac0168cb48bb31a8c2ec45878b0e18ca65aca5d19670ed453f4cb18d42175a2d1c6870b4532be087810d004d32b62918cab826e0f4a654c0a90181203e14e82910536203a653c0d7099e08ba652c17302b130fe099813706a930b66528c3f06d630b2652c36506be30ca568cad115aa0da462c4ad186d60d9c5684c0b981632945d882371821329611d82451701302e5c98c0b047e30a2651c29b053a1bea182c2f3060932866508ca3005600bc52e4ca39942278c01a89c6994300b401980391391) (ReplayFast.packedGroup 6 0x177c19e84d9122224ec490892f0102093c4a44605888e130a040c2490101093e17182e5099e093c1164081833a131406682f9125206442e585d30ba2190c2d7866d07460e9466480ed09ca139c27c81070a2e0f7409481810ad6143c660869d009a18140b8857701020f226bcc04d023601c22efc33d0bbd332e6e186928bbf0b941718d7904a2177c0e1899e8bbf0b941718d79049a37641fe84051252067c0e284c3898211b219ec2e305ca24cc01e833d0bbe37646bc84c3046a093432a85d10cda2524497850909c90cf64908933007a0bcc494843d09b237b432a85cb0ba618746f88ccb0d0e0c2419686431252064449d8917126e033426280590b920e9419e8327070224e26f8c03d0caa174c30e82f305c60b944a484cf0d0e08cc48b8def802200646df4ded89b20b8c1728235045a133c1dd4deb878a0d126f4c3311bad378605c8dc585ce0842494cde1125237146f481df03ca262a6f4c9291b8a378449581e11289379e039867708c9379603f8342923b2474018802b1265247648e8037122d37464958dd11271378e21d84649bc324944c08de103c6259a6f0cdc51251015e02b8d7a9bbf102c0ee4ddd819603344b484d912f1376e122819c8c4b00c41848ce900e5160e2c186249b8b0b8c17282e703ae37140ea49a5934a107c20e896e934b2694215897e9bb30b8c17280d7046532fe65f81209baf013c03a4dd58a121aca451c8a308c5211e01e88470339374e30e83089ba30b8c1738daf88fe023c0ee469b9b5e1a6a239c4730b91373e0068314916720a414a88b29b9b100c1a948a9883e22a432a4dcb805e19526e4c429047e06723c1c2970f05270621489c09b8f0ea41e94cc38072090c08d8cc29b8b100c00b81b49b8717540ce431b88760c6a6e0c059065536ee0a18dba9b7f031c03c44d985c60b94070c0e109b208ca6dec041062936ee29882de9b730b9c6dbc4c104212596267822c925324a44b2498985ca0a92494c98903ca24a2661c0ed19861952190c3310876013c1904db5807203b4661819c9b67111c1954db189ca36be33685d09b5b126c25c4dab8a3219a26d4c5fb0c0d34d62ba84d7831634d2269c4d709a514f628c853c9b4f13ac2768ada8a1713e42854d51815a35426d2c0750b1f163c0ce4da3827e14b41e94da19a2e0bc26cfc5010519367608384f9077d366e2ea85c69b3332bc01382210511365e24c84b89b2b0a6408284fb04e5364e27c850c98cf0d6c34a8c6706d6323a06dc0df01b605fa0a9c13505a2054a6b1c56f0a2e0f646b14d9185c604d40bf4d8f834e0822096c1c90259363623681c49b130ad46c482ee9b170ad46c4c6010c1135766ae8306836704d40d94d87831633cc2ba8d8599c6181c178467f8cd219fa2e0c5c1017d360e02681a49b0301bc0914d7f88fa076a6bec5170a7935ee01f80789af3035c11543d5874e0eea09ec13d07a9355e00c80fc8c7b355c31e45bb8b76190265bccb70181232628c8517119135de026843d110535762338617996a185a6aac03f15ea009a697c5b50c160bc2452c44f065522760ec81d508fe34ba44bc6050791053e177814f0b7e183a446c0ab017d211e6a583088d671acc1cc8d548d171a2c3088d18900704c409980268f5f041409146b38f5e211c35983950722225c44e818b1ab91ace3d7818b0d66225c45287af01362234401806f0186168c3068d189aeb15641e04d7382fe09f410445c18b46170233fc67f09711ace3d7818b0f5e1acc4524d718abe152a6b7c56f1ab5359e19c8d5189420df2269c4d30ad1334625081f69153119c451ccb50b99219e26385c8908f1ebc4238d67112e33441c8889d1146083443348a38306026405580bf0b4618342ce863b1aa212841be8339114634a466d88a899a3229466887ae9adb14942a54d6b815202fa6b3cd67108d35a62b282089acf1ebc1ca88a503061ace2ba86b29acb049c28c82b49aa335541078d510f5d358e177853d1ac319bc3044d51831635546a883950722225c44e8d5d815635742a8856f1152026c05f859d0c760df419b83391146357e2918d249abb35541ca8897072222740558d5b8316026c69a4d5983920ad26abc64d078135566ab87af1aaa225c4528575091a0e4c44e849909721a2c3088d190312200a6abc8031aae01bc4464d578316229468c860f0b4a355444b809b0185355645283970f5e15d40c586b38d66346269dc06f01811ace306867d0c1e18fc2d2838b1a761aca68fc1371a3d354e07b81549aa3354c452820f0f5e083443380a9108e061417082d9012e34dc05f85510b3a18ec1ca88971aa20e4444e4d518a4a35426a9c84719a21ebc105839710ce225c2468d33893634ca668ccd1108d34ce2ba8d329aa30df419b83391a5e228a6a7c5b50b4135360b38d349a97175430f4d4999c616726a3c2ed19ce048a6a2ccaf0515350e056837e99a3346c30785a5030a3344446806f1005350629683d69a7f0c6469ec4fd02160f0269dc38b111a227424c8d3981560dfc19884ba9a6f02a469ac2ef1a2e02fa699cd1b1a6333c425c4d2f827e0f52096c12d0a3a0ad22dec14f0b7a02fa696c4eb0a8934ae08381229a5315bc1774d27802e0caa692c13707a9348e24c837c9a43114c1954d1f86920f5266bc5190d42126c0e4867f19c617fc66b81f69a3b)) (q (ReplayFast.packedGroup 6 0xd44ef4ea9960e277c1988aea990b295c638832f190938362208e0c93db037475449e593ca27b411e8a1c9d770adc1314eb9902e0a8446b4eb78ae62f026ddc2531b753ad65ed8a0306662ee26a3c833063220ba5e0c1891a8d2e161208b0c962f2f0458b824117093ace02080789d632ee4545835f17913abe245848d11b133a609f82ce80ef33a403b4ead887a37ec2ebc5d708c93a864f28a0494b315cc0c48ea094830bb46f6850e8aff290452c832d146d04be097857e9d5701841954ea9857208c2753c5b50bfa1a6473a812104821432752c56b09c2143274fcb951d3e27ca751cbdb177e0cb45dc4e83801e3a0a315c04f0c490cd618c83350782192c3154ea19b2a36a66d482ec9d3f0cbc5cb4e9d857a076a74dc331177d3a6618c83c09d2f04840b2814c9d2b0cc41998c629d2719dc0394e919bf62c9a1d3c0db074d3a3e0d3828a9d1b13ec2874e8b806201cc744cce90d093a1e34c86829d0b18747224bb59d0a2ed41b28a7e9d0b0dac1ae8a828bbf177c0774e83802e01e2728c031066601346fd8e5100e53a060f78dfa9cff01641944e7d898e032c10e4e119c220c1a73dc911060d39e60658e5c8d5715bc35540d185f2034271fc1951c7d093e20e824e8d4f11dc3534229882208a219ec081067937e611f8df89a6f062c69b46a385ce1a8a734c0dd1cd1395e01c8e5699ab0b8c66a4e27806e389a6b3c0ad1acd2d4e0c58d6a9313043c5a943b1807a0ec212dc25b13111a3e179868e8d0f0bcc3434e45883a391273bc443088a15a273ac4fb04e139ce20383ff08d939c603083269cdf05cc0aa4e6d88ee0d5a610c44b0651306e02e817e96a706b41454b47887a068a59acb35047e08f45a34b35966a092460d4b3796a630841248b3696a708fc11e8b529cd7318c632853918c10cf619e89329cd305dc733c4d3046102be057817e9ccb062409046f1832e0bf42298cdc8ddf1bbc37884149cc706140c581890ef934e624c80ab0c1e18342d2863f0cfa34e40604e61894e105272fc48b0ada12e26bec0ab09320dfa44bc5610a891aae1ec85171afa358c355815d112d3976263821a92b703344ad4e5b819a36d2279c4cf09e5331601c8cc5033939666c9864b0d2d395e121819c87eb0f141fa8dea9cab038c1dd4e1980723862729c67b09213946658858c9b4b16543144675809a3692272c4e50cea118a239c193083211ca727c29b1c9b34bc09040d181a213242fc4cff8c2e33fa725c4c509c9392600f80fc9c8f034410e4e4586661a12721c25705c116ee2dd837c80130f1417b8deb0c62161c32385c500120e92720ccb1034938fe17b8df101a238da6f8c3c51be138f626780d704aa08c271dc05108820c7a71cc4c51a1e332271bc6470b0138d62bf862f13250cfe2388361078a0cfa719c40b074d38c6047847f06ad38be26782309c5b358429d4e2b856e0b6a714c2b705b1389e1b48cce9a1f343c2734e2585120a2c11181af0829388e0568cd09c4333ec0744e1f819a13144414e1d8aea12640c58d079a0e0bc270dc57505d5341e683860c8ceb19b433a4e198492067270bc2690549353602c8326829f0f7c04c81830ada35340a74e1589f2041c2b982a105e2182c2da864d0d32048c709c3c10662143a690c0631a41384630b84649c1f052c4ff4e0d80a2068a6f5c07f06c637aa508c1df142127964f2823f0482278a4f2c9e5049227c2705ca0503ca296a1fac3f50749382620581da9c0f0adc6804e058c86169a701c2b703b5380629183ce9bff11fc1aa4dfb887a01340d14dbb856e08c24c9c07f08e2264a637c43b0662013c18f499d887a360a4cdc43b0662119a2bdc5d90af5264e1b28342931f0fec1fc83810652263600b835292a70b5468143b1806a00bc4e9433d925a24fc19e83b112750cf6215803d128a0cf41b38df118de333a19ec945078a07846e842dd924a020449982dd067a26344a9823d12a9254e4c6842b007a25540ce80cb0b96174c32185af0c3a03bc66783ab133637ec4ce433d84ca254c4c689a312aa131c215803d12520b94065819d0b9617c410d826b054a265216ec933124a02044c98dbb12a6098c215803d1bfa174c2d7861d199e158c171833d0a8a0b740a180ef0196263c1b389909b7710ac01e8dba9bfb10ac01e819c9bf70f6c6f84dbb925224b4490892f019608f4135819d0b9617c410d84c9075624ea4c9c925010224b449089931bf625224c9c4c7047a032c6dd49638d2e143a4a9c96312a609244c94dfb84b226226fcc429098e067410d85f10b9536ee01c84291b7606726fbc35d128937d62c486069be706140a74dbb85c6174c2e885af0cda03bc6dd84e692c708fc11e89629be3034426483a49bdb184434f45f9843a17e42e34dd983120bc26e1c5730a1a1a7c30882f0998315cc178430b86ce0c2a4ccc5630a89256e1e283a49223162c30f45e389de0b7a040c0811249177e2bb85a6849f046c19985e2810302042158425134d020626c82e305ca177c499803d010224ec49080cd12b62524267824f046624bc4888011003206742e985af01da046c03c891692b7177c660491185c60b9411a8243045a133c4cc433d92be0d9c4ad40818bbe24840408933067a2442660c4db09b20eea488c929007a02e4121819d0ba6164c6bc89430386245a040c933007a) (q (ReplayFast.packedGroup 6 0x1ab6356861105dd0f5e0ba83d69a8304fc6a0462d884e389a1a3c62d068d3b861248dca9bff0fac1f38dfe9c0b3814664439f898a0f9c1f4839e9d9b0f9c29c83e086370fac1f4831a9bff01fc1a04d7f82960f8a1d0c3e707d203341d04bfb8682188432b434588e20d125fcc0ad1d992ece0478dfe88a7018c2294b3385ae153258acb15049208fc5994a0b97f22fec1988a0a95bb2c045738331065a276c7598adc9403052c71c49f993f22ecc770445388a60ca24fcca0113ee0cb44fc4b83857e35fa58acb1504822e0a26ac4d30459134626a84d10ad113361248cc48997133426585689b27062c2b98d9305e13d5629282ce9ea703cc07b84a4995302b46544f5188c23c6c2ac850e9e9f0bc40b5860b0b6a36027a6c5550a7536860c58da09e9713e42874da19b420302767c1071d9d36060c38d8099cf339c7894f498ab212ea7a3ca5d048229e25c2cb8516d53d161928f071e87113c2b445e9815a17a27a0ce7708d93cfe26280089e7b126424d886c9e77065c1044f399a02082279bc18b1e5935a66b4828c80bb01741934d8983160bba285c461093636242854f35831615d469c82ee8bd3126c25c85e903f13c6e2b88f1a9d9b12846a880f103f11a0e24c857108c212ec34186890c9a3b32799cda1017d36360cb840908023632766c63f1d993c9e230850e9de710247794ee584120842769c4991e593a1e0558d349b133a1c25d460188f60d3a15ac4ef0a9905760e48575093605740fb816102ce36220aec5eb19c6180430382b502ba3462698ce231aa203c631f85ee81d715d469882ea800303c400080ea9af300b46bc4d7388563c9a6a1c4ff1dc90a6614c8ed297ef12846a141b385aa06ca2ddc3eb0b7517e60ca85f896e30b9c6b94387870e30825b6c1e516d92a8e5518bf6954b2a940f281e316e12a9655281e114fd301e5ed8c07160d2a8e4f78a7d03c22a8a4f7c1e513dd3cc60918ce705d1186632c86189e5f052c0778007014133c66788f1297e7107c198804f0ce52dbe5d08ac903be2fca4f7c1e316dd27364e681e303ca27ba796ccf11a3127564ea832d13b9198e33189fe990f0ccc1978c869c2b062470a496388c215c44b14cf199e2319a331ca0513ee27244f1866313e1220e028888296bb01340278b5c9e57099c13a82649e53107c64f4f27884610745ed4f25883e10942158c70942f13142638a169e47131c2734cbf898a139a4e6c9cd03c22722405c2971015301e0ef8c069423277c5088a028ce700bc339819c80ef1a140188076952b013c0268a9497d3013c0268be89093108c67547ed853232fa301c7ed109117b609681c90c0617b47114f2183120a847894bad95a607945d64bf795aa2fdc0ef8bae8fdb0a843f64f1f852e0a844064f1d8392388a78dc46109753c660c481850fdd39d614b82a1101138961978ae898d70a8c7748e2498cf15d425c484990920a543fa48bb907a0a5445d469588ee0e0c1a741659cea0594159435b86b6319c34a836d06d231aa6f6cded1d493c5e02881a49db303e40ad433580de118427c8107066934b676c8d2d0945364e6f68d9284e703fc1394ec59d8a0a6c14e87929d8b1acc15087809d2f13ec14b8a408f6b014476247838f6a0a843c147b58f260a543da41818302039c74b4e47898e391a696c5611a591fb614b87ec9e2b0da45794f138aea0bb2788cb2104822e3a787c23f167129062b98a409e1b0a5c4064f0b91d20a8440e48b789f213ec45b4d9993123662784c42f1cc13c1e225832489630fe42584f058036005c00681ad195e0192781c2a111bd22ae0838105115508a64c482289947328c35982a10db91c8e2b982ed0c161a64746850f09f21c8a726c1071c993be6150829d0ff93b7e2b9857511d112c61fd84b0990311845288c81065e31b22b3c5671df23b7c6664f01801a003c05b4ecd89f20c6476683c09dff11e40ec4efd811605fa5e0c2a117813bee00b83289df311e40eb46938b161a4a77bc6510c1d2266245848d11313a9e08284fb1d4d3bd631f860e9de7006c1944e13880a102c2584bc1820e13e40c4857319de2f04305864d0d32384a65fc10509f632fa778c29b0d650e761ce864d1b393bbe777828c81a306540684eef82e60b3a776c39d1b393bae27788969dd3065c0cd82869cc3110c23644ab895639826d3cda7112d258e4b18ed49c9b06247264ee58546069c7724ee788c23b8a726c0e71c993b96111828699fb18fc67e4ee3852e3a32770cbbd065e2eda4b1c4f90c96258a63cca3918f20ccc62f4edf810e076227ec0ad021613f276dc1071781170e30085c285631464158463d8d3219bc2708eda89fb0c6427e863c9dbb03346624ed989da225a65fccbf0a193a8615b81d6966f2cd458b833113c92cd659b8b351db22f726d2c04f0642369403949e593ca3a8276dc53b0aa6143276cc24104922e3231ec63d06fd22e6150829511713b5e15182669dab041c7684ed3820a39d2768c3191d9f13e41e04b35966e2c7a58bcb35162d3b360b5837e97670ccc1988bb28b1f163c0384ecb807a333a749c04f1d26378a764c0d302213b1e27d82990a1d30b62788432958330b45648abd06ba2b02762c4410645324e1da83a9169a03346494c7b866231ea761c01900f13b066038bfd065a300275fcb0715c20cb45754ebd805e) (ReplayFast.packedGroup 6 0x1a5e16c82ca8d13066c0cb819902e605d46b4464f8ac2152a313c3950a7e006c0098dbf1b1a0a3c313864f0dee1dcc70a87668c9f193c35d870703161a22327c1850d2e193c34486d28d2f1d7c344c4610e45193e055864b812e34d2313c7330d861c0c7a6873a8597066455142c98336066416482cb02ea15844b7461d82f208222ddc18b1da5153e1cc820b073208341cd853f816a12bc4b743998a7e0e64108870d081e1004010801307260d4c2a0c31506b50e6629f870d07321af404d84010042103c0cc801309820e4438583151de60d4c4998bb51d7e0d740f08aa88a7f0e5c254438d871a0842254c39504210cee2b6848b0a750bce2548208843315cc6d0412b8a82153c29f411d863218ec325837f0ab23a6208bc4c7065e1104213803105e601340c8823b04d61d8c2ee85db0bb2189c2c9861d0bea199471d8dd700e60c1c72e8219093a0cec055811d022e04ac2dd43098076388418444c9942e28742648a4e8b73110434b45b79cc60ba22d9c5751a0d160e2c18a290662313a2c1c32f065a28b228acd391e25144e0c48ce71cc9142e213830888230cc4615440d958e0cb455f440794420cb451243ff865e0ccc61c41619e5a1a240b08cfc866b0dd41cd4301939a284217fc33317fd0bf6018876c85f714542898664804b13ec14b850c804704a41ed8df2803b0624789401580461bec01286d5030e00543b08f690e1e0e443ba873f1a3201bc30785a50c25005601180250daa1bec36d8e010ee2007400a82fd05fe1dac39f807900de0c643668a38804b008c36d8e010ee20bec17e82ff072e0e4c3aa873f0ec21dac19c831918be31dc1b48ae28047008c36d8e01082200741ff840d05f6101c00a82ff0eca1cdc377802507320e443658079072a1d6c037874b0672290c5188367148d0096206840700461b6c1ff84110dde1cdc70087650ed239cc2308025003a0bec00a82ff00f20e5c1c9874b0eb60ce46468f1518d1009636d87371ce638043b282fb05fe00941cb83930e961d6c19c86fd148a0cbc634402585fe1b2c3ac806f1489008e01180250b6a182c176c2a10ae63762012c6db004a13bc08382fb06020a8472a8e6481fb106c2c18660804b0bb419a8015004a03f437f86db05f60bfc1808e010e3e0eec26d87170a161afc1cc83970e4239cc38c839308c20f6c38d83391919142e327871b1ed20e44384850b0e410cd617686db066a1b7465181070db60cd438b85b31b021afc1cc83930e42258c38d45b38e2e16cc2db85b90c9619f434e871d07221c842b88f50866b0bec18084ef1ed90bb617680238db60cd400e8015004a008c3bd86e6866b1b94700801d002a0e5c1ca80791ce60cd41c586ec85db041c27c81890ae60a7c17d830105da393c30580e30d321b44286450b8ae2142a379cb0d165208fc59646d189b60eea19ac2fb05fa0c04397875906320cd436686f900de1b4437986d48df30bec17e83010df61be4379c46119020f1463e46cd85fa0c0451e83c514750cd6366876f0de60cd43b8475988220ffc20682fb080e0bf418086ef0ed61b2c3b4876500de11845258c808e5f10441ff840d080e0bfc37e83190dde1dac365876900de118452246fd85f60bf417f8c788c9f01bc0558187020e3b44684864e8db71cbc36d877b0eb11b6e1cb86db072a0e2c37e472f8ef60bec17f8375004a007401180150eaa1b9c3978bc10e951dee17d82ff06b51de618c8bf6897715d425d42cd843e0a1c142855f05991db674480748ec7110478b47479662304237ec7790ec61dec37e876d066a1d1a7b6c0f907753dae10f826094970f145254e0185fe0c047004f69895e0bf417f80b50711055e0b9815698c331b4519833118c1329e05a8ca69d7708340ec4eb19d76099a5dacbb51d613d9e1b5835f1365263e1b9898e96870ddc1a14b15962a2d0a792ce2f051935ce7928d73177210645db40b185ce02c4046817e9ecb100c1ab421d898e0872708c41d087a38427b1ca8902962c7a423c42b108d086e263823b043533fe1998cff1c892d0e5a18bba9ec3005c0078dbe9ebf0e042294f5d811e11fc0ec4f5b880a0ff4236498f931e0e0418a800d001e37341944c6f8af231ba598c23f04922cc2608cb41047a30427a6c1851e26183c2d2818b0156025c05f4f499a2e02f2793c4f91e4d1ebe14a87ae9e77134c1194df3813e37ca77ec2b904653b562468c66818722e441c40bd817a0584061450f8ae2182c30686990cfa3d2428742cd82e60b3265bc0ab196e35f26c5cd1b024e362a30bc6170d0d3b2620e83330c493a960ea86e9810e3bf2373c6e90dce009a697cd2f1de220a2697c29d05421ffa665c1891a5d1c7638b86b30e363b5438e433d867a249260bcec902fd2ff6204840108d92d0e58a8c17047a2d0a570c423083a109c64f46ab86721aaa552c48d091e243a4d3c40307f611b24b7c1991e750886110828492672a945fe8bb903be2b822bdc57b0345220e499896f03ca269a27ec43d08c9119e25084fc843710f413584670ce232c42f881a5000a086a03ec19300fa15da34bc191110518f62148ccb197d17ee2b7848b1e9a03aa1d2c56f053a33bc305863d0c11085626283a482cb0a4c10a84fb0a32059434b8ea482cb17ec2ff81649eb304dc0ab4f57888e0c92356c6ad0a7504fe09f852d0599)))) (q (q (ReplayFast.packedGroup 6 0xa844564ae39e062062459ce7511652b6e3e386970f612b660458e9c9457132c5154ac7803e0752424c9ed02fd10ae213842b10922f7a558c42d0a863d02315cb17162a27943158b17162a0cbc4f24aa983a60b7a553c00f062914ae10f82de8a4f0b8c2b4852b0a4d03d607a80268903157c2404a9d84ae0a92547cc33144e0cbc61d4a59999a3a92527c7271af5290e23e8a428903120427f4a4b8a5a33a2088c017022129160bf827b84f615a2521c2bf03ad28f6291860106b528ee27f8568945b2e8c5bf82411621275651689d50666389251cc71b064d285e5d08a17167928b656c8adf0662274a19cc3db0671149e293841482cb204c0b28806945713441dd4a2983b628462018a108653112c19444ff8a0213fc20a4a2583b628862058232943b11ec2b44a17847a3032508c40b0a05283e51a8bf318c528365ca8b9f065a2e5a505cb1513ca0ccc59a4111803e044206dc17f182e044406d83ba81a7034c0a8877a8ebf1d7c0bf49ef939e2af41978abe914b018445249cd810e02da4b7c38119c9258e68780ee9173321445ace95146a0cb451f48a98062107474942ff941622a417f8a0c91530cb41978a0e8eeb027c04d87988b07160c3ba8c4a8437142420d821a908f11543734803848636d23bdc11102fd133606684cc8eeb31541998a2a8ee730a41248b3a8c2f107c30b8de28ee3092456b476f849218f23b6c04d087a379a3b5c24717611da63fb82a110e11d9e544850915191d6e3ad8a8b08322a223adc41f084a2c1a116c13502a90436717822d021a1d6a3b2c6e70a891d861d982628ebf036408840c391723c34061475d852a22d23adc28b088a11b23acc4291c311d562628db0845f134c11741b385b606cc16f46678eaa199c57581df1801199e0f081e5154d0b1e23d835683bb0b1c0ee41418a460502317c0cd029600cc1fa85a701dd0856210847105ee0f14262866707ee18bc32382148eaf29ec5ce814b16211d565408bbf03c62dca386cb79150e078c5eb4139827604e401343d78e8e1c34589434d869a14a41eb8388870f15a438d83868ea710ac7654751894a08223a7c1fb1eb9017e02f805b02fd1d2e161817e8e93109c6894743848239e239fceaf11aa123c47546f785461bda1d3c4d1074d1cee38d83288e6f133c6dd4733805e22a233ac02f0ce91cbe00f81da8e4f00346ab47258666211a1fac6210c860fd22e1c42b0486170a391c42b046e170a329ce3306ad08561a28007042918de214823f1e45170e7658d4b1bf90f266fe842b1a963b2a1bec0ab0432062c6fa401b8312006a1b7c0ad0b86356219cc12906720dbc31b863b0ca60df42aa83c88e4302ac668471f9e22092478747059616077c60446c7872208422f6c1f70aaa35622a0ca7b159608fc558453f84922cba200cb6b03c62e3a0ccc1e317bd006e0838e4e802714fc1c8853f0036004c1ca8401062a06340cc87490d8e1c1405687190ae61d4a0ccc40f00420d4c1ad401b831a07bc254871f081e00841a984570036100420481990026150418a832906b61cac2f68ebf1d82077c751471f831a07bc2008021081e0664009871f06a608442a084c1062a301c49985ed06ba0dac57945ed831a1d243638757043215bc3038d3719c6078c7114541881e00841a982cb031a0b546af85410e921c9c2f6874e8a83004c20085408e3f06340f784a88e3b04dc0aa471b80c2306a29dc56d09c20a7429d8d611c351c6604b84d68e2f1bac0aa47138e060552387c48d19e1153e24c854e8e1b2ec41208b808e1705ac091446b80ca009a234c46b07da11a2225c44b1e851c260dd82088e0f0a746f68cee802b00547a94703802a200a37fc0151a891bf600a8c6a8df7005469646f9802a3c1237bc0151b3112ae00a84aa8ddf00546d346ed802a2b6a375c0151aa9128e00a84a28dcf005466e46e5802a32ba013c015004d105600a84148dc33d1c54646dd83c62d9a36dc1e103ca2a3a369ca750da62d9a36aca750da7078c5ab45f98196131c2fc46d197c6077c54e46cf83123cc2366c1770ad11b2e0c582f08a7b15bc29e44bb893612ea364c5711e4d1b0e29185448d7f107c6ed4567885a398223cc5730acd104e0ff84788453104c11446bd81ba3bf235dc41f1cad08860868220894b00540f7818d09491ae60198f2e85270a4c75345678542393223cc4790acd08a627f82288d6f15cc77346b58662369234ec2a11d6d1a5e14a8a588d1315cc771454f891a3cb229fc18d03de084228ac20f0ea10e665f08b5b03c22f9a155c457038909be2778b3284db0aac136826f0d690b267aa82d8843315bc6c44217815636820d9c0f902a906362a783970732153c1ca801b002636fc344853f032e2ff40e2828f031a06cc3ae86f7015601bc10c8772836714fc0cc81b30dd6062c2ba8f1300de18346d0867d014627344b7849318cd06ce0c585750a2906361cc854f072a006c00982c91b7e065c3448bfd038a0a3c29f819b031a066439986b70e761b840558499031615d470e8cf11e263684245860f00da01a43a185a50c7e06cc05f8d7d0e4a024c4f781e503c610ec16b8b6b16ae1c4c10b857a8d1314fc36486cf0d861ae40c48d8d09320a3c2d984610da5189e0c58f128593153c1cc801b00260e546df819b0332189c6c682a30d121a5c7aa82e10591) (ReplayFast.packedGroup 6 0xb0c7048bee9bcf35c4792854c9bbf3d941924dd98a560b826eac30112660cbc3334c6d848e375256fcbe90a511dce4998aad0602199c3b98686879b34841048ccd1e0d04e609c8adf160e0d9c5804139827231c41b48c9a82730db41b58c6c80cb019409c40df81be0f32329c933155a3b2418043cd811a0f343294c37955a0c041988666980f34840e24a21856e28847504a239886288c1988c36943710645ed842117b9106620f841b08322f7a294ca1b140608fc52d43cf9b4634040ed8529079d2d5e230850e955b301c5568b5698ab123c62a4aad955a301a6ebc14b07c92fc60bf80d917e128460998c3f142228726e7c54d05b214942a24dcd83ae2a8a6b0c1e1155d2fd60f08bf48b53188c2d44a31946a28c41b289d2845f1b8452f8759153d08ae115822e90bf025c42f4ce7808a39bc0aa8ce70e2530a622681b4939b35843594207840e27325c0c359170128f61ac8a3c842b0d8410a4617865a185a3aec2a10eb92fc60458c288e1302d438445158a2a004a09dc01702750436267810c89cb106c272436f87d60dba2dec1830b7917e612085f88c3b15845f84497892a125c2e44223844613fc14586ed0c3936ee74781791b1d36c66c782109b4f069c3a84da5836e33341084d99801e39226c6cc850ad1309607b80f3004d2aee59d8c2502962aea6c2c72f0ad131be0d38210840b08141084b418ea208423b9cc6f0c291dae3b98b410ed62c4a5a0c243048a2d026b4c5650ea1358615087ea9abf06dc1464d598aaa03aa6abc9ed02a931ce27c81071cb20f025ddc15115e92ede0088ec295c331cc5708bbb08362eda6aac07f0af5352e13c82bb0ad108ae171822a9a8b0e2c6a640af815e28e250ac32d14292b6e56d878681630444058491192222672421c8431c2a1faa699c0d91e75314e46a884b1a6621aa607cba5181e08fc6294d418a1e0072639cae10852107c6394d399dee3b3a1e8c13707a133e604c80bc8997384c2654cbd997a1d8a643cbab1626052c53e414180320502632ccf9146a0db44e9457f8afe321c632833118e51cbe23e82c50e5e3cea4c6c98d117134b645c81e513f1344e1db854c89cf123c27345478dce151a525c2df04a2292a688ce530b9d318606b8e66901f292c7ae8d408eeb1dd44074c4b917227544c6c36d06d63182208c2e31b46312a203c325064e100c4c643ff88220ffc2034d0f8ae602a438c4d09898a03f2356c56f0d5914be162852e941328245174d0786d628ca606cef9181a1aca626c7c705421e1a618c38106b5287e04b8602882330c42088a1e812305e40484015802a0552617cc2f189a0da41b58c44989b2b241b38ac495a32b445668c5106da3132293c4550a4d33f626081c499df1f1c438809b16a533a64118bf70ff12ffe5ff826699cf05d40324ce589d613b420a4c2f986630bc1b68abc8a5f11f42974cdd88a633725bbcb77150a078c5e84cdf895e329c05a8f3899bb0c94738844f051533466fd8e510bba026c7424ccd895e02d41044caf8ad2112c2814b7d89fe0a1a0ccca8d03322df2274c48b1079138e40e848b10410fc627483f109c5328e6cb8cdf1af903d607d80f4990b07fc77f4c818c1a19f463ec48b096d1dce3b98b9297df03641184b8595762e4c0f28c268de71bcc5c2823d04922fba5d6cbad18b531e656f8bb703ca31c263bc5731b0a388a423c897108d31ae15f82da98d3074416f42b984ee0ae40bf4c63993e07945844c5f8a722f52610c4af1841315604f81ea890315942404c4f87f2344206ec2311c26399a06cc0d901b92e165c28b7c970f2c645e58241170d11ce2638472989711dc1a74a1d86aa11de23b8a1c98730a847784c2b8702373473f4a3b85ca28ea614c2c31bbe08ca295c2670a56098a09fcbb3027e36ba60dca110ad1305e2b98c168dff13fc37f48a9865a22a21bec3eb06f9305e1508eda96df0cc45b740258ae60092384c4af0e110d36253834c889b067c226457b832215ea608c1891c9d1af613186bd04cd1bfe77486fe981b0a6c40f49bb91da0a84410481185420a5c40840dd81ba05fa49fc93f06ce0da44a2493f93760dac49f4c098ade38b46774c019802275c1ae89de98030dac1af8a46874b06241d24bff84c60b4c1194bfd811a0d425f8c2bb0496399a5f2c2e11b220b6a5f1c57305d52f861da83b31e550b2616482e0977f094414241398e0604e2226c92908992e5e11682da970333941ad4b7f88361db2048c17301221b9219ec33d05b91d7e35e875e8ef72bd43bd413b81221c0c09d82de8b1f00bc2c745d7887a175c4ce4b7b883e1db25bccbf11726078461346d18da22d9a5b9c2df05c2087c1674aad83c207945564b6f883e2dba504c9f503c228225b7c02f1d2513ce12984f2827304e416f4b158dca2c525b6c47d03ad27ce027804d17c9259e0f181e512cd16e617a85b8939f273c4f981e5144d2dae0f28c3296af2a240f18b7a948b3144517833318b50bfe4ea82ff03c622e213dc27b05ca290c15e8a4484f70b940eb8ea508fa09ea598c325064e0fe46e74aa196de2a840f18b6c954329ec0f08aa0965f075c0ea83fb154d1cee5218aeb05c6112c57582bd0e752cb64fc88b903ca2752594c8d709c2236258ac4450a052bae0eb81d508063bea456c8ad103e0a5c40344cb8996134c13248ad852a)) (q (ReplayFast.packedGroup 6 0x39b4600847709b613d41528d8f025a23a440e80cf11c504b62ba8e1b0c16181c34c85ff0a1a230c473812d10e105761cb82d501e6055409b8b8102b9147616a80f30c3a055409b8b810f560e5c0aec8bd11aa234c28e815d041621aa3d5c0f302aa04dc099817702ea0e6c1ba833906ae39b4201840b08ee36c428147738422080610081c48c3b03cc0aa817702ea05cc30e8773041629645504773826e04cc0bb81730c3a0b5c16a839b06ea0d5c7368403081611dc4d38e691bbe140c1ff81b90509187616b861d07361dcc0ba8133026e0dd419c8e6d1b621fea3b9c0f302a9187616b80f3072e34bc5c081548c332b640aa433984b6336c16a8d0084b72ecc1c58e3081ef186466740f381ee03e407983b5076e254c2a681511a02225c2a285631cce096c1cb83950716300400b808901b63b940dd80130a8a10cc3b28cf50421096e07b83b7075a32b44a988970a8a158c2908d0b1a020ed43008a1d06ee0e441c983811d06096c0dd877284b71a8c10840f781f2218c07b82a505ca031c1db80ae81ef038c09f80f904b6218c1da835b01ee03fc14787ab045e0ce447d87cf0de6209a19cce1b06722d5c41440f784b6004c43180f9054a03dc1db854d0a8a02441068a4284b703e4431825b01e60edc2a685451a1618746af82a484b7158c12d85448f571acc3ff88870de61eaa432c4610e3d218e07c813f076a344c16a815106b60edc69788970a8a342c2b18c6115422e0c52181fb03fa005c14380da90932ff40aa48459b82301a421cd8f0a051dc60aa825702b11d2e06380ae8e57337c108449b910e026c3d443c7838206ec67e41f5833e07d2156c4c70196258a097c1071b01033e0c484f90542370a041c2a10ae213e424d80a9030e041c1f48f211b0e182c30786070b6a19340b886690246367404183c7019e0ab4034806d025d1c7e1508d408de7061c037857305423d3c6d046dd887a0852369cb950cef2dac55e465397063632315c21f03b518965308a7103c229722bec29b0d9d12ee34584ba8a8f3d9c6fb8938852b0a5414d888089ab36cc60342798ad209e426a4501848239f2265c053016d12c63db87e90d2e1e5223ecd0106e9113e4ed8b0106622b9a13dc0730cee266a057c397015d04fe1da8374815f070405740dd88fa0762057c13f054a02bc2a6839301ba083c05c81b7018a0ed455183d7089e2cb42a7873f181e14a456f8ec918b502be0db813f018a037413d815102fe02bc1058f5d01fe038c1078393089e0ed41ad8b2d0a9e08be40b833911a902be06e813f036e0a9405c8393015e0ed4117427b81ba031409f82a5041606dc6cc8e4305b20ae42588eff04f512c616c85251a163bba09fc0dd01f204fa126cca51a063a9209fc0dd04ae153410580dd04ae09341da8aa3027e0e4c107835b0e3e2a8c59681dd1471119e533877114f90b2e165854681bb070406e441391022244449846710c50dbe460886f1e3a236a160ca43082615a206ec3930582037410580c5036e2a8c575836f089f0a94227850106490dbe1518265144a2fc4162836e889f0a941eb8e71051910161708e6f17c90dbe4528386867315d460842c1872603740db82c1015e0a92160c0dd07263bcc1cb820b01720a8c160815315d62ab40aa841916620c040228df5170224cc38180471d150b061c9839714721cec0928aad05820b7c2a28511166237d451e88d706721184435815d11790ce610788b110f223c441388c5020a06241b740af864a39c420280ae85830b047a240dd81ba082c06284b106710f5e13b8ded02fd0ce65518f5d07260e5c107815b0a9a0ce4596835b0e3d0ce62a6815b15460a9418183a9165e368c19c83d704ee1d2a19cc20f0d662eb422784611086225404f83388963037410582a304ca03145518bf10726036410784cb04660b1443240dd841606dc31282a301b908be3338301009e194a06ec2691942031405c839301ba1b4c58b89e5166a2cdc0278073083216342be8cb10b9a267411786dd0de618ac1c98397018a083c25846dd83be1b72369c393072e083c2a78c3709622cb22a7c20f110e1ff444588890312153a258c27b1dfe12c455340dd841e09dc06c80dd044e2122312c2a5041606dc3698b2d07260e5c5708433046a21143128ce702aa2e0439548459dd6342c2a28455147a1cac3734625965a083c05c873f190621146298c6517d2189244dcaa511fe122c47d46d3849608d465080b911361b4c61b8667155a0c040288bf308321db403981990e1a16342c88cb10be219b41d48b4716ee32fc66b85391c8e2e3a369c0b90da5226e0628a4314b221960888c8518360762369c667155a0c045f986d2908b31c45078bb88673219444a889b108a2284056833896ff00b45bf452f89a614bc2b448ab83220852423c4711e7d206e2a28d0b108d201e6008374821722ac40d810b100d367e21e81a498031b0c16385448e3f1cfc629444f841e02e439f871f175d112e225832a83bb0c94783844f03b9101620289ed1b3d28c66008a309c03109450d41dd81161b3423e81dc99d714240cc471f945e316c5f98c568857110410a41978e3e308c5ef823d16a9018e2158cea804f065c03180269907294c5eb8c8317e6326a6fec08d06a537d6180893306662ab2512c08b01b20b0c5124df381b20b0c79d4ded8116) (q (ReplayFast.packedGroup 6 0x36a414c417b822e00bc494804d0a3a05f40bd819c810b001c49481910396073413680850b72244c4c7891482fb0b9411a82a482f719cc2e680b9196a13f42598dc4822f06fc492898501da25fc20d8929087a001c0c8817b0ac605f448d802b130215144bd836d0a720b9c2c8837312ea0bdc238807f042a25e426c8969098e35dc08b8ddd117a2f922c8c8d908c223fa173c36d05c60b9c2c889751b5e259a2c8c47105ee03b44bf841b125210f40c882150a7225e424884d90cf2219c4b4451d81da107c4e0435d896603b40038929032225144df891f12be270c20c804d0eb2172c2e68cb509fa0cc44d5898f13660bdc03f8577019603344c884d9136d03b607681d78766001a076c177067a0554076856305c6151416f81d681db03b419e892081db070c48b8db9017224a4016826b038224bc6bc811b0b2216b4076824312490cf61da800684d7032c066892d09b224ea097c11b025d086e17b807f1c6902063ae880b1061001e0038081128602040038722810302040df826b0436246c16ec1e5123d09ae040821b037e245a040c081125e02044b581e5132d0206441800705ba08d404080371252067c0e2843d05ca24fc19e826b130a14244598749065a35144b9426b910608d40408037125224fc20e835d05ca094c4b4826b116635144b9832d1cf61d8a19ec88305ba08d449f83c8810324a421e888301020cf4492803d0caa172c4a4892d196209ac28e4749883a357216ec2e50ff5086e441835d000e24a4172874901020cf416e8943129224b4199821b153a24ba3a4c007134a24a402688830062019c1ae819f05ca1c8c199876d017201cc2ca861f038a0a9411a825704b219cc4a6874913091db64418007134a1c8c6e28929066600c4259889101361db245ec25712991c8e4bf81e5137d151e06381c486bb24c40ebc9a1022f07944b64007822e001c4b64117800e24c400381e51341001e1038007124a0b8c173898112ce269c0eb40078382070c44182e305ca0b9c00381e503be265c4c58daf03aa151c00f8a210e462642003c91d110624a4173833d129224bc0408945122e24b40d781e104d6045c2e5892b1ba237e449b862106ba11c40038b430e7522c612889ec914314244cd468d8d1a3142117c22f01ce212a440c881167d227617c80cd0bbd021617b80851aed22461998e1091032b540a58c5890e300cc016803b13a521be0c28cc084f70cc4027827a8d1b2fd45d245e9891a17a22fcc04304cd14766fc800503491216373854a81a32a2406883b514dd0ebe3a78aac81a3139c4c78ae905ea10942738485155a2b4c6808f5d054e0adc0fd8ab7153608f422085f901a22c241d78afa89cf139c1b283611601139e579836d19190f1e1248421098a331c321868d09cd0aa60ba851c84df02d413740dd81ba227203cc04100f1081e0e183c680b7016c103413b801e04ea136c2a904d9088e0cd8222821b10b4086486394960b82397c5610e5d212665e8e3a8fdb1ba40ec476f8ae215b4476474b838e362a25ac2a304c5108e026803108463914199843d0c2a384474582fd19fe32c425a81870fda2672389cb5514e607945914703846e04ca37dc7d10f1238543e646f19ec62f521e6c17502a901766908ccd00ba0f322dec0ab0b790d161e28344821f043c14246cd807603bc67d8cce8d2b07ec0e24619955a147e333832d126514760b9817714b1129e5f381e51525104e128828686730c4c0e8821f0aca1584777411182221ba2189c01f001e07443a8428d812212041454289885a11b20d7c429005e376a0abc02d0edd01e602c807882672e4455c81e5184504be0a5800081e73d243134019825e00642a281b7166603cc28f812d1a160a94737828c825f03cc4a980191666151428f812d025e2db46858e6f0511009e2098886803303cc013820f072a0064097895309de055c69781551cde05dc7528133054a2a820abc02707220e5407983ab195a21241d9835a8267009c1c8839501e60eac656884909da083c00986fb09de254c24085690a861b9c0ab81af1bcd04be10680268033004c00880190e2504b66ab815a804f03cc09683930716056c0aa817502ee04cc09b8131025e0ecc44b8d0b0a8a28745c183890422333401383130de104be0798155026e05dc0ba812d07260e2c097835b06721a546d88a10825f03cc0aa817702ea056c16b89531cde04b41c98013071634bc28e840307f6102c25385210eca2fbc36684db09ea140c30c82851b4a11fc1c483170e0604bc3c487d10f9a15cc639412f8316370c174882911ee182c2da812e8e071ef44688d9311ad1866079815502ea04b41c98d2107120ce46d8451d81e605540ba815b025a0e4c1c58619187e0844137c3cd194d04b628e82d50e96151429086190ac6342c44b826f01e605547378e69025a0e6c06380af05130a24188c7fb154104b63a58897025a1474079815502ea15142908619072e004c10882090f5606a43b283110e051eae0d582088e970ecc096461981e6186230ec3e907ce23d228ec0f302b506a60d48210825b03cc096815a82bb1be4152412d8f5604b428e82d701e605742a182a505ca2ac417281551cde05d4063820b1e8a296417f415d8f5614742a285630e9504b628e828f05ae0b54079815d073605541ba817502ee04cc09b833906ae) (ReplayFast.packedGroup 6 0xe841d5893c80770d3449a803b12820c2c4a3434d876603de1a680f706ce0ea449e4367869a0d9c49185cf07ce331c32485d50eb2249a1b3c3b501ef0d3449a834d01ee00f449340f78b9e109c1a6894712820d9c07b8ecc869b0d342e784d3006e10841b58ccf0c36196c1e3434d8c5e0ea435f84d30b9e0d344d7839f0c8a196433d89b0869b18bc269834d0c390f1e33d8690869b1b0c1b984d30b9e0fac1f3816302da05bc1f4834d11de241446d836d0912240c4da897d041e0f1c3ea811f10590d361b9898f07d20d341c883930dd61bf43e687e109121f7237ec3e90dfa23e429c86908dfb026442d848910b11bae1b98c3f076a055230ec37307d60f9c1f4861d12020e44246890a8c5f18bc26946bf8b9e134c1b283eb132618c432d8ecd0d2307944be462d87d60fa43da450b80fe0fac1f3850a89a718b44d483b512c200cc4de814b09a5142e1b18bfb0a15134e1da89610b9e0ea44c189b9049238141cf40df87020c9c06f84d28c5b173c34889b9073e191c30d862d13791a464de85cf07ce18b41b4861b0cb60f8c0a583ad12c119ee1b68ecc8cbb26a4317c1e512e1142e1f383631afd0356213850b01aa1a4218dccd30635173e2e789c48a5b14b469245cf8b9e261a301c65707c50c761f583e9009e0cbc18e45cf83ca252a08fc06f03e6353c08f45939132225424788a68b1f142445186be8a47189c77a8d7c890f062c79944859452194a236c8cf11b21ef4055856f09ad11566408218861b134c65d4279856e09e2101cd7108aa1212059c203042102461d9830d072e004c0488395071615342a28765042206ac40d80b3064d0e9e50f8782868b18940f181e516190a3670789c881c32d4458f81e514dd02ce00b8b83016502461ca80910e460c341c68e610a4a0e2c07081790b1e0ed40e0826281c30c342368449071a148c2928e61072e038468082c7001e007c5a04111895a0842070c30d01221c8c1cb8359038607042a6846d089210d41c685251eb608d400c8531076a04445ff8263019203842c98301154222b43c186030186025c03784870c4a36d42e740918e460c342a28d0b0a421bf4391830d072a0e2c1b9854d0a8a342c44b839700261d9404883b50d8605e41d384470892070c21a852104d208d400c83590a620a8c18786ff050e0a3403d8ea103de0d142c945ab979a052c58d45939942164c5458afd0c7a2c2a2c9c593192a29346208b4b029604bc1f286590b55164e2c9863d16422f243178bd68b271c4c648862f19390d1665083450b2607944f189fb13fa18bc4ff45939396275c4ed89d9115627821a2c531068a121c2c98a950dd60bd42e7818f033a172c65885770ec6297c0668a988b9f1cbc5418a85150e22ac546459383ca1cbc5ae81a30bba176c2c9865d0cda173c38d80971af21c4c65f8b1a8b9f0f9458e8bd91c722f321a2c5310b9e1cbc5ae81a30bba161c1a2867b012e09ac3f986f310b919ee3e287e50f2238543ee434595062a141a28a868b9f10940ce81e50b96173c3758cb10cf61d8c2488471152d1c6e38d8757033a07942e58a951c822a42048c521061a0e5c00986fd1ce2115418781b11486024229fca2d0a7e1c4c11e81328a7f08fc29f471b884a1c6a397cb6714ea2d8c5b48b5f16c2108442347238a8a14942a6801905b112b625687aa8e3710845d1471784220a8c6dd46eb95ca2a0431e8aec82231b2c5c14007800e0442374c00717751b2e00386e88ca7001c329424d800e0932160c007058109e600382788897001c22543d7800e0f5a15cc007057119ce0038df28b73001c6f6452f800e14ba2d6c0071a9516460038d848b1f001c6994569800e1cba2b1c007195d036600380d888ef001c23b451d800e1d7a283c0070ef513f60038a3889b3001c51540db800e036a069c00701a50ca6003832880bf001c02f4387800e0e1a1d3c007074d134e003871a89a3001c38b4407800e3a921c7c0071ccd0e360038f4086bb001c268433d800e3d12173c0071ced0b9600384d285c7001c37542dd800e2bd2148c0070ad105fe003817e84db0914389426b812e21420f9c1871a7507c60c487ae83af1ffc1488808839b0e0420341cb96262cfc0f28a66815f001c057411781ce045a0bec38f071905ee56b8bb103ca31720bbc0070fd9045e14d8b3a81db1aec2e8866d0486142429c83f0810b14243894007810a001c171817707660ed40768267022e06ca076c007076a0ecc04280ed05c6045c16d89a312aa2654636899e822f001c1d98998810b075c08b8085138607944a44085822e03b404289bf01da07944a14085837e045c04282dd122d021608b808502f60cf44af81e5124105ee28e800704923b842e8866d1c9605ec0f283a9136d05ee00383a91275021608b802f1252013428e808502f6038c124858f1bc20d740f2824904d636d20bdc0850a0e05ec2308331022e00bc494804d0a3a0a3c172817d054a203411a858f0d96182c3268d3d106505f608b8007076a24840f2835c810b141c08b802f1252147414782e5054a08d40ce85cb1962267408280850233332c7324085925200bc0ce85cb196237ec4ce85f10a0e04640be84c70196140417886070bfe072c0f881f30109072e0ce85cb0be2140406585d10cda18dc6b28cc482fb0464494802f033a172c658899d0a0e))))) (q (q (q (ReplayFast.packedGroup 6 0x92c24d4009806a0ea403d83b3076a34841e38ca1044a00245908a0317be2d9c2628191009a03b406682f900fe38dc4ad4009876a01ec1d98035078e0ea41cf8d21044a32841c38169071a10645988377131e055c03f83c5068218c432d83e30286052c03e8b27009a10f426282f900fe0f140048e3f068211d459c8635165601340c7858b001626746fd80c904d207bc5108b3e82d30ed403d83b306c6263c0abc205192103b64c78bc880fb2c2c389814b06960d8c4c78c90806b0ea403d83b31606327464a83b5169e033417c8bd7006a063c69083c717d6294c02687590b96190c03e8577198e301403f83c31766323a03dc07b018e01e203dc0ed07ce0ed4650839f07520ecc4c78b3106ee055c136807b0e2603340a5834b07a205a403f83c507ea1d3446981e50b2e086c502806b014105a60f28bca80f705a40f284c505f227ec58c8bc7019a10846908b5f032210f4026833f0bb60fdc2c08dfb08de2dd403d81ef03b10cfe29c865b1bad09b61368a8302d22a32136c26d0e262bdc4f08b09019a0cfc66186350c622b2c2c585d50c8e372c0f08df108ce2abc09981b7056e2a7c7408b2e84db05a40cd83e882d314e41e2833f0c62196c1f0415785f2328418b826d0eb6276c5808a6d160a2a1c5788ee102ae033412484c5031e11c42e585d50a6e14cc6da85c70c86044c21b843907460f04328816884db0be40f28a1b17aa2c744ff8bd9178a0334262847100fe34845b181911aed03b61d480ed15f207945e640ed87660ea41da839f07420f9c076826d131e07945e1426d87660ea41da83e7073e0e84076807f08e207945e985ab0a722cc41bb83430c62196c1f240ed950a2bfc53589d9131e14e407682491dc22bbc56185d108e22b3c336826d0c6e0fc42308ab50496221a1f3c3a907ce0fac1b0836d131e2bba1f5caf906ca263c64443e787660ed41f3836106da0fa41f5819b131e2a0a1f5c98f15ed0fa64c78a6887cf0ecc1da83e706ca07944c78bc487cf276c5368b05150e123c0ab43c79b7a0fe46e043a1979e079457d439f885e18121c6cc9f03362d421c3ca4d13d6296c0cd8a52870b09143814383885210845eb436789020a1a00ac17500290d7e36d86d0806700cc53d83a9051200cc5628ac303360ecc1af403387520a2401983591b7a10c41af836717420db45ce436783ca0d9c620403387660e0c0dc81c306be00cc1b9838503ca2e745cf8b591732064436e403387060d7c2108289006636f41fe838503ca2e743ab8b930a720d2c71c82351aae14fa1c2c1e517350e0e1448c4107660dae1af8367988a066c5d0435f97462b2c0f28c488513299459e81e5162100f62608288806f00dc018803d13910d360d6810e824f049c0e485ec86971fc442b88551c2a212a191c7e70f8a1e445e087dc863b223c245888a8617062c6e143078ae6121a16acd490e410ae625f82908503014c1c4426d884a1d6429c8d10845f0ecc64e419b8072066a112ca8b14e22c2c650819b15f908165e48b4903371d642e985af0b96190c124863d198e0f74664417d8eb2174433685cb0c86092421480cd098a18f41d18bc11c9504b6121826c816f0a0c0bf40898e123404653401180220c74267825313da150c063819b018a38bc39b817f05aa0a041d580f7041e159c1c380ff041e0e4c1cb841107660d6c17f854f045e205a008c4cf016e0224008873707660dd418e825313da04b41c2838316e205f2096c253016e02240088737001a0ecc2a1812d038606fc1948aa10c323032096c0b701120edc1d98044816f0814129812d1c520c7426789ed044a03dc140827f016e333436340b7873633f4741817f05ba083405b4225897e0844257839a840b04b412982d9063a133c4f682770b5a12fc102817e840f081c1c6419b818a0362044c4ed0336133c1d98375063a094c4f683ab061632e411284a30ace1a9c00f80891d0638bc15c81c4844b094c09682d907660dd418e819b0a86133c12989ed075632e41838e31061608943a884a8863b094c4b282b7054a0c4218dc7f5053a1faa185c5430336113413f847719c90c1e255834b147504b618282d51c7a133c16b812c860b0edc0ad42b383de06343764003800619fa0fcc0031b5506f600185c082e3000c0b8416f800616220b6c0030ab905a6001866a82c7000c33440f78a860a4206fc0551af5030621686048077090c08d8e5a800700ec1a683e706ce0da400180c102960f8c32b865b0c86186c1d0868f06be26b406f89b881830d7c185834d01ee136c4ab83811ebe0c6c4a889611232108c7ab895c800700ec1a6836906160c1c001895d12c21a3c0de8614800700ec1a68369006e156c2ab83eb07ce05a40b1816d02de0fa40a583e30cae197c32d85e10af216c42cd861b063a18b434787531c4e0c141f783ed0646000c00280a101de03a406085a10b3a167c2da8ce30bfe17946c081f904720acc0e781e686370d7c1c08d4c837b15e418e862d123206f44a84307869a107401d8037065a0c6c183435f80760d7c1cf8dff0c421854185834d0ea60dac4a7439f86be0c2c1a6803b07ce26c44ac814b07c6196c30d875312ed0d7e1a6803b06be0da44d8436b92fa142c4bb434d869a197401d4367807625f40f289bc86170edc07b403b81ee00ec1db8922807703dc01d86150c86) (ReplayFast.packedGroup 6 0x81c06083131b460b1c1ba40c1818205a401e8449098210b473083b3004e11f4104817509de06cc55140c1838210b410384c11eb60ecc0138d15059e149423e8b79007a112410d84c10182004c216828f0ff604345be41698982030410841178932338469140c1872e009e0e081690182083c01e820b089211141d98205189e0edc1c980191ada043414382770696009c08b8318840b05a415a80c102d200f4221820b043611141db820519b23732102c25f088611142978aa282d3030401e8443085a082c063821b088a0ecc16783e101ee096412e83ab02d20b7c4078207148608141ad8393069d08161e7831882d30b4438e8204818313041cd803d085a110c10d84490182081c1fb8db701120c4c0b443f78182329c6db43f58b6a193434c83f186e234ac02783f083f310dc0fc43f18ade3d2c76780cf09f2106c6f1843b09ba19c465a85790b920bec330849d02d90fbe25e8d2505b101c603882e087db0164225408f88f2020a043c087011e0e22197c32f142a2862197c32f06663062098c47d073502367378155187e02344b78131081e11aa1b8c1891a7233021a3cd1b0c1a19f430485e50c1e18e42d280971d0e15d424680231daa356c6768cf9096e125405287251b960d1c1b843eb819a0f141fa860286d304b4117c19903ca3582096cbdf03860fa41b483a919322c2c1da822f0e26052c76e812d07d90da663a83eb018e35ec1b443eb96160fac38983ef18ea08bc0a581bf189204b41d48c991dba070c1f443ef87d60da63898c9d16160da42e183ec87d7014c02a8c9d076a31d4585836907d60f221f6c1bf18910fae0bd8235077d0fa62128f28877f0aec39343b9854223a2185c8770632385443d40d181a22c1a0f8c2a1020a1a2401281f11b2a2dfc732424589de152211cc53f047209141dc418389d220e20afc18308f2029c05582a105da13e460b860b0c1e0c2c520806f0c9a057c6848ece859f00f46278445088603da164c2cf0bc60b220afc6510b4a0efc0b5815f017d0ec663283b08323064421543b193b6341c52943a3874632cc37043a3849208fc53183b51565028e05181670d5e08221c2c3850746066411d840083c31c341d881e103ca2aaa1f3c53914010f9620d88a087c705d433941b1881206c2136c57504d90f8600884f2827705d42dc4021804204ea1e8c029192508ae10f828480fb08ac13f807c877308ec1238b0e84731c4c09982390a7d0e8e2a0838507462a321bbc09b013e1e721b5c4f702c50c6640b83191056077c41383770f120dac22a437783be209c1c9882310521a0c412436b88c220a218cc1df104e00641a58d1b0c1a19f43058699030a205c414882508c21b243418f1b1cea12ec69788230aaa124c3fc82b505a602d46c7874b1029077e0ef881706d60c64412436b841e1e240558377105215cc38c834b003220ac10c860f0c7e083467442838b46183417441df8722208a0dac09703d505de26081771a5e08d44598391000212cc28a820f1d7206d45568667186e10ec02081b91d0636f46df86f7082e0fec21883b507521bec023855f06a609942a2852b02860a0c04a809306d6077c0f28edd18050dae5bb872f03222272141c283151a2a143b3836a85073b7401c858f15fd06d60bb84bf116634bc1dc820d096614545218b2f05220adc0da83fb00861d820dac4ff08620ed4758417787721304106820f1542290c25f829107a2076400780171d060c540e283f9036a0a0c0bb43d195420ee4260820d165e0af452184bf05220e44107840307f636f418a81c5001a3c0405b81b4877308345c28aa31a5e22cc5978f6b043e0ee412f43cf86022a8408d8264879727444fa81e5145d0f1e0548b5309ae16742a88d1c8557067c15543c39872200414e8838852b0bbc68c826c83af0a540eb429b85361fd21d8cb0303be30120d8c3f9080606c45be43a3847629e201bc037076227dc0158a7e8743373c170438f88761d22093cce30bfe049a1a1c1bf06850e361b6834a86870ed41d981c304ce1dac1a186b286d7131427243618396321c1218aba868b1acc4008c17113d0d0e0bd8b850a122eb21a0c7550eb10a0602c8280800714d4001433f888e3aaa0dec50901a9012e48886868093012402581bc8463007c1898230857705440bf42778ff60a94617421b88060fec261420599ee0b9a014c4c1005101c65cb815a80530ea41028393038210bc2618449018a082c05c821b088e10d47ad89a7062a003c0ec8353076617e402182631b7a00a4006851d04d20c04550866704ca013c08d80710b1a32c46c1835f0e5d09b62b9856f121d09961a286251642077c5954225907223a403787e484370ecc391842f134e081418a800f0086082c06281d9080a2a8a102cdb7085e0c54007839b0986111c2228e61134e02246538cd906a905a61aa83cb079e1a8a0abc69b0eb104be5628ac31596066c53d40ed9a160b7a06ccbdf06c22f2a004c0091881032620c85d680fb0a4415d838e80f7099c13280d904ee08ca01acc7f192e0cc4526400986d62cf2000c3b5075201ec1d9803500122bf464c8bd1169609240008a4d0eb2174c2d7859900fa01e405c86b880fb0d8c4c78c8a80032f442148afd1696052c1248759198a174c06585af0b32307409780011882263c645836306961ae40ad80b900de)) (q (ReplayFast.packedGroup 6 0x3764551407b841e004c219881b06b612041b3852705160b94697807b02e606ca023c3950722083c1da84c11b7a05dc1d98033082e0fec1fe8eb31d0606e402382dd06a63aec076826909662ab4162826503c210f46cf8cb10b9619c435d84630a120362076c6bd0ff500a6014826681732e145218aa08117083c05c8ac10f7a233c4358aa10c26071c16a407980063032029c0090f89011605d8155024a05c2018c0511e15003e004800300a20842001c045115a069c147800f0062014c00185650825003e45681a7051e003c0f7818d043e0b341a680f50005014e14788ad008a086c00781a703b600c46c7800302f22efa007c1ef001d011645681a7051e071414788ad008a01e40d3808b00060b340ed80528117082c7414079834e088410581c501be00fc747822b094a15946c78e8303b50116456828f034e082c20183fb008a071403380df1b820a14115825104aa337c165817b15c62eb44dd8509039a1f1a022c003008a14841224053851e22b40298003008a13bc76b4053834e088410581c51af600fc6b4898880630a3c45681ef001e069c10d81c3004e076c130805d0446105c2178030808b22b40d3828f00060b340f7800f041601444dd8045103e1e1c40e881309c6062c22a85190a121ab2022c051077226ec14788ad059a122c0e5811b008a2b8c2578ccd19be076c6808403145e0a0419540458b763132001c28f115a069c0f7800f0416014413480450116071403c8eb3008226241a6805309ea159410f82531b1e340466f81db07f60c54048852b02aa04944dd8131077203b43b7848b0e262d145938b49169e21241bc800282631e1c40e881909c616ea076c115189a0df4571408b834e07bc0c6821b085e2df43158222808b07bc007818d008a07bc0c6828f115a350c045821f04a604c40768dbb185a0aca076c5651b1e05d40aa80ec826334041ad83751d71022e0d38287050a12d42b2817302f213c427781551b1e2aa45be4045851e22b410d81c3004e098c10f81db034e08840458e8f0aca01146d3408b808a1b92007c28f115a30346a1820b034e005c741800f0aca158461082b31d1e0a1c20b8173038a07fc217803104a23bac0aa8b72806322b413483990d1a282401889f30342374c2ee400f915a069c147820b0672003c1108da7115a0a3c10c808b1d06005c02884d5038a021c013813102aa14aa098c39b012204c210cce83002e014414784d5010e0ed409841a585a20b32028c20f189a062c1ca8eb9115a08343b4826907222b8c25080a9098212cc04d8d6b0b3a338c31d8d0503ee2fdc0288441034a071c65886710eb6378c55641d987be2c0a0e6c18b0432345c358412f815202ac4364117917e32a4434410388520d02080c42907d1031e08081030b0903160e88652815f356429d408d8d1612da031c1b7154100a61318eb1158e288200ec0070ca5003618c80e70695002600e802900c60e5c0638009189607341ad4009872e0ed41d9800d001200740148063011a082c063820f186e2cbc758822d07420f0c086848d11010036014808d0726114c2a34009803a02341c9839700120734192832707f2003418a8ac08013018c063808d00520ffc1da8063018e023401483ff003a288c1d983a9051204bc1b68008803b0e5c05783970632018c046820b0726083c55081c7022e031400e411790f223c447d818918ed03163038b5719c621ec71188f2805302341058393072e086c0628cdd1976005c0ec802911662a82014c21b072e0e4c062830d1bfa00a41ad40c5872e00a40318393018e03141ad83f31ba903161cb802900c6023406380c51d3e27bc0f28a8e818b0e5c057c06304160e4c15f4063872e0234105806310d60e4c46784a1015e083c46a873f00320d2c68d860719c6388c0e38eb9154102be10788d5063206247964063811a0e4c1cb80af00c62b0405cc3f31541018e10580b90fee0e4c40c80ad041e3b7c40e808d018e018c19b8bf90556045a031c0b9103e0a74057820b0726031c5da8a3100c619d406240b9815e0d6c05c80c7072e0e4c10d8027011a0fcc1a786c315420f3c5518c0d01f2218a05cc0af1ae6031c01b808d07260e5c05c835b185e0fcc4568c0d079e2a8c66e823504ba0a6a062c20f103220743fb8edf0bd102be06280c7072e0ed46508001076600a4046820b017207140578c0d046a2f84131827f04fa0b045568419053502be1da82890766083c05740c5872e0ed41d9808d041e22b414480af8752002409783650e7e0db413b8c3c80c7018c0138d72811b082c17780c7015e0e5c1d9839309b60b3c0db80c506b60ec40e08139076e0a3c05c8d73006e011404682f3058e1ad4067827a85e7083c40e8f191e7a1c3a177c0c7015e0ecc0e0820b072637d4177873b16590bbe06380af03820ecc6fa820b0726160c0eec1dd09f90b3e18c88d1019e235a163c3f3039a199a162c6d106be1b5215fc319041e0a8418588f711f623cc0c4857505de3bd43bc429b955a0c043338bf319d609ea13bc6c307260e5c300854484bf2f8c30586990049090e16282bf04c108de17b8d54840f079450b8243046e2ce2102ca5706da29420b4c47f05e504364e6831b053e0a6a032c17302ea0192060c2bb00c2309201ec6810cde0cea013c4c1004e05a41c5803d089210b473083ab0766) (q (ReplayFast.packedGroup 6 0xb060098764857f004c61242b380262df202dc00900b503d600980f4855700243ba429b802628ea143c01316290a0e00984d0850300242db427f80123b1213ec0090f0509ee00984aa84ef004c377426b80261b9a12ac0130dc9094e0048790849b002436c424580121b5a117c0090d8908a600487a8844300243c0421980121eea108c0090f09083e0098414841700243d241f980121e5a0fac0090f4d07ce00487a283cf00243ed41df80121f620ebc0090fad0756004878a839300243ca41ad80121f220d3c0090f0d067600487b0833300243df419380121f7a0c7c0090f95063600487d082f700243d6417980121f1a0b8c0090efd05be004878c82bf00243c9415b80121eda0a9c0090fd10516004877c827b00243f2412f80121eca093c0090fcd047e00487ce822f00243cd411580121e7a089c0090735043e00487d2821700243f1410380121e3a009c009002503b6124810281d33af40ce40df891600c2064c009042100c601180308133123c6044053833208bc3824051837e00a2017c32f182a304c1988a128047083401184b3072a02640178053103d00be1c8820f00a203b4308860b0b6a193434c8023072a0064017812f0ae603246ad81de8193026401183950966014a04cc0c9004500be028820f09661b043e387870f92062407480de80470e5404c802f05c20b64292820f0eea0144076860f0c7e0e4408587c70f421e643de87bf0ae6008c6a887c3066e0fba076cbe305d2062c3e3402f95463d7404c8051098212cc5d68b85005e02845da81bf036e00dc5d28e1116b500be2608bad038e107c01781e509822eb425981bf036e28bc5f38e170bad00be2608bad083e12cc0df81b713a22a4c0178b7b078e3ab204cc39101da0e54028856f05d6181c671860f0c7e14c4107820d021e04bc6b78098821f1ef43df87a11aa2359c78e83370f8612f43dc40ed80a2083c1c8820d019203b41ca877502161ef43e387bf0f421e642b980ad10de008c30387c3024e336c16987b88217062c0978283017d03b6064820d041e1f2447688531a1e21ca064c20d072201441078019072a1f2447688d9025e15cc04d84868133083c25988d903be11b43ba805380620624694860f0b4a083c02980990f8e026c446839111bd02660c48d290c12179404c8053091e02a401880510c0e338c30785a50c161a6432685b50c2215bc1078391041a042c1d281190192038c0a9836f01d30fc417c8d9c81bf083c3e040a9831e064c0f34053806201440294099831234a43038ce30062083c028809901be08d4151820d005203a424787bd10d633f405481c903e903a628c84c11a52181c2b786ad144e311c20d8ba11b96173465a846908ca14140fc40df8a3234a43038ce30c1e169406f848f01d21ab206fc391041a233c78e886a813300c40288099091e014e394872d11ae014c468409980620624694860719c6183c2d280990d5a03b406f82a301d3083407440ed80a2067c0d381b7184e03a41688391022d03a61078531019213846778b288193126c3d48b5310c1026604c85170a22154c018818900a209a42608d290c1219bc06f80e90a6a03241d58dc31956239a064cc9f025a2fb40648a5a81d300c4260812b17d6326c0df8a530706175a06fc4c10052071204cc03100a2026406f8535036e311206fc1b7189102660d68511006201440db8031098200a45138ba1188e0e441d983291866185c61d40538312037c66040318062235402980e911d600644288099103a238c4748edf02be135a074c8e301d2014a018c8e301da23ac048881d020e23a40188edf019e0bb408c84db0c16038c1ce83ba81db014c076838b11ba02ac2b7826b09ad03b602988e3003223ac074c8e90ad620740c387390e7a00c46c480df8c1618441fa404581c6044c02240dd804e0712007c00f1819028653e83b501be2ebc1b98ba708e201fc17b8bab06b20d0c4fa802b0396056c64383a901ba2ea42cb85a7019a37ac05080e90c6a01bc03487010015037e1da8baf1756056c643838c81bb11c43108deb07522ea206cc4bd01ba2db409e40b983160232045c1070af901ee5c68ab703ca307a02bc50906d1011e1d986188053011c1ca8391041e019c5db84c1041a00a402b8c2f0116353403d83b7005101ee5068b85154219dc39b83c9040e103202bc029041e13047418047072a0e440dc805706b60fcc1a9835118560eac1fd847b07a605cc03d828507c22a8a02bc395041e00a410684c107220c6475c88b306161bec66e80a9030e0edc0f9859d00ae04540b7812505ba02e40aa834a8173051c0a28adc80af0c6475c86fb030e02a408f82a1020e23da014c3910052083c1068047072a019c0458c2f01720c642a2830b0df602a40c381f30b42168c2da860d1a5634a447c4029841e13047418047072a015c01488b300f630ac1ad402987220e541f980d900ae0834023802906b6075a06cc057041e08347418bb700260b8c25f80d907c60aa41268261149d036610784c11af601641ca8057008e01ee02888b30a3e04e202bc20f041a3a0c5db801300f600fc6bd80df00ae0b8c114810f11622a8c161840680f7083c1068e83008e0e541c8807b07e60d6c0ea8eb11a5d01ee10780470722083474184cb03720e4466e84c108660e541078013103612fc03d83510e3a) (ReplayFast.packedGroup 6 0x8c4004127804620ca08fc0231019046e01187f2822f008c09e4115804604ba089c023024d043e011811e8217008c4864101804620da078c0230de903b6011877681c7008c42e40d98046044a068c0231129031e011883a816f008c47e40ad8046243a039c85f02a5016e12a828480a327a44ff8a4901da2952021cc7b148d00a60a5853903e1008e260820d072200a4021839500a2008c02f805b1d52275405b83b3076a2cbc06c844f045a01cc04e887d10fe0f6c41f409d9ada0b4c6e740738ade123c68684d680b7008c0288395008600a41c8820d0982026c6968177051e0c64037818b05d2183c2d286b10c2621d2021c391041a0774028802309820e5402f402987220834260839500a2008c02f802900862bac292833c8087010c01484c1072a0144011805f041a12fc6258b2f19aa0ecc685404389820e54028802301e2017c0e38391041a07cc0c7834b01c60614671860705d2046c1478a43055233f402182b880530e540118051072213040398cfd08a6031c1c8805100e633f422984c1072a008c078805f041a00a4754848f089e036408a83db021500a6039810101e213041ca80510046017c0e38391041a00a4259809d013e045c0fc8115015a388c698848f01a217ac1b1805b087619bc101812a82030e440288cfd08a6083426083950046017c7ae8029139e0ffc198817718762afc1b28c3480e703c4147828109820e54028802301e2017c0e38391041a183c30386090c7e338c2f2810101c60b84151807318aa045c71181f881e30064106814d0c1e181c31f8ce302b60e54078810f03ea359c6a88f1d02160cdc296821881e3056c028814d0c1e18fc080860719c608342608395004603c424786ab00be071c7ae8a431c46349410540f1872a0e4410680e3038e03c20adc0510722083426081e7072a008c0c781d5091e06246b181d701b2017a080c3910052130425983cb0202059c5fb81e7072a008c0ad818e82cf12cc01483cb0202083426081f5072a008c0f9815b891e315c0008a44829b0e440ad820d029a059c0e482ed02a5059e028856f1a520bac0c4828f19fa067c65485ef0c7e008c3bc816e82b7079c694818903a905360fa8d29031205c208dc4b300520f2c08080ad01a2071c551410191522dbc05040f18982014402f802281a312845fb80f103ed02de1e381c700bf37d40008c3680b73ad450180011d35010e02d805f016e30a201dce0b13c100d620c8aa100a60c0433385090d4900a61ca84c1006a083402180d1069606141068029007612cc018828f09820e4455682e9038e181c671831901c6025c03789dc81c707cc711818e81a30834014803b096600c426080d1063206241c884bf051e2ab40718bad05220aa40ad873b09ea05543b8807b14820ed41db86b313f208fc2bf40d1841a130401a804389ce3d740b3403b837e00a201ac029037e130401d8bdb07660ed464f803516a100ee26084b3006222e4260820d0722038c19e40359936066c1d48c968053130401a8b07006a12cc018802919fa053426084e700763d7c4ea403b806a053426080d0806b13040148043029a12cc018819914ae04e400083b3076a0ea45ed803516a2040401d4043805205342608043096633f42738f5f131a00c2021c223029a1304014819900860db410283b307a22f545a68e010235088e20b814d06da1304014819904460ed410283d117aa046c5a6422389820534273802919fa3d7c2598031098226320cccc4706da310a0b3c4c11559053601484c1004605dc5968d2119f9038e5d68a431559031e0bb8b2c81770a840c48f1301762d5c0cc40bb85420624789860f0b7e182c32686f30176238400c884d012e031c0b3814d01c6039c111834709de233c04883bb1dda236a063c6f30176238400c864b109902ee05d86f30e6a1cc42ba8719012a213205dc48b0de61cd439882a103123c4c306867d0c1219bc2ba816b011a319c2fd80af08ba137424b869d0b9602ec6e581ec812b122c15081891e26183433e86090cde183c2d28575011a02fc6338da10bf6117422c80950126125402284dd0232031c2e2424185de09f469a80c2844f1b4c019c9cf076a00ca107c20f044e0aca111c88904523d3442041118596044210ec2a106e104b60968a5a82fb016418d4039807205f2101c41b0b1d07c612082ac831b088c159416d885213320abc24902ad056e12582788237046c401412387ae09d41044085810a29ba090c30b0696025c0c6410591ae026c0bc40a181422e9206ccf5d01b10216042828880e70a5c34f864102b6080c1268153048a0b0c0e482ed0c160c94016c5fd053216d408281890ae61a7c27d812102460a4c746850d03e2032c026802d087a106c26380730b1a17c424b85c9043a146c0b6432585da182c2da8105031215cc35b8ec7024e048c1988391041a079c5fb81f48647126478d429782a6184417681c884070a5c0a941318c9e080a004c00906690446004811081830024098401380260302032c01300c90c6e0048d7a862b0024759430d8012293a185c00906ed0056009801485f300246db422580120892179c00906450bbe00483a68167002405942038026080a172c01310350b8e004871685ab002473142cf801231ba165c0090ee506a600481a8858f002439542c580122b6a161c0090961)))) (q (q (ReplayFast.packedGroup 6 0x31c694860f0c7e02ac1bf849f0ab20dec09e856b09ae024c01885a50d6201ac015860b0c9a181c06481ef01e2047469f83bd0e0e042408f83c5113a007411b81dd01f22c92034c00d018e012404b83dd02520e2c2de814c80070124001809b001a031c247806903b2046a034c003027a0034063848f0092026c064818b1a52358c305860f0c1204042fe85a50bca04dc44681eb029a071c25780b5199a363c0bf819f030a063c139811e8007012404d848d00d2000c15380c903de15c40248d890c1a19f425c84b7092a11840c5860f0c1216942f280bd017e18cc05280a700ea16342f081cf03d5000e0068069009201b4001845508c2204a001c06906b201b424680490136000c0ee809101b2032466681c7001e07ac23085e50d0231f2048c0030092026c246809105460b6c56a400380d203240368519091a000c04a8571091a012404d86df0dc6062c0b2845503da3cb4079809908b211746e5849509ba366a04ac0950091000e02487fb0006025623080b881231234024809b159101b6246804903160234230800a80d301a4024848d013615b40c58d6f1a5211540f68f2d02d6182c307841f0ab219342d280bd106a18cc35283c080d3003441e404f9db20072024c17100920e2c03481d48093003402481c9009e051418c809f03b1013e036800d0392013c00e817102be09fc29d8e1b0912183418c867d034e0c8c1c581d480db00340e4817100da0c64244804f04fe3562036c00d0392144428b81031a3e01b2027c04f00db07540b8806982be05bc34181a6809f0e2c027800d039205c418c848d01f23d6462c83d90205013e00681c905a208440b88319091a03e402783d90e3a040a027c15f001a07240b8853d0d5219f463e8461034d011624c81610971007e0c582f10c161a6432685b5020e34ac7a5821d1b3a144c027806d08b20c7c2d48cc8803b1acc00f801d012a2224055809109321c4438a80450aea062c60687fd0c4e085c2d9852319e20c1c305860f0c0e01b4034845d08b2120c326863f1a4601fc11183210c460bec1b58664812b0244022801f08c21152022c01f001a011200ec01f001a0074022c00b0de6201200ec091003a118400f809103160234006838b03e5007600f8091003a053c1c58886803b02442ba801f1b12183433e801d0d42218200ec01d1082003425781f5110a14643fe8c0d0e221c540488575003e362430385ff001a0b6c04a8c27036e028a00ec8410ffa30343888715012215d400f8d890c1219bc2f2860f03160034153809d10c202d46c881f501fe11540c08f2d0bf6117422c849509ba171c1128513008a007204ec5751b12183433e860719c636b469b81e319e5024600f8031025601bc105401f84421acc09788650451007622885d5039e372c0f44011806e37543338aad071e24ca006c01d09da0064013800d019209dc1d5801f00ba00442a58131035609aa008c4eb0a86004407b82c902ea027200fc01d09de024400c801f05b2368c12d8374803f02446b6847c801b007427584ed01b209ec00680f709ea0eac1d9801909de136c16c80c91b4602d400f835b04b602762568842803f0b541a583191a5e0ba46e1860b019a23da006c01d003213bc1db83b309b6072c568800d06321acc0678892803b007c06c85450a42225c68586c30a9a00640648dcf013a2ecc5c1801d194e005c7b082a309a9027613781e701620d5200fc0910716027400f8806813b024406880e30a9a039400c80df0122027421982e508fa0b040dc811081c706ec07140e58032095c6e740e38032024444b8dcf013a03ec23e875105f1037e1c580df002e0c9a06fc38b00320cf427e83270a4a0502068c6c3112e0eec1ae83d4819b041c2da86991cca039c06888870d921aca047c8111175020e0718097022d01de5a88bdb193e05b464b4029884200a2024c1c9091605c2012c0df0015006e342861f0b2a039c0a4814700ee012403a400b904226ec00581ad006215d4112400b801606b403487450e8200c42ba86270c16193434c801b046a23b447280cf043a020c6ce8f4b098a3d3407e401b806206b4005888f0e8a1d04476808f11c9002e47681ad0062189c307857500d201b43a287410e3e1164012885303020334447801b090e08fc0b5862902320394005401b911e00c42ba81ad030e011400d88e4847f00c40d68e87063e087447240cd835a00c4313860b0c9a15d4034806d0e8a1d0411a823f0232177c0668d9d11c9060604980a5090d0096018845d08ae06b4313860b0d3217f4439806900ce060411a823f1e9a238425780b5048222bc27d802504e236547918693168d090615186951b1d08fe08388e4830306b401886270c1e16fc30585b5111e025c0c0422583120bc430585b50e163682111c2a1020e033c6ce8e1f0a25008e01182408223008c088400980460022060c0230181060e01181828433008c14a420d80460f0a105c02306890816011826c8407008c44d41f9804608920fbc02305e507d6011831c8167008c05941f38046164a0f3c02305c5077601182ce83af008c16541a9804606a20cdc023058d06660118f5a8187008c061418f80463c7a0c2c023116d05ee0118f0882ef008c6a340c9804603220b8c02304a5059e01188ca82b7008c483414d804620ba09ec023107104be011817a8257) (q (ReplayFast.packedGroup 6 0x2f1c5ea8191179d0046036801103a6008600682de802300447b08b8303fe07f456c829b007d00467b081bf07f6076c15b8c2d09e20ed40084019800a071200bc05d186d004e1308c0b0039000e01a801303f2003401b8003019207bc0028be7009a005c5d6802703822ebc62e8c27035e172c65881a1034609a421f8f3704f9005e0018035002607e400680370032115c1988a45002e017c62b4013800600641e54003801a000c01e80c9002600640f78035000a008c51f8a071c1a177465885870b96036401082d505c208d41ac89df0082020c45c8a571e5a0dcc021849509323792010c005140e03240f78a3f1c1a32c42e58045004e010418082350041011600288b906e604fc187806502a901060138a03025a10a407440238046010408b81cd015901062458f3502a5008e0ad848b1211000e0648005199a004c66f81c7095e02d41c4803d008e0d240208003001a064c0c480450045011e0028ccd095e02d412d8388808303240028ccd0026337c0e3803d0316010400a810b020e022c367801d051e030c0d282d3004501060c580c9000a33340098cdf038e00f468c860f0b4a02f404d8041001a0e2c01188f7008b0b44045801c807b00d40fc8017007a01bc020c38b000500f60648005006a004c0fc8017199a337c15e84af010e2e0c05a8389003201240c4800d04b600dc0468dc71169005e00b804903be062424c8f2d001a00da00bc06f1e6a20c2009c035062e005c147801303f2003401b8045008201bc1c5803c808301040244045800601bc020c19303120ba4083860b01d619346ba4013802e004c00c83a9001a0ecc1da803b00e23284028824b0992010450189c913c600a44f84041870e07940ab89c68027032402081fd002e070400c8035001a01140b980611d56004c12c82a301b5004e00e82e105b6313c7158a0b03a2004a022c00d019201040fe81ff002e1b2c5c1844b008a0efc038404584ae0a8c26c85628083017406440378916060c0378152802f032400c8005038a086c00b8447073e115c01a8037154207f456c8eab02fd005e02e84d5002e380c1a64037862e030c13e803700de061c65b8081070228c41c588b2806f09f406187fb01920014001818b011a3cd40c1808105a611f466640238716048410181eb0bce086200cc00d0192008c01b8f610032070c0df800505c20b7c15e82b703a6011402d81b1041e01046164045819207f401fcdef0a0d008e01b8019038606fc0648035000a33345568aa1001a0b8416f80470cce0cb4499831500aa08ac00dc02304fa02ac0404019806e006c01f8041045a3d840e181bf008a00645508b8307d9006606480050032011c66681db08062112023c31719ba030c047827d00d20202022c0c9000a066c06c871d06ea0f340b48356803700dc7b081c3037e019c01a80051b7e016437480450022016c26d80471706013c16b82d10336340469280630186023c04084990035018e11383030011013e00e87fb044e0c0c2068207141901166df8037037e011402782d1056e0c42027c0591ec237bc0df8035000a08cc0cd840b03b62a84061827d1e6a0202022c2131b7e015401b80c91bde129402c81bf006a001414584f50abe159410481c70e6e0adc70385450336349410282dd024a00f40c482190c0e17fc02282af119901162ff88c902c60ac40b38499118d00f61028183106a00540228830806f013c01e801d056a0d0c568806b07922ebc01b8a7c809f013c01ec1bf007a08d4551830502b204ec605403d846a06fc031803c80d7028456681e518a1018e1868360807b08d40df810d170900de041848b00e500d6064800d004a00c40028179031608642dd860911be179466681c703d60e2c08240219c5614a200dc8c90035001601b806b00c606ec55685090372136c0db8005079e09946508247006a00f4229805f126500160dc81bb036e075c0ee81a915460034002823501a60b82002caa3001a00140dc81bb036e075c01081a901ea0072035c1b700d600dc1db805280d700dc03a81b9000a0dd40354075876600dc029405f8716000201ec053060601d201bc1fb0191006e01e8e5e8023098c11c801c800b00443a7805f06e624cc0f08063051e06e41e78ca1060209941ac81bb155a37d46b982fd000a093c184814b003500460dc807d003a017c3a781bb00c60dcc1ac8f5f12662ab41808e450c3e165401b866700220a7c6f4407d80be1d3c0dd8aad00c62a8c1b9823504ba014c28481b900eb2ab44998df5006e0352036c00d05c101ae1e7800280bf06e40db805f0e9e000c1db83ce80bf1d3c551805300c60a3c03581bb155a142406481a903ba06e4100805f060201b411a825100ea199c17a843b07ca1ccc33880d305562a2c53b847314f101d63a7806d037606e4031805f155a08d4029850900a6263c01b80d5126501b63a78063051e02cc035801d070a035c031828f1546007403e838480d706ec0dc874f155a014c1328063048e0a3c65083cf00d6000401a406b99421d3c1d7805300be06f4499400380060c62034c56d0916328a015c76b04ce007200ac04900060c64015838b029a02ac093800d018e062c2b78d290192182c32687190062046c09b8015027a05fc07f8ed08057000c18c8031071605dc093800306320e2c0a68049020201a408d818b001a) (ReplayFast.packedGroup 5 0x96406e4019846a0004008800f03fe07f40058007000a00347158c6b05c20b6c1488d91045a0c4c45283b70afe00bc15f823b02ba0ffa000c0110016005c000824b001a38aa000c0030016005c1d98011001e001c0f780050032116c00f801d000200ec1da813319422cdc389898f047a032c5c38a8d16d20bdc03f804d0af500060058011001e005c00c801f003a001c001845f08b611841d9830309c2137c1da83a3032e2cdc0f28001131e0d645c382f708e2124433c85c9001a03b200fc007000611841d9828f046a0a8c12b8015003e00ec037825f0229007e1d48ca1000e000c230801508be116c0f7801f0042065401189e316422c7452e8b1b00de0db410a810f06e62c62011c6550b961744658866d1e46008c0f2853914d9008e0028e9113d5008659c8b0f03ca298a00fc0070006118400a845f003e008401c8c1d03ca2ad2010ca79171e2e241f38b8a803f001c0018461002a07bc06580210bee17cc2fa85af0bb217440778dc9051a01bc00f81148043001c0018461002a07bc3a18501054e340401181430041008e065819508be116c0778cc50b4e32c400f8a0313fa27fc10a89fa803f37ec34b40198016005c1d98011001e01ec00c801f046a095c65080e101960ea40118743004a050c03b8e0103e2331462f402580060b5474b4023819617dc2fa85af0ba203bc6e486f0803f00741da8b348033318c5ee40178032004600180050022005c0e28aad15420ecc02b4017800e06fc00b4011800a33340038011155a24cc1968d4d0ccd0046003805d05fd002e0088aa2800f000c03c8031001a0094005801f015e03ac003801c803f000c018850f0e3e189c02440078062126422b800500463334003801e804700c400180bb0181007e002845700323332003c011054601e40e3801f0022001c242401f801a009411a82d1000600c42b882eb0c16182430686110bca19f4054801f045e01240ce802d0589007e00180310ae206d46cb87ef003e213a00cc00f003100465d6800f079600640f78023046a00446fd8cb10b96372c0508cd114f9008e1528269003a07fc0fe81230022012c03580a107660ed43a34011800a129c5ad400f804600440df8003000a2e145d6800f08c2030c166820c804700447b081bf000a34040ed8403006600ac1d98dc1004500ce00283b502fa008e1ba8cdf01b100460088f611bde008c09a8282804700446f78f6117063404141800d05b608d40a18151037e019c001800507da066c06c800906b20ecc1d48033004602143b3875b1dba2bfc2848afa8047019c011812d0e2607945ec8bd307d62f2a011c0050a1201dc0f28b65177a))) (q (ReplayFast.packedGroup 4 0x8c40ed4009803a0a745c240078002009c10d81990382001c551801303fe0024223800b0ad2158a005c21f1a4e076a004c001000e2a8c0ff81c1004e0664002800f00120b34281800a801300040e08027000e099c1da80091545003e00081c1004e001c13383b5154607fc00984450016087c004400b8b22004a003c00104360704002800b0e122a840088007085e05ec0c68209079a006a003c0010386003c00340118002070c00383b5001f01746ea400b8002086c56c81fd00160cfc0bf400b800207f400583b5004e06640e181c1001e002412180c505ce140a004c0011a020224004400f8df20eb407a800d1eda31a2005c00104362b6401381c11d6200340d940018016004400780150042000200ac01900390006011800500160044007801f000e000c00b8461000200941ba8e07002a274c51a8a3713ce28cc50988710051005668082d3002a01bc0fb4025800a007c003800308c203640068015004a0cc40378113021e30c47354025946a28dc51983b10a7202da011c0070006005c23080010022003c19983b10046043c3798014804700440078007002e0ccc00083b1000a002c00f823506ea381c1e486628043095c34a4017800200140058011001e006400e801f15c2005c125825718f201ec07080cb02720f2437886cc803f) (q (ReplayFast.packedGroup 1 0x992001c00d0002001c00e80270382000c0cc821b03fa00240058ad9047200140ff800f06260b8415d80c51aa60a1a007c00d05b5002e0ff8005056e) (ReplayFast.packedGroup 0 0x6480010382009c003801d00062a840298011048e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok19868 : (runProg 6 (evenMask 217) (s19868,get4 s19868 0) p19868).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H4_R1_H3_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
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
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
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
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
  have Z739 := (m.upC 14 0 [6, 46] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z749 := (m.upC 14 1 [12, 30] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z752 := (m.upC 14 1 [10, 30] (by decide))
  have Z754 := (m.upC 14 1 [6, 30] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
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
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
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
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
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
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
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
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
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
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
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
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2940 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2943 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3011 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3139 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3152 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3153 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3183 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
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
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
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
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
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
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3935 := (m.poolC true [35] [16, 32] 1 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4009 := (m.poolC true [7, 35] [16] 0 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4045 := (m.poolC true [7, 61] [16] 0 0 (by decide))
  have Z4047 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4081 := (m.poolC true [11, 35] [16] 0 0 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4109 := (m.poolC true [11, 55] [16] 0 0 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4149 := (m.poolC true [13, 35] [16] 0 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4381 := (m.poolC true [25, 35] [16] 0 0 (by decide))
  have Z4382 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4383 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4557 := (m.poolC true [35, 38] [16] 0 0 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4559 := (m.poolC true [35, 38] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4577 := (m.poolC true [35, 55] [16] 0 0 (by decide))
  have Z4578 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4579 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4585 := (m.poolC true [35, 61] [16] 0 0 (by decide))
  have Z4586 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4587 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4601 := (m.poolC true [37, 44] [16] 0 0 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4614 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4642 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4725 := (m.poolC true [55, 61] [16] 0 0 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [30, 46] 1 0 (by decide))
  have Z5919 := (m.poolC false [34] [30, 46] 1 0 (by decide))
  have Z5923 := (m.poolC false [36] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6107 := (m.poolC false [9, 18] [46] 0 0 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6510 := (m.poolC false [29, 40] [30] 1 0 (by decide))
  have Z6518 := (m.poolC false [29, 45] [30] 1 0 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6666 := (m.poolC false [40, 53] [30] 1 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6694 := (m.poolC false [45, 53] [30] 1 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 45] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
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
  have Z7219 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [17, 29, 40] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [18, 29, 34] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [18, 45, 53] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [20, 40, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 45] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [40, 45, 53] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h22 h30 h32 h44 h70 h82 h84 h86 h88 h96 h104 h106 h108 h110 h112 h118
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u20 := (R u84 Z970 84)
  have u24 := (R u88 Z1182 88)
  have u40 := (R u104 Z2030 104)
  have u42 := (R u106 Z2136 106)
  have u107 := (R u112 (R u108 (R u106 Z2269 106) 108) 112)
  have u100 := (R u112 (R u108 (R u106 Z2279 106) 108) 112)
  have u124 := (R u112 (R u108 (R u106 Z2280 106) 108) 112)
  have u76 := (R u112 (R u108 (R u106 Z2281 106) 108) 112)
  have u48 := (R u112 Z2454 112)
  have u128 := (R u112 (R u108 (R u104 Z2497 104) 108) 112)
  have u80 := (R u112 (R u108 (R u104 Z2498 104) 108) 112)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u31 := (R u63 (R u32 (R u15 Z1563 15) 32) 63)
  have u111 := (R u127 (R u112 (R u79 Z2437 79) 112) 127)
  have good : Claims4 f s19868 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4976 u76 76),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u88 Z1161 88),(R Z6761 u82 82),(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨(R u113 Z2529 113),(R Z7459 u118 118),(R u113 Z2529 113),(R u113 Z2529 113)⟩,Z3591⟩,⟨⟨(R u1 Z207 1),Z5512,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨Z1383,(R (R Z6908 u70 70) u82 82),Z1383,Z1383⟩,⟨(R Z2750 u118 118),(R Z7791 u110 110),(R Z2750 u118 118),(R Z2750 u118 118)⟩,Z3827⟩,⟨⟨(R u15 Z513 15),(R Z5823 u107 107),(R u15 Z513 15),(R u15 Z513 15)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z7031 u70 70) u110 110),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,(R u127 Z3062 127),(R Z4149 u100 100)⟩,⟨⟨(R u15 Z759 15),(R (R Z6226 u82 82) u118 118),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R u104 Z2004 104),(R (R Z7216 u30 30) u82 82),(R u104 Z2004 104),(R u104 Z2004 104)⟩,Z3323,(R Z4737 u76 76)⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z5020 u76 76) u100 100),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1264,Z6820,Z1264,Z1264⟩,⟨(R u49 Z2546 49),Z7631,(R u49 Z2546 49),(R u49 Z2546 49)⟩,Z3642⟩,⟨⟨Z269,Z5578,Z269,Z269⟩,⟨(R u32 Z1413 32),(R Z6934 u70 70),(R u32 Z1413 32),(R u32 Z1413 32)⟩,(R u63 Z2826 63),Z3866⟩,⟨⟨(R Z588 u44 44),(R Z6030 u70 70),(R Z588 u44 44),(R Z588 u44 44)⟩,⟨Z1789,(R (R Z7051 u82 82) u118 118),Z1789,Z1789⟩,(R u127 Z3152 127),Z4412⟩,⟨⟨(R Z938 u20 20),(R (R Z6526 u30 30) u118 118),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R Z2105 u42 42),(R (R Z7236 u82 82) u118 118),(R Z2105 u42 42),(R Z2105 u42 42)⟩,Z3394,(R Z4803 u100 100)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z5105 u100 100),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1298,Z6855,Z1298,Z1298⟩,⟨(R u49 Z2610 49),(R Z7676 u118 118),(R u49 Z2610 49),(R u49 Z2610 49)⟩,Z3688⟩,⟨⟨(R (R Z378 u24 24) u40 40),(R (R Z5666 u100 100) u107 107),(R (R Z378 u24 24) u40 40),(R (R Z378 u24 24) u40 40)⟩,⟨Z1483,(R Z6974 u70 70),Z1483,Z1483⟩,(R u104 (R u88 Z2904 88) 104),(R Z4009 u100 100)⟩,⟨⟨Z669,(R (R Z6087 u70 70) u110 110),Z669,Z669⟩,⟨Z1893,(R Z7127 u30 30),Z1893,Z1893⟩,(R Z3203 u30 30),(R Z4585 u100 100)⟩,⟨⟨(R u88 (R u84 Z1014 84) 88),Z6706,(R u88 (R u84 Z1014 84) 88),(R u88 (R u84 Z1014 84) 88)⟩,⟨(R Z2214 u44 44),(R Z7264 u82 82),(R Z2214 u44 44),(R Z2214 u44 44)⟩,Z3460,(R (R Z4862 u100 100) u107 107)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z5421 u100 100),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R Z1336 u82 82),(R Z6886 u70 70),(R Z1336 u82 82),(R Z1336 u82 82)⟩,⟨Z2664,(R Z7737 u110 110),Z2664,Z2664⟩,Z3756⟩,⟨⟨(R u65 Z452 65),(R Z5767 u100 100),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R (R Z1552 u86 86) u96 96),(R (R Z6999 u70 70) u118 118),(R (R Z1552 u86 86) u96 96),(R (R Z1552 u86 86) u96 96)⟩,Z2978,(R (R Z4082 u76 76) u100 100)⟩,⟨⟨(R u15 Z728 15),(R Z6163 u118 118),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1932,(R Z7182 u82 82),Z1932,Z1932⟩,(R u127 Z3254 127),(R Z4644 u124 124)⟩,⟨⟨(R u22 Z1083 22),(R Z6730 u70 70),(R u22 Z1083 22),(R u22 Z1083 22)⟩,⟨(R (R Z2369 u42 42) u48 48),(R Z7296 u30 30),(R (R Z2369 u42 42) u48 48),(R (R Z2369 u42 42) u48 48)⟩,Z3517,(R Z4893 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4982 u76 76),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1181,(R Z6782 u30 30),Z1181,Z1181⟩,⟨(R u113 Z2533 113),(R Z7488 u118 118),(R u113 Z2533 113),(R u113 Z2533 113)⟩,Z3615⟩,⟨⟨(R u65 Z233 65),(R Z5543 u100 100),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1390,(R (R Z6914 u70 70) u82 82),Z1390,Z1390⟩,⟨Z2767,(R Z7804 u110 110),Z2767,Z2767⟩,Z3831⟩,⟨⟨(R u15 Z525 15),(R Z5837 u124 124),(R u15 Z525 15),(R u15 Z525 15)⟩,⟨(R Z1736 u42 42),(R Z7035 u70 70),(R Z1736 u42 42),(R Z1736 u42 42)⟩,Z3086,Z4316⟩,⟨⟨(R u32 (R u15 Z764 15) 32),(R Z6286 u118 118),(R u32 (R u15 Z764 15) 32),(R u32 (R u15 Z764 15) 32)⟩,⟨(R Z2029 u111 111),(R Z7221 u82 82),(R Z2029 u111 111),(R Z2029 u111 111)⟩,Z3327,(R Z4742 u76 76)⟩⟩,⟨⟨⟨Z35,(R (R Z5027 u76 76) u124 124),Z35,Z35⟩,⟨Z1277,(R Z6829 u30 30),Z1277,Z1277⟩,⟨(R u49 Z2550 49),(R Z7642 u30 30),(R u49 Z2550 49),(R u49 Z2550 49)⟩,Z3651⟩,⟨⟨(R u15 Z308 15),(R Z5586 u124 124),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1464,(R Z6938 u70 70),Z1464,Z1464⟩,(R u127 Z2847 127),Z3877⟩,⟨⟨(R u15 Z622 15),(R Z6038 u70 70),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R Z1814 u100 100),Z7069,(R Z1814 u100 100),(R Z1814 u100 100)⟩,(R u127 Z3164 127),(R Z4553 u100 100)⟩,⟨⟨(R u84 Z949 84),(R Z6563 u118 118),(R u84 Z949 84),(R u84 Z949 84)⟩,⟨(R u108 (R u106 Z2164 106) 108),(R (R Z7242 u30 30) u82 82),(R u108 (R u106 Z2164 106) 108),(R u108 (R u106 Z2164 106) 108)⟩,Z3413,(R Z4816 u100 100)⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z5125 u124 124),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1308,(R Z6870 u110 110),Z1308,Z1308⟩,⟨(R u113 Z2624 113),(R Z7687 u118 118),(R u113 Z2624 113),(R u113 Z2624 113)⟩,Z3706⟩,⟨⟨Z406,(R Z5700 u124 124),Z406,Z406⟩,⟨Z1494,(R (R Z6980 u70 70) u118 118),Z1494,Z1494⟩,(R u49 Z2932 49),Z4018⟩,⟨⟨Z684,(R Z6098 u70 70),Z684,Z684⟩,⟨Z1899,(R Z7150 u118 118),Z1899,Z1899⟩,(R (R Z3226 u110 110) u128 128),Z4590⟩,⟨⟨(R u22 Z1025 22),(R (R Z6714 u70 70) u82 82),(R u22 Z1025 22),(R u22 Z1025 22)⟩,⟨Z2319,(R (R Z7270 u82 82) u118 118),Z2319,Z2319⟩,Z3467,(R Z4867 u100 100)⟩⟩,⟨⟨⟨Z146,(R Z5444 u100 100),Z146,Z146⟩,⟨Z1341,(R Z6893 u70 70),Z1341,Z1341⟩,⟨(R Z2672 u20 20),Z7745,(R Z2672 u20 20),(R Z2672 u20 20)⟩,Z3769⟩,⟨⟨(R Z481 u42 42),(R (R Z5786 u100 100) u124 124),(R Z481 u42 42),(R Z481 u42 42)⟩,⟨(R u32 (R (R (R Z1627 u24 24) u30 30) u31 31) 32),(R Z7006 u70 70),(R u32 (R (R (R Z1627 u24 24) u30 30) u31 31) 32),(R u32 (R (R (R Z1627 u24 24) u30 30) u31 31) 32)⟩,(R Z2991 u42 42),(R Z4088 u76 76)⟩,⟨⟨(R u15 Z734 15),(R Z6182 u82 82),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨Z1942,(R Z7187 u82 82),Z1942,Z1942⟩,(R (R u127 (R Z3263 u111 111) 127) u128 128),(R Z4684 u107 107)⟩,⟨⟨(R (R u22 Z1099 22) u24 24),(R Z6744 u110 110),(R (R u22 Z1099 22) u24 24),(R (R u22 Z1099 22) u24 24)⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z7368 u118 118),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,Z3536,(R Z4903 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4990 u76 76),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R u88 (R Z1232 u86 86) 88) u96 96),(R Z6791 u118 118),(R (R u88 (R Z1232 u86 86) 88) u96 96),(R (R u88 (R Z1232 u86 86) 88) u96 96)⟩,⟨(R u113 Z2537 113),(R Z7587 u30 30),(R u113 Z2537 113),(R u113 Z2537 113)⟩,Z3619⟩,⟨⟨(R Z244 u70 70),Z5551,(R Z244 u70 70),(R Z244 u70 70)⟩,⟨(R u32 Z1395 32),(R Z6920 u70 70),(R u32 Z1395 32),(R u32 Z1395 32)⟩,⟨Z2774,(R Z7817 u118 118),Z2774,Z2774⟩,Z3848⟩,⟨⟨(R (R Z562 u76 76) u107 107),(R Z5879 u70 70),(R (R Z562 u76 76) u107 107),(R (R Z562 u76 76) u107 107)⟩,⟨Z1757,(R Z7041 u82 82),Z1757,Z1757⟩,Z3124,(R Z4381 u100 100)⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R Z6442 u118 118),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u112 (R u104 Z2064 104) 112),(R Z7226 u82 82),(R u112 (R u104 Z2064 104) 112),(R u112 (R u104 Z2064 104) 112)⟩,Z3355,(R Z4748 u76 76)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z5034 u76 76) u124 124),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1286,Z6840,Z1286,Z1286⟩,⟨(R u113 Z2575 113),Z7649,(R u113 Z2575 113),(R u113 Z2575 113)⟩,Z3666⟩,⟨⟨(R u79 Z340 79),Z5622,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R (R Z1469 u30 30) u31 31),(R Z6959 u70 70),(R (R Z1469 u30 30) u31 31),(R (R Z1469 u30 30) u31 31)⟩,Z2855,Z3881⟩,⟨⟨(R u79 Z645 79),(R (R Z6058 u30 30) u70 70),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1828,(R Z7096 u30 30),Z1828,Z1828⟩,Z3177,(R Z4557 u100 100)⟩,⟨⟨Z961,(R Z6615 u110 110),Z961,Z961⟩,⟨(R u106 Z2172 106),(R (R Z7247 u30 30) u82 82),(R u106 Z2172 106),(R u106 Z2172 106)⟩,Z3420,(R Z4828 u100 100)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z5154 u100 100),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1320,(R Z6878 u110 110),Z1320,Z1320⟩,⟨(R u113 Z2635 113),(R (R Z7695 u30 30) u118 118),(R u113 Z2635 113),(R u113 Z2635 113)⟩,Z3722⟩,⟨⟨(R u1 Z426 1),(R (R Z5755 u100 100) u107 107),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1532,(R (R (R Z6988 u30 30) u70 70) u110 110),Z1532,Z1532⟩,(R u113 Z2952 113),Z4040⟩,⟨⟨Z703,Z6107,Z703,Z703⟩,⟨Z1919,(R Z7170 u118 118),Z1919,Z1919⟩,(R u63 Z3234 63),Z4610⟩,⟨⟨Z1063,(R (R Z6720 u30 30) u70 70),Z1063,Z1063⟩,⟨(R (R Z2343 u110 110) u111 111),(R (R Z7281 u82 82) u118 118),(R (R Z2343 u110 110) u111 111),(R (R Z2343 u110 110) u111 111)⟩,Z3493,(R Z4874 u124 124)⟩⟩,⟨⟨⟨(R Z162 u20 20),(R (R Z5471 u100 100) u124 124),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R Z1364 u31 31),(R (R Z6899 u70 70) u118 118),(R Z1364 u31 31),(R Z1364 u31 31)⟩,⟨(R u49 Z2706 49),(R Z7766 u118 118),(R u49 Z2706 49),(R u49 Z2706 49)⟩,Z3793⟩,⟨⟨(R Z485 u42 42),Z5793,(R Z485 u42 42),(R Z485 u42 42)⟩,⟨(R u32 (R (R Z1631 u24 24) u31 31) 32),(R (R Z7012 u70 70) u110 110),(R u32 (R (R Z1631 u24 24) u31 31) 32),(R u32 (R (R Z1631 u24 24) u31 31) 32)⟩,(R u106 Z3011 106),(R (R Z4100 u76 76) u107 107)⟩,⟨⟨(R (R u15 Z741 15) u31 31),(R Z6195 u82 82),(R (R u15 Z741 15) u31 31),(R (R u15 Z741 15) u31 31)⟩,⟨(R Z1947 u40 40),(R Z7192 u82 82),(R Z1947 u40 40),(R Z1947 u40 40)⟩,(R u63 Z3269 63),(R Z4704 u124 124)⟩,⟨⟨Z1141,(R Z6751 u82 82),Z1141,Z1141⟩,⟨(R u49 Z2511 49),(R Z7423 u30 30),(R u49 Z2511 49),(R u49 Z2511 49)⟩,Z3553,(R Z4912 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z5013 u76 76) u100 100),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1257,Z6815,Z1257,Z1257⟩,⟨(R u49 Z2542 49),Z7602,(R u49 Z2542 49),(R u49 Z2542 49)⟩,Z3635⟩,⟨⟨Z262,Z5558,Z262,Z262⟩,⟨Z1404,(R Z6926 u70 70),Z1404,Z1404⟩,⟨(R u63 Z2814 63),(R Z7842 u118 118),(R u63 Z2814 63),(R u63 Z2814 63)⟩,Z3860⟩,⟨⟨Z576,Z5959,Z576,Z576⟩,⟨Z1770,(R Z7045 u82 82),Z1770,Z1770⟩,(R u63 Z3128 63),Z4388⟩,⟨⟨(R u113 (R u65 Z856 65) 113),Z6490,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u112 (R u104 Z2076 104) 112),(R Z7230 u82 82),(R u112 (R u104 Z2076 104) 112),(R u112 (R u104 Z2076 104) 112)⟩,Z3378,(R Z4758 u100 100)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z5054 u76 76) u124 124),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1291,Z6848,Z1291,Z1291⟩,⟨(R u49 Z2596 49),Z7657,(R u49 Z2596 49),(R u49 Z2596 49)⟩,Z3677⟩,⟨⟨Z353,(R Z5650 u124 124),Z353,Z353⟩,⟨Z1479,(R Z6970 u70 70),Z1479,Z1479⟩,(R (R Z2883 u24 24) u40 40),(R Z3974 u76 76)⟩,⟨⟨(R u79 Z656 79),(R Z6070 u70 70),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1873,(R Z7105 u118 118),Z1873,Z1873⟩,Z3194,(R Z4577 u100 100)⟩,⟨⟨(R u88 (R u84 Z1002 84) 88),(R Z6667 u118 118),(R u88 (R u84 Z1002 84) 88),(R u88 (R u84 Z1002 84) 88)⟩,⟨(R u106 Z2182 106),(R (R Z7255 u82 82) u118 118),(R u106 Z2182 106),(R u106 Z2182 106)⟩,Z3437,(R Z4839 u100 100)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z5180 u107 107),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1327,Z6882,Z1327,Z1327⟩,⟨Z2652,(R (R (R Z7728 u30 30) u110 110) u118 118),Z2652,Z2652⟩,Z3745⟩,⟨⟨(R u65 Z446 65),(R Z5760 u100 100),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R (R Z1547 u86 86) u96 96),(R Z6992 u70 70),(R (R Z1547 u86 86) u96 96),(R (R Z1547 u86 86) u96 96)⟩,(R u113 Z2958 113),Z4047⟩,⟨⟨(R (R (R Z721 u70 70) u80 80) u110 110),Z6139,(R (R (R Z721 u70 70) u80 80) u110 110),(R (R (R Z721 u70 70) u80 80) u110 110)⟩,⟨Z1924,(R Z7176 u82 82),Z1924,Z1924⟩,(R u63 Z3241 63),Z4620⟩,⟨⟨(R Z1072 u86 86),(R Z6725 u70 70),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨Z2356,(R (R Z7289 u82 82) u110 110),Z2356,Z2356⟩,Z3500,(R Z4881 u124 124)⟩⟩,⟨⟨⟨(R (R Z189 u76 76) u100 100),Z5478,(R (R Z189 u76 76) u100 100),(R (R Z189 u76 76) u100 100)⟩,⟨Z1371,(R (R Z6904 u70 70) u82 82),Z1371,Z1371⟩,⟨(R u113 Z2739 113),Z7773,(R u113 Z2739 113),(R u113 Z2739 113)⟩,Z3810⟩,⟨⟨(R u106 Z504 106),(R Z5806 u107 107),(R u106 Z504 106),(R u106 Z504 106)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z7023 u70 70) u110 110),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,(R u63 Z3024 63),(R Z4112 u76 76)⟩,⟨⟨(R u79 Z751 79),(R Z6210 u82 82),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1989,(R (R Z7198 u82 82) u110 110),Z1989,Z1989⟩,Z3318,Z4728⟩,⟨⟨(R (R Z1154 u24 24) u31 31),(R Z6755 u82 82),(R (R Z1154 u24 24) u31 31),(R (R Z1154 u24 24) u31 31)⟩,⟨(R u113 Z2525 113),Z7444,(R u113 Z2525 113),(R u113 Z2525 113)⟩,Z3561,(R Z4957 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R (R Z4977 u76 76) u124 124),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u88 Z1162 88),(R (R Z6762 u82 82) u118 118),(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨(R u113 Z2530 113),(R Z7477 u118 118),(R u113 Z2530 113),(R u113 Z2530 113)⟩,Z3594⟩,⟨⟨(R u1 Z211 1),(R Z5519 u124 124),(R u1 Z211 1),(R u1 Z211 1)⟩,⟨Z1387,(R (R Z6909 u70 70) u82 82),Z1387,Z1387⟩,⟨Z2755,(R (R Z7792 u110 110) u118 118),Z2755,Z2755⟩,Z3828⟩,⟨⟨(R u15 Z517 15),(R Z5825 u107 107),(R u15 Z517 15),(R u15 Z517 15)⟩,⟨Z1712,(R (R (R Z7032 u70 70) u110 110) u118 118),Z1712,Z1712⟩,(R (R Z3068 u107 107) u124 124),(R Z4150 u100 100)⟩,⟨⟨(R u15 Z760 15),(R (R Z6227 u82 82) u118 118),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u104 Z2006 104),(R Z7217 u82 82),(R u104 Z2006 104),(R u104 Z2006 104)⟩,Z3324,(R Z4738 u76 76)⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z5021 u76 76),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1265,(R Z6825 u110 110),Z1265,Z1265⟩,⟨(R u49 Z2547 49),(R Z7632 u118 118),(R u49 Z2547 49),(R u49 Z2547 49)⟩,Z3644⟩,⟨⟨Z300,(R Z5579 u124 124),Z300,Z300⟩,⟨(R u84 Z1422 84),(R (R Z6935 u30 30) u70 70),(R u84 Z1422 84),(R u84 Z1422 84)⟩,(R u127 Z2834 127),Z3868⟩,⟨⟨(R Z590 u44 44),(R Z6031 u70 70),(R Z590 u44 44),(R Z590 u44 44)⟩,⟨Z1791,(R Z7052 u82 82),Z1791,Z1791⟩,(R u127 Z3153 127),(R Z4446 u107 107)⟩,⟨⟨(R Z940 u20 20),(R Z6530 u30 30),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R Z2107 u42 42),(R Z7237 u82 82),(R Z2107 u42 42),(R Z2107 u42 42)⟩,Z3395,Z4804⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z5109 u107 107),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1302,(R Z6859 u110 110),Z1302,Z1302⟩,⟨(R u113 Z2621 113),(R Z7682 u110 110),(R u113 Z2621 113),(R u113 Z2621 113)⟩,Z3697⟩,⟨⟨(R (R Z379 u24 24) u40 40),(R (R Z5670 u100 100) u124 124),(R (R Z379 u24 24) u40 40),(R (R Z379 u24 24) u40 40)⟩,⟨Z1490,(R Z6976 u70 70),Z1490,Z1490⟩,Z2912,(R Z4010 u100 100)⟩,⟨⟨Z671,(R Z6090 u70 70),Z671,Z671⟩,⟨Z1894,Z7136,Z1894,Z1894⟩,Z3210,(R Z4586 u100 100)⟩,⟨⟨(R u88 (R u84 Z1015 84) 88),(R Z6710 u118 118),(R u88 (R u84 Z1015 84) 88),(R u88 (R u84 Z1015 84) 88)⟩,⟨Z2295,(R Z7266 u82 82),Z2295,Z2295⟩,Z3462,(R Z4863 u100 100)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z5422,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R Z1338 u82 82),(R Z6888 u70 70),(R Z1338 u82 82),(R Z1338 u82 82)⟩,⟨(R Z2669 u20 20),(R Z7739 u118 118),(R Z2669 u20 20),(R Z2669 u20 20)⟩,Z3763⟩,⟨⟨Z459,(R (R Z5776 u100 100) u107 107),Z459,Z459⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z7001 u70 70),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,(R Z2988 u42 42),(R (R Z4083 u76 76) u100 100)⟩,⟨⟨(R u15 Z730 15),Z6166,(R u15 Z730 15),(R u15 Z730 15)⟩,⟨Z1933,(R (R Z7184 u82 82) u110 110),Z1933,Z1933⟩,(R u127 Z3256 127),Z4648⟩,⟨⟨(R u22 Z1086 22),(R Z6731 u82 82),(R u22 Z1086 22),(R u22 Z1086 22)⟩,⟨(R (R Z2370 u42 42) u48 48),(R Z7305 u118 118),(R (R Z2370 u42 42) u48 48),(R (R Z2370 u42 42) u48 48)⟩,Z3525,Z4897⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4983 u76 76),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u88 (R u84 Z1214 84) 88),Z6783,(R u88 (R u84 Z1214 84) 88),(R u88 (R u84 Z1214 84) 88)⟩,⟨(R u113 Z2534 113),(R Z7567 u30 30),(R u113 Z2534 113),(R u113 Z2534 113)⟩,Z3616⟩,⟨⟨(R u65 Z237 65),(R Z5548 u100 100),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1392,(R (R (R Z6915 u70 70) u82 82) u118 118),Z1392,Z1392⟩,⟨(R u22 Z2768 22),(R Z7806 u118 118),(R u22 Z2768 22),(R u22 Z2768 22)⟩,Z3832⟩,⟨⟨(R u15 Z531 15),(R Z5854 u107 107),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R Z1737 u42 42),(R (R Z7036 u70 70) u118 118),(R Z1737 u42 42),(R Z1737 u42 42)⟩,(R Z3092 u44 44),(R Z4330 u100 100)⟩,⟨⟨(R u32 (R u15 Z766 15) 32),(R Z6342 u118 118),(R u32 (R u15 Z766 15) 32),(R u32 (R u15 Z766 15) 32)⟩,⟨(R u112 (R u104 Z2058 104) 112),(R (R Z7223 u82 82) u110 110),(R u112 (R u104 Z2058 104) 112),(R u112 (R u104 Z2058 104) 112)⟩,Z3328,(R Z4743 u76 76)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z5028 u76 76),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1282,(R Z6830 u30 30),Z1282,Z1282⟩,⟨(R u49 Z2551 49),Z7643,(R u49 Z2551 49),(R u49 Z2551 49)⟩,Z3652⟩,⟨⟨(R u15 Z309 15),(R (R Z5611 u100 100) u107 107),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1465,(R (R Z6942 u70 70) u110 110),Z1465,Z1465⟩,(R u127 Z2849 127),Z3878⟩,⟨⟨(R u15 Z630 15),(R Z6042 u70 70),(R u15 Z630 15),(R u15 Z630 15)⟩,⟨(R (R Z1815 u100 100) u107 107),(R Z7080 u118 118),(R (R Z1815 u100 100) u107 107),(R (R Z1815 u100 100) u107 107)⟩,(R u127 Z3165 127),(R Z4554 u100 100)⟩,⟨⟨(R u84 Z950 84),(R Z6594 u118 118),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨(R u108 (R u106 Z2165 106) 108),(R (R (R Z7244 u30 30) u82 82) u110 110),(R u108 (R u106 Z2165 106) 108),(R u108 (R u106 Z2165 106) 108)⟩,Z3415,Z4817⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z5148 u100 100),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1315,Z6871,Z1315,Z1315⟩,⟨(R u113 Z2632 113),(R Z7688 u30 30),(R u113 Z2632 113),(R u113 Z2632 113)⟩,Z3716⟩,⟨⟨(R u1 Z414 1),(R Z5705 u124 124),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1495,(R Z6981 u70 70),Z1495,Z1495⟩,(R u113 Z2940 113),(R Z4028 u107 107)⟩,⟨⟨Z689,(R Z6099 u70 70),Z689,Z689⟩,⟨Z1900,(R Z7161 u118 118),Z1900,Z1900⟩,(R (R (R Z3227 u110 110) u118 118) u128 128),(R Z4600 u107 107)⟩,⟨⟨Z1037,(R Z6715 u70 70),Z1037,Z1037⟩,⟨Z2338,(R Z7271 u82 82),Z2338,Z2338⟩,Z3488,Z4868⟩⟩,⟨⟨⟨Z148,(R Z5464 u100 100),Z148,Z148⟩,⟨Z1343,(R Z6895 u70 70),Z1343,Z1343⟩,⟨(R Z2673 u20 20),(R Z7746 u118 118),(R Z2673 u20 20),(R Z2673 u20 20)⟩,Z3771⟩,⟨⟨(R Z482 u42 42),(R Z5787 u100 100),(R Z482 u42 42),(R Z482 u42 42)⟩,⟨(R u32 (R (R (R Z1628 u24 24) u30 30) u31 31) 32),(R (R Z7007 u70 70) u118 118),(R u32 (R (R (R Z1628 u24 24) u30 30) u31 31) 32),(R u32 (R (R (R Z1628 u24 24) u30 30) u31 31) 32)⟩,(R u106 Z2997 106),(R Z4090 u76 76)⟩,⟨⟨(R u15 Z735 15),(R Z6186 u82 82),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1943,(R Z7189 u82 82),Z1943,Z1943⟩,(R u63 Z3265 63),(R (R Z4688 u107 107) u124 124)⟩,⟨⟨(R (R (R u22 Z1100 22) u24 24) u30 30),(R Z6746 u118 118),(R (R (R u22 Z1100 22) u24 24) u30 30),(R (R (R u22 Z1100 22) u24 24) u30 30)⟩,⟨(R u63 (R u15 Z2421 15) 63),(R (R Z7393 u110 110) u118 118),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,Z3538,(R Z4907 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4992 u76 76) u100 100),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1235,Z6808,Z1235,Z1235⟩,⟨(R u113 Z2538 113),Z7588,(R u113 Z2538 113),(R u113 Z2538 113)⟩,Z3620⟩,⟨⟨(R u22 Z250 22),(R Z5553 u107 107),(R u22 Z250 22),(R u22 Z250 22)⟩,⟨Z1398,(R (R Z6921 u30 30) u70 70),Z1398,Z1398⟩,⟨Z2806,(R Z7837 u110 110),Z2806,Z2806⟩,Z3849⟩,⟨⟨Z567,Z5919,Z567,Z567⟩,⟨(R u106 Z1758 106),(R (R Z7042 u30 30) u82 82),(R u106 Z1758 106),(R u106 Z1758 106)⟩,(R u63 Z3125 63),(R Z4382 u100 100)⟩,⟨⟨(R u49 (R u1 Z830 1) 49),Z6446,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u112 (R u104 Z2065 104) 112),(R (R Z7227 u30 30) u82 82),(R u112 (R u104 Z2065 104) 112),(R u112 (R u104 Z2065 104) 112)⟩,Z3357,(R (R Z4749 u76 76) u124 124)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z5044 u76 76) u107 107),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1287,(R Z6844 u110 110),Z1287,Z1287⟩,⟨(R (R Z2593 u82 82) u118 118),(R Z7650 u118 118),(R (R Z2593 u82 82) u118 118),(R (R Z2593 u82 82) u118 118)⟩,Z3668⟩,⟨⟨(R u79 Z343 79),(R Z5623 u124 124),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R (R Z1470 u30 30) u31 31),(R Z6961 u70 70),(R (R Z1470 u30 30) u31 31),(R (R Z1470 u30 30) u31 31)⟩,Z2859,Z3885⟩,⟨⟨(R u79 Z646 79),(R Z6062 u70 70),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1834,Z7097,Z1834,Z1834⟩,Z3182,(R Z4558 u100 100)⟩,⟨⟨Z962,(R Z6622 u118 118),Z962,Z962⟩,⟨(R u108 (R u106 Z2176 106) 108),(R Z7248 u82 82),(R u108 (R u106 Z2176 106) 108),(R u108 (R u106 Z2176 106) 108)⟩,Z3432,Z4835⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z5156 u100 100),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1321,(R (R Z6879 u110 110) u118 118),Z1321,Z1321⟩,⟨(R u113 Z2636 113),(R Z7696 u30 30),(R u113 Z2636 113),(R u113 Z2636 113)⟩,Z3733⟩,⟨⟨(R u65 Z434 65),(R Z5756 u100 100),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1533,(R (R Z6989 u30 30) u70 70),Z1533,Z1533⟩,(R u113 Z2953 113),(R Z4042 u124 124)⟩,⟨⟨(R (R Z718 u70 70) u80 80),Z6118,(R (R Z718 u70 70) u80 80),(R (R Z718 u70 70) u80 80)⟩,⟨Z1920,Z7171,Z1920,Z1920⟩,(R u63 Z3237 63),(R Z4614 u124 124)⟩,⟨⟨Z1064,(R Z6721 u70 70),Z1064,Z1064⟩,⟨(R (R Z2344 u110 110) u111 111),(R Z7282 u82 82),(R (R Z2344 u110 110) u111 111),(R (R Z2344 u110 110) u111 111)⟩,Z3495,Z4875⟩⟩,⟨⟨⟨(R Z164 u20 20),(R Z5472 u100 100),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R Z1366 u31 31),(R Z6900 u70 70),(R Z1366 u31 31),(R Z1366 u31 31)⟩,⟨(R u49 Z2707 49),Z7767,(R u49 Z2707 49),(R u49 Z2707 49)⟩,Z3794⟩,⟨⟨(R u106 Z492 106),(R Z5794 u124 124),(R u106 Z492 106),(R u106 Z492 106)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z7013 u70 70),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,(R Z3013 u124 124),(R Z4104 u76 76)⟩,⟨⟨(R u79 Z747 79),(R Z6198 u82 82),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u104 Z1951 104),(R Z7193 u82 82),(R u104 Z1951 104),(R u104 Z1951 104)⟩,(R u63 (R u32 Z3271 32) 63),(R Z4722 u124 124)⟩,⟨⟨Z1142,(R Z6752 u82 82),Z1142,Z1142⟩,⟨(R u49 Z2515 49),(R Z7432 u118 118),(R u49 Z2515 49),(R u49 Z2515 49)⟩,Z3555,(R Z4918 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R (R Z5015 u76 76) u100 100) u107 107),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1259,(R Z6816 u118 118),Z1259,Z1259⟩,⟨(R u49 Z2543 49),Z7604,(R u49 Z2543 49),(R u49 Z2543 49)⟩,Z3637⟩,⟨⟨(R u22 Z263 22),Z5563,(R u22 Z263 22),(R u22 Z263 22)⟩,⟨(R u32 Z1406 32),(R Z6929 u70 70),(R u32 Z1406 32),(R u32 Z1406 32)⟩,⟨(R u63 Z2815 63),(R (R Z7849 u110 110) u118 118),(R u63 Z2815 63),(R u63 Z2815 63)⟩,Z3861⟩,⟨⟨Z579,(R Z5962 u82 82),Z579,Z579⟩,⟨Z1786,(R Z7047 u82 82),Z1786,Z1786⟩,(R u63 Z3139 63),Z4392⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R Z6510 u30 30),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u104 (R Z2079 u100 100) 104),(R Z7232 u82 82),(R u104 (R Z2079 u100 100) 104),(R u104 (R Z2079 u100 100) 104)⟩,Z3380,Z4760⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z5055 u76 76),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1292,Z6850,Z1292,Z1292⟩,⟨(R u49 Z2597 49),(R Z7658 u118 118),(R u49 Z2597 49),(R u49 Z2597 49)⟩,Z3680⟩,⟨⟨Z354,(R Z5652 u124 124),Z354,Z354⟩,⟨Z1480,(R (R Z6971 u30 30) u70 70),Z1480,Z1480⟩,(R (R Z2884 u24 24) u40 40),Z3978⟩,⟨⟨(R u79 Z658 79),(R Z6078 u70 70),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1874,(R Z7107 u30 30),Z1874,Z1874⟩,(R Z3199 u30 30),(R Z4578 u100 100)⟩,⟨⟨(R u88 (R u84 Z1003 84) 88),(R (R Z6694 u110 110) u118 118),(R u88 (R u84 Z1003 84) 88),(R u88 (R u84 Z1003 84) 88)⟩,⟨(R (R u106 Z2187 106) u110 110),(R Z7256 u82 82),(R (R u106 Z2187 106) u110 110),(R (R u106 Z2187 106) u110 110)⟩,Z3445,Z4848⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z5182 u107 107),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1330,(R Z6883 u118 118),Z1330,Z1330⟩,⟨Z2655,(R (R Z7730 u30 30) u118 118),Z2655,Z2655⟩,Z3746⟩,⟨⟨(R u65 Z447 65),(R (R Z5762 u100 100) u107 107),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R (R Z1548 u86 86) u96 96),(R Z6993 u70 70),(R (R Z1548 u86 86) u96 96),(R (R Z1548 u86 86) u96 96)⟩,Z2965,Z4048⟩,⟨⟨(R (R (R Z723 u70 70) u80 80) u110 110),(R Z6154 u110 110),(R (R (R Z723 u70 70) u80 80) u110 110),(R (R (R Z723 u70 70) u80 80) u110 110)⟩,⟨Z1929,(R (R Z7177 u30 30) u82 82),Z1929,Z1929⟩,(R u63 Z3244 63),(R Z4628 u107 107)⟩,⟨⟨(R Z1074 u86 86),(R (R Z6727 u70 70) u110 110),(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨Z2357,(R (R Z7290 u82 82) u118 118),Z2357,Z2357⟩,Z3503,Z4882⟩⟩,⟨⟨⟨Z194,(R Z5479 u124 124),Z194,Z194⟩,⟨Z1377,(R (R Z6905 u70 70) u82 82),Z1377,Z1377⟩,⟨(R u113 Z2743 113),(R Z7774 u118 118),(R u113 Z2743 113),(R u113 Z2743 113)⟩,Z3813⟩,⟨⟨(R u106 Z505 106),(R Z5814 u124 124),(R u106 Z505 106),(R u106 Z505 106)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z7024 u70 70),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,(R u63 Z3025 63),(R (R Z4116 u76 76) u124 124)⟩,⟨⟨(R u79 Z752 79),(R (R Z6218 u82 82) u110 110),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R Z1999 u40 40),(R Z7199 u82 82),(R Z1999 u40 40),(R Z1999 u40 40)⟩,Z3319,(R Z4732 u124 124)⟩,⟨⟨(R u88 Z1156 88),(R Z6756 u82 82),(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨(R u113 Z2526 113),Z7450,(R u113 Z2526 113),(R u113 Z2526 113)⟩,Z3572,(R Z4966 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z4978 u76 76),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u88 Z1165 88),(R Z6763 u82 82),(R u88 Z1165 88),(R u88 Z1165 88)⟩,⟨(R u113 Z2531 113),(R (R Z7484 u110 110) u118 118),(R u113 Z2531 113),(R u113 Z2531 113)⟩,Z3613⟩,⟨⟨(R u1 Z213 1),(R Z5522 u100 100),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1388,(R (R Z6911 u70 70) u82 82),Z1388,Z1388⟩,⟨(R u22 Z2763 22),(R Z7794 u118 118),(R u22 Z2763 22),(R u22 Z2763 22)⟩,Z3829⟩,⟨⟨(R u15 Z518 15),(R Z5827 u107 107),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R Z1734 u42 42),(R (R Z7033 u70 70) u110 110),(R Z1734 u42 42),(R Z1734 u42 42)⟩,Z3073,Z4154⟩,⟨⟨(R u32 (R u15 Z761 15) 32),(R Z6230 u82 82),(R u32 (R u15 Z761 15) 32),(R u32 (R u15 Z761 15) 32)⟩,⟨(R u104 Z2007 104),(R Z7218 u82 82),(R u104 Z2007 104),(R u104 Z2007 104)⟩,Z3325,(R Z4739 u76 76)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z5023 u76 76) u107 107),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1273,Z6826,Z1273,Z1273⟩,⟨(R u49 Z2548 49),(R (R Z7639 u30 30) u110 110),(R u49 Z2548 49),(R u49 Z2548 49)⟩,Z3647⟩,⟨⟨(R u15 Z302 15),(R Z5584 u124 124),(R u15 Z302 15),(R u15 Z302 15)⟩,⟨(R (R (R Z1443 u76 76) u96 96) u124 124),(R Z6936 u70 70),(R (R (R Z1443 u76 76) u96 96) u124 124),(R (R (R Z1443 u76 76) u96 96) u124 124)⟩,(R u127 Z2837 127),Z3874⟩,⟨⟨Z618,(R (R Z6034 u70 70) u82 82),Z618,Z618⟩,⟨(R (R Z1812 u100 100) u107 107),(R Z7064 u110 110),(R (R Z1812 u100 100) u107 107),(R (R Z1812 u100 100) u107 107)⟩,(R u127 Z3154 127),(R Z4474 u100 100)⟩,⟨⟨(R Z941 u20 20),Z6558,(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R Z2108 u42 42),(R (R Z7238 u30 30) u82 82),(R Z2108 u42 42),(R Z2108 u42 42)⟩,Z3397,Z4808⟩⟩,⟨⟨⟨(R (R Z87 u70 70) u82 82),Z5112,(R (R Z87 u70 70) u82 82),(R (R Z87 u70 70) u82 82)⟩,⟨Z1303,Z6860,Z1303,Z1303⟩,⟨(R u113 Z2622 113),(R (R Z7683 u110 110) u118 118),(R u113 Z2622 113),(R u113 Z2622 113)⟩,Z3701⟩,⟨⟨(R u104 (R u88 Z389 88) 104),Z5677,(R u104 (R u88 Z389 88) 104),(R u104 (R u88 Z389 88) 104)⟩,⟨Z1491,(R (R Z6978 u70 70) u110 110),Z1491,Z1491⟩,(R u49 Z2920 49),(R Z4011 u100 100)⟩,⟨⟨Z676,(R (R Z6094 u70 70) u118 118),Z676,Z676⟩,⟨Z1896,(R Z7143 u118 118),Z1896,Z1896⟩,(R (R (R Z3224 u110 110) u118 118) u128 128),(R Z4587 u100 100)⟩,⟨⟨(R u84 (R Z1020 u82 82) 84),(R Z6711 u118 118),(R u84 (R Z1020 u82 82) 84),(R u84 (R Z1020 u82 82) 84)⟩,⟨Z2300,(R (R Z7268 u82 82) u110 110),Z2300,Z2300⟩,Z3464,(R Z4865 u100 100)⟩⟩,⟨⟨⟨Z139,Z5428,Z139,Z139⟩,⟨(R Z1339 u82 82),(R Z6889 u70 70),(R Z1339 u82 82),(R Z1339 u82 82)⟩,⟨(R Z2670 u20 20),Z7740,(R Z2670 u20 20),(R Z2670 u20 20)⟩,Z3765⟩,⟨⟨Z462,(R (R Z5778 u100 100) u107 107),Z462,Z462⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z7003 u70 70),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,(R Z2989 u42 42),(R (R Z4084 u76 76) u100 100)⟩,⟨⟨(R u15 Z731 15),(R Z6170 u82 82),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1934,(R Z7185 u82 82),Z1934,Z1934⟩,(R u127 Z3257 127),(R Z4676 u107 107)⟩,⟨⟨(R u22 Z1095 22),Z6735,(R u22 Z1095 22),(R u22 Z1095 22)⟩,⟨(R (R Z2374 u42 42) u48 48),(R Z7344 u30 30),(R (R Z2374 u42 42) u48 48),(R (R Z2374 u42 42) u48 48)⟩,Z3528,(R Z4901 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4988 u76 76),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u88 (R u84 Z1215 84) 88),Z6784,(R u88 (R u84 Z1215 84) 88),(R u88 (R u84 Z1215 84) 88)⟩,⟨(R u113 Z2535 113),(R Z7576 u118 118),(R u113 Z2535 113),(R u113 Z2535 113)⟩,Z3617⟩,⟨⟨(R u65 Z238 65),(R (R Z5549 u100 100) u124 124),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1393,(R (R Z6916 u70 70) u82 82),Z1393,Z1393⟩,⟨(R u22 Z2769 22),(R Z7812 u110 110),(R u22 Z2769 22),(R u22 Z2769 22)⟩,Z3842⟩,⟨⟨(R u79 Z550 79),(R (R Z5860 u107 107) u124 124),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u106 Z1755 106),(R Z7038 u82 82),(R u106 Z1755 106),(R u106 Z1755 106)⟩,(R Z3094 u44 44),Z4334⟩,⟨⟨Z811,(R Z6406 u30 30),Z811,Z811⟩,⟨(R u104 Z2059 104),(R Z7224 u82 82),(R u104 Z2059 104),(R u104 Z2059 104)⟩,Z3351,(R (R Z4745 u76 76) u107 107)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z5030 u76 76) u107 107),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1283,(R Z6836 u30 30),Z1283,Z1283⟩,⟨(R u113 Z2569 113),Z7644,(R u113 Z2569 113),(R u113 Z2569 113)⟩,Z3661⟩,⟨⟨(R u15 Z320 15),(R (R Z5615 u100 100) u124 124),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1467,(R Z6943 u70 70),Z1467,Z1467⟩,(R u127 Z2850 127),Z3879⟩,⟨⟨(R u15 Z634 15),(R Z6050 u70 70),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1821,Z7081,Z1821,Z1821⟩,(R u127 Z3166 127),(R Z4555 u100 100)⟩,⟨⟨(R u84 Z951 84),(R Z6595 u118 118),(R u84 Z951 84),(R u84 Z951 84)⟩,⟨(R u108 (R u106 Z2166 106) 108),(R (R Z7245 u30 30) u82 82),(R u108 (R u106 Z2166 106) 108),(R u108 (R u106 Z2166 106) 108)⟩,Z3417,Z4823⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z5149 u100 100),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1317,(R Z6872 u118 118),Z1317,Z1317⟩,⟨(R u113 Z2633 113),(R (R Z7693 u30 30) u110 110),(R u113 Z2633 113),(R u113 Z2633 113)⟩,Z3719⟩,⟨⟨(R u1 Z415 1),(R Z5707 u124 124),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1496,(R (R Z6982 u30 30) u70 70),Z1496,Z1496⟩,(R u113 Z2943 113),Z4032⟩,⟨⟨(R Z692 u30 30),(R Z6102 u82 82),(R Z692 u30 30),(R Z692 u30 30)⟩,⟨Z1911,(R Z7167 u110 110),Z1911,Z1911⟩,(R (R (R Z3229 u110 110) u118 118) u128 128),Z4601⟩,⟨⟨Z1038,(R Z6716 u70 70),Z1038,Z1038⟩,⟨Z2339,(R (R Z7279 u82 82) u110 110),Z2339,Z2339⟩,Z3489,(R Z4870 u107 107)⟩⟩,⟨⟨⟨Z152,(R Z5465 u100 100),Z152,Z152⟩,⟨Z1355,(R (R Z6897 u70 70) u110 110),Z1355,Z1355⟩,⟨(R (R Z2694 u100 100) u124 124),(R Z7763 u110 110),(R (R Z2694 u100 100) u124 124),(R (R Z2694 u100 100) u124 124)⟩,Z3773⟩,⟨⟨(R Z483 u42 42),(R (R Z5788 u100 100) u124 124),(R Z483 u42 42),(R Z483 u42 42)⟩,⟨(R u32 (R (R Z1629 u30 30) u31 31) 32),(R Z7008 u70 70),(R u32 (R (R Z1629 u30 30) u31 31) 32),(R u32 (R (R Z1629 u30 30) u31 31) 32)⟩,(R u106 Z3008 106),(R Z4092 u76 76)⟩,⟨⟨(R u15 Z737 15),(R (R Z6190 u30 30) u82 82),(R u15 Z737 15),(R u15 Z737 15)⟩,⟨Z1944,(R Z7190 u82 82),Z1944,Z1944⟩,(R u63 Z3266 63),(R Z4692 u107 107)⟩,⟨⟨(R (R (R u22 Z1102 22) u24 24) u30 30),Z6747,(R (R (R u22 Z1102 22) u24 24) u30 30),(R (R (R u22 Z1102 22) u24 24) u30 30)⟩,⟨(R u49 Z2509 49),(R Z7397 u118 118),(R u49 Z2509 49),(R u49 Z2509 49)⟩,Z3540,(R Z4908 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4993 u76 76),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1236,Z6809,Z1236,Z1236⟩,⟨(R u113 Z2540 113),Z7594,(R u113 Z2540 113),(R u113 Z2540 113)⟩,Z3632⟩,⟨⟨(R u22 Z259 22),Z5556,(R u22 Z259 22),(R u22 Z259 22)⟩,⟨(R u32 Z1400 32),(R Z6923 u70 70),(R u32 Z1400 32),(R u32 Z1400 32)⟩,⟨(R u63 Z2808 63),(R (R Z7838 u110 110) u118 118),(R u63 Z2808 63),(R u63 Z2808 63)⟩,Z3854⟩,⟨⟨Z568,Z5923,Z568,Z568⟩,⟨(R Z1761 u100 100),(R Z7043 u82 82),(R Z1761 u100 100),(R Z1761 u100 100)⟩,(R u63 Z3126 63),(R Z4383 u100 100)⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R Z6450 u30 30),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u112 (R u104 Z2070 104) 112),(R Z7228 u82 82),(R u112 (R u104 Z2070 104) 112),(R u112 (R u104 Z2070 104) 112)⟩,Z3359,(R Z4750 u76 76)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R (R Z5045 u76 76) u107 107) u124 124),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1288,(R Z6846 u118 118),Z1288,Z1288⟩,⟨Z2594,Z7652,Z2594,Z2594⟩,Z3670⟩,⟨⟨(R u79 Z346 79),(R Z5630 u124 124),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R (R Z1471 u30 30) u31 31),(R Z6965 u70 70),(R (R Z1471 u30 30) u31 31),(R (R Z1471 u30 30) u31 31)⟩,Z2870,Z3886⟩,⟨⟨(R u79 Z647 79),(R Z6063 u70 70),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R (R Z1843 u40 40) u44 44),Z7098,(R (R Z1843 u40 40) u44 44),(R (R Z1843 u40 40) u44 44)⟩,Z3183,(R Z4559 u100 100)⟩,⟨⟨Z969,(R Z6659 u110 110),Z969,Z969⟩,⟨(R u108 (R u106 Z2177 106) 108),(R Z7249 u82 82),(R u108 (R u106 Z2177 106) 108),(R u108 (R u106 Z2177 106) 108)⟩,Z3434,(R Z4836 u124 124)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z5159 u107 107),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1324,(R Z6880 u110 110),Z1324,Z1324⟩,⟨Z2645,(R Z7702 u30 30),Z2645,Z2645⟩,Z3739⟩,⟨⟨(R u65 Z437 65),(R Z5758 u100 100),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1536,(R (R (R Z6990 u30 30) u70 70) u118 118),Z1536,Z1536⟩,(R u113 Z2955 113),(R Z4044 u124 124)⟩,⟨⟨(R (R (R Z719 u70 70) u80 80) u110 110),(R Z6126 u30 30),(R (R (R Z719 u70 70) u80 80) u110 110),(R (R (R Z719 u70 70) u80 80) u110 110)⟩,⟨Z1922,(R Z7172 u118 118),Z1922,Z1922⟩,(R u63 Z3238 63),(R Z4616 u124 124)⟩,⟨⟨(R Z1070 u86 86),(R Z6722 u70 70),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨(R (R Z2345 u110 110) u111 111),(R (R Z7287 u82 82) u110 110),(R (R Z2345 u110 110) u111 111),(R (R Z2345 u110 110) u111 111)⟩,Z3496,(R Z4877 u107 107)⟩⟩,⟨⟨⟨(R Z165 u20 20),Z5473,(R Z165 u20 20),(R Z165 u20 20)⟩,⟨Z1369,(R (R Z6901 u70 70) u82 82),Z1369,Z1369⟩,⟨(R u49 Z2719 49),(R Z7768 u118 118),(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3797⟩,⟨⟨(R u106 Z495 106),(R Z5802 u107 107),(R u106 Z495 106),(R u106 Z495 106)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z7014 u70 70) u118 118),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,Z3018,(R Z4109 u76 76)⟩,⟨⟨(R u79 Z748 79),(R Z6202 u82 82),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R (R (R Z1975 u70 70) u110 110) u118 118),(R Z7194 u82 82),(R (R (R Z1975 u70 70) u110 110) u118 118),(R (R (R Z1975 u70 70) u110 110) u118 118)⟩,(R u63 (R u32 Z3273 32) 63),(R Z4724 u124 124)⟩,⟨⟨(R (R Z1150 u24 24) u31 31),(R (R Z6753 u30 30) u82 82),(R (R Z1150 u24 24) u31 31),(R (R Z1150 u24 24) u31 31)⟩,⟨(R u49 Z2518 49),(R Z7434 u30 30),(R u49 Z2518 49),(R u49 Z2518 49)⟩,Z3559,(R (R Z4919 u76 76) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z5018 u76 76) u100 100),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1260,Z6817,Z1260,Z1260⟩,⟨(R u49 Z2544 49),(R Z7621 u118 118),(R u49 Z2544 49),(R u49 Z2544 49)⟩,Z3639⟩,⟨⟨(R u22 Z266 22),(R Z5564 u124 124),(R u22 Z266 22),(R u22 Z266 22)⟩,⟨(R u32 Z1407 32),(R (R Z6930 u70 70) u118 118),(R u32 Z1407 32),(R u32 Z1407 32)⟩,⟨(R u63 Z2820 63),(R (R Z7851 u110 110) u118 118),(R u63 Z2820 63),(R u63 Z2820 63)⟩,Z3863⟩,⟨⟨Z582,Z5990,Z582,Z582⟩,⟨Z1787,(R (R Z7049 u82 82) u110 110),Z1787,Z1787⟩,(R u63 Z3140 63),(R Z4400 u107 107)⟩,⟨⟨(R Z888 u20 20),(R (R Z6518 u30 30) u110 110),(R Z888 u20 20),(R Z888 u20 20)⟩,⟨Z2083,(R (R Z7234 u82 82) u110 110),Z2083,Z2083⟩,Z3392,(R Z4766 u124 124)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z5056 u76 76) u124 124),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1296,(R Z6852 u110 110),Z1296,Z1296⟩,⟨(R u49 Z2598 49),(R Z7663 u110 110),(R u49 Z2598 49),(R u49 Z2598 49)⟩,Z3683⟩,⟨⟨(R (R Z376 u24 24) u40 40),(R Z5663 u100 100),(R (R Z376 u24 24) u40 40),(R (R Z376 u24 24) u40 40)⟩,⟨Z1481,(R Z6972 u70 70),Z1481,Z1481⟩,(R (R Z2885 u24 24) u40 40),Z3990⟩,⟨⟨(R u79 Z659 79),(R Z6079 u70 70),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1879,(R Z7116 u118 118),Z1879,Z1879⟩,(R Z3201 u30 30),(R Z4579 u100 100)⟩,⟨⟨(R u84 Z1006 84),(R (R Z6695 u110 110) u118 118),(R u84 Z1006 84),(R u84 Z1006 84)⟩,⟨(R Z2210 u44 44),(R Z7262 u82 82),(R Z2210 u44 44),(R Z2210 u44 44)⟩,Z3455,(R Z4859 u100 100)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z5190 u124 124),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1333,(R (R Z6884 u70 70) u82 82),Z1333,Z1333⟩,⟨Z2658,(R (R Z7732 u30 30) u118 118),Z2658,Z2658⟩,Z3747⟩,⟨⟨(R u65 Z449 65),(R Z5765 u100 100),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R Z1549 u96 96),(R (R Z6997 u70 70) u110 110),(R Z1549 u96 96),(R Z1549 u96 96)⟩,Z2966,(R Z4068 u76 76)⟩,⟨⟨(R u15 Z726 15),Z6159,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1930,(R Z7179 u82 82),Z1930,Z1930⟩,(R u63 (R Z3247 u31 31) 63),Z4638⟩,⟨⟨Z1075,(R Z6728 u70 70),Z1075,Z1075⟩,⟨Z2358,(R Z7291 u82 82),Z2358,Z2358⟩,Z3505,(R Z4891 u107 107)⟩⟩,⟨⟨⟨(R u1 Z200 1),Z5480,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1381,(R (R (R Z6906 u30 30) u70 70) u82 82),Z1381,Z1381⟩,⟨(R u113 Z2744 113),Z7784,(R u113 Z2744 113),(R u113 Z2744 113)⟩,Z3823⟩,⟨⟨(R Z506 u76 76),Z5815,(R Z506 u76 76),(R Z506 u76 76)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z7025 u70 70) u118 118),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,(R u63 Z3037 63),(R Z4120 u76 76)⟩,⟨⟨(R u79 Z754 79),(R (R Z6219 u82 82) u110 110),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R Z2001 u40 40),(R Z7201 u82 82),(R Z2001 u40 40),(R Z2001 u40 40)⟩,Z3320,(R Z4733 u76 76)⟩,⟨⟨(R u88 Z1158 88),(R Z6758 u82 82),(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨(R u113 Z2527 113),(R Z7451 u118 118),(R u113 Z2527 113),(R u113 Z2527 113)⟩,Z3575,(R (R Z4969 u76 76) u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R (R Z4981 u76 76) u100 100),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1167,(R Z6777 u118 118),Z1167,Z1167⟩,⟨(R u113 Z2532 113),(R Z7486 u118 118),(R u113 Z2532 113),(R u113 Z2532 113)⟩,Z3614⟩,⟨⟨(R u65 Z232 65),(R Z5542 u100 100),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1389,(R (R (R Z6913 u70 70) u82 82) u110 110),Z1389,Z1389⟩,⟨(R u22 Z2766 22),Z7795,(R u22 Z2766 22),(R u22 Z2766 22)⟩,Z3830⟩,⟨⟨(R u15 Z519 15),(R Z5835 u124 124),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1735,(R (R Z7034 u70 70) u118 118),Z1735,Z1735⟩,Z3082,(R Z4182 u124 124)⟩,⟨⟨(R u15 Z763 15),(R Z6231 u82 82),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R u104 Z2009 104),(R Z7219 u82 82),(R u104 Z2009 104),(R u104 Z2009 104)⟩,Z3326,(R (R Z4741 u76 76) u100 100)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z5026 u76 76),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1274,(R Z6827 u118 118),Z1274,Z1274⟩,⟨(R u49 Z2549 49),(R (R Z7641 u30 30) u118 118),(R u49 Z2549 49),(R u49 Z2549 49)⟩,Z3649⟩,⟨⟨(R u15 Z305 15),Z5585,(R u15 Z305 15),(R u15 Z305 15)⟩,⟨Z1447,(R Z6937 u70 70),Z1447,Z1447⟩,(R u127 Z2846 127),Z3875⟩,⟨⟨(R u15 Z621 15),(R (R Z6035 u70 70) u82 82),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R (R Z1813 u100 100) u107 107),(R Z7066 u118 118),(R (R Z1813 u100 100) u107 107),(R (R Z1813 u100 100) u107 107)⟩,(R u127 Z3163 127),Z4478⟩,⟨⟨(R u84 Z948 84),(R Z6562 u118 118),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨(R Z2135 u107 107),(R (R Z7240 u30 30) u82 82),(R Z2135 u107 107),(R Z2135 u107 107)⟩,Z3412,Z4812⟩⟩,⟨⟨⟨Z88,(R Z5113 u124 124),Z88,Z88⟩,⟨Z1304,(R Z6861 u118 118),Z1304,Z1304⟩,⟨(R u113 Z2623 113),(R Z7685 u118 118),(R u113 Z2623 113),(R u113 Z2623 113)⟩,Z3703⟩,⟨⟨(R u104 (R u88 Z398 88) 104),(R Z5685 u124 124),(R u104 (R u88 Z398 88) 104),(R u104 (R u88 Z398 88) 104)⟩,⟨Z1493,(R Z6979 u70 70),Z1493,Z1493⟩,(R u49 Z2921 49),Z4014⟩,⟨⟨Z678,(R (R Z6095 u70 70) u118 118),Z678,Z678⟩,⟨Z1897,Z7144,Z1897,Z1897⟩,(R (R Z3225 u118 118) u128 128),(R Z4588 u100 100)⟩,⟨⟨Z1023,(R Z6713 u70 70),Z1023,Z1023⟩,⟨Z2314,(R Z7269 u82 82),Z2314,Z2314⟩,Z3465,(R (R Z4866 u100 100) u124 124)⟩⟩,⟨⟨⟨Z141,(R Z5429 u124 124),Z141,Z141⟩,⟨(R Z1340 u82 82),(R (R Z6890 u30 30) u70 70),(R Z1340 u82 82),(R Z1340 u82 82)⟩,⟨(R Z2671 u20 20),(R Z7744 u110 110),(R Z2671 u20 20),(R Z2671 u20 20)⟩,Z3767⟩,⟨⟨Z471,(R (R Z5781 u100 100) u124 124),Z471,Z471⟩,⟨(R u127 (R u79 Z1599 79) 127),(R (R Z7005 u70 70) u110 110),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,(R Z2990 u42 42),(R Z4086 u76 76)⟩,⟨⟨(R u15 Z732 15),(R Z6174 u82 82),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1941,(R (R Z7186 u82 82) u118 118),Z1941,Z1941⟩,(R u127 Z3261 127),(R Z4682 u107 107)⟩,⟨⟨(R (R (R u22 Z1098 22) u24 24) u30 30),Z6738,(R (R (R u22 Z1098 22) u24 24) u30 30),(R (R (R u22 Z1098 22) u24 24) u30 30)⟩,⟨(R u63 (R u15 Z2417 15) 63),(R (R Z7351 u30 30) u118 118),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,Z3531,Z4902⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4989 u76 76) u124 124),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u88 (R u84 Z1227 84) 88),Z6790,(R u88 (R u84 Z1227 84) 88),(R u88 (R u84 Z1227 84) 88)⟩,⟨(R u113 Z2536 113),(R Z7578 u30 30),(R u113 Z2536 113),(R u113 Z2536 113)⟩,Z3618⟩,⟨⟨(R u65 Z239 65),(R Z5550 u100 100),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1394,(R Z6917 u70 70),Z1394,Z1394⟩,⟨(R u22 Z2773 22),(R (R Z7813 u110 110) u118 118),(R u22 Z2773 22),(R u22 Z2773 22)⟩,Z3847⟩,⟨⟨(R u79 Z555 79),(R Z5872 u124 124),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u106 Z1756 106),(R Z7040 u82 82),(R u106 Z1756 106),(R u106 Z1756 106)⟩,(R Z3096 u44 44),(R Z4364 u124 124)⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R Z6434 u110 110),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R u104 Z2060 104),(R (R Z7225 u82 82) u118 118),(R u104 Z2060 104),(R u104 Z2060 104)⟩,Z3352,(R Z4746 u76 76)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z5033 u76 76),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1285,(R (R Z6837 u30 30) u118 118),Z1285,Z1285⟩,⟨(R u113 Z2570 113),(R Z7648 u110 110),(R u113 Z2570 113),(R u113 Z2570 113)⟩,Z3665⟩,⟨⟨(R u79 Z335 79),(R Z5616 u100 100),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨(R (R Z1468 u30 30) u31 31),(R Z6945 u70 70),(R (R Z1468 u30 30) u31 31),(R (R Z1468 u30 30) u31 31)⟩,(R u127 Z2852 127),Z3880⟩,⟨⟨Z643,(R Z6054 u70 70),Z643,Z643⟩,⟨Z1822,Z7095,Z1822,Z1822⟩,Z3175,(R Z4556 u100 100)⟩,⟨⟨(R u84 Z952 84),Z6607,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R u106 Z2170 106),(R (R (R Z7246 u30 30) u82 82) u118 118),(R u106 Z2170 106),(R u106 Z2170 106)⟩,Z3418,(R Z4824 u124 124)⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z5151 u100 100) u107 107),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1318,Z6873,Z1318,Z1318⟩,⟨(R u113 Z2634 113),(R Z7694 u30 30),(R u113 Z2634 113),(R u113 Z2634 113)⟩,Z3721⟩,⟨⟨(R u1 Z424 1),(R Z5753 u100 100),(R u1 Z424 1),(R u1 Z424 1)⟩,⟨Z1499,(R (R Z6986 u30 30) u70 70),Z1499,Z1499⟩,(R u113 Z2947 113),Z4038⟩,⟨⟨(R Z695 u30 30),(R Z6103 u82 82),(R Z695 u30 30),(R Z695 u30 30)⟩,⟨Z1918,(R (R Z7168 u110 110) u118 118),Z1918,Z1918⟩,(R u63 Z3232 63),Z4602⟩,⟨⟨Z1049,(R Z6719 u70 70),Z1049,Z1049⟩,⟨(R (R Z2342 u110 110) u111 111),(R Z7280 u82 82),(R (R Z2342 u110 110) u111 111),(R (R Z2342 u110 110) u111 111)⟩,Z3491,Z4873⟩⟩,⟨⟨⟨Z159,(R (R Z5467 u100 100) u107 107),Z159,Z159⟩,⟨Z1356,(R Z6898 u70 70),Z1356,Z1356⟩,⟨Z2700,(R (R Z7764 u110 110) u118 118),Z2700,Z2700⟩,Z3774⟩,⟨⟨(R Z484 u42 42),(R Z5790 u107 107),(R Z484 u42 42),(R Z484 u42 42)⟩,⟨(R u32 (R (R (R Z1630 u24 24) u30 30) u31 31) 32),(R Z7010 u70 70),(R u32 (R (R (R Z1630 u24 24) u30 30) u31 31) 32),(R u32 (R (R (R Z1630 u24 24) u30 30) u31 31) 32)⟩,(R u106 Z3010 106),(R (R Z4098 u76 76) u107 107)⟩,⟨⟨(R u15 Z739 15),(R Z6194 u82 82),(R u15 Z739 15),(R u15 Z739 15)⟩,⟨(R Z1946 u40 40),(R (R Z7191 u30 30) u82 82),(R Z1946 u40 40),(R Z1946 u40 40)⟩,(R u63 (R u32 Z3268 32) 63),Z4700⟩,⟨⟨Z1129,(R Z6749 u82 82),Z1129,Z1129⟩,⟨(R u49 Z2510 49),Z7422,(R u49 Z2510 49),(R u49 Z2510 49)⟩,Z3542,(R (R Z4911 u76 76) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z5012 u76 76) u100 100),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1241,Z6812,Z1241,Z1241⟩,⟨Z2541,Z7596,Z2541,Z2541⟩,Z3633⟩,⟨⟨(R u22 Z261 22),(R Z5557 u124 124),(R u22 Z261 22),(R u22 Z261 22)⟩,⟨(R u32 Z1401 32),(R Z6924 u70 70),(R u32 Z1401 32),(R u32 Z1401 32)⟩,⟨(R u63 Z2811 63),(R Z7840 u118 118),(R u63 Z2811 63),(R u63 Z2811 63)⟩,Z3858⟩,⟨⟨Z573,(R Z5954 u70 70),Z573,Z573⟩,⟨Z1765,(R Z7044 u82 82),Z1765,Z1765⟩,(R u63 Z3127 63),(R Z4384 u100 100)⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R Z6486 u118 118),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u112 (R u104 Z2071 104) 112),(R Z7229 u82 82),(R u112 (R u104 Z2071 104) 112),(R u112 (R u104 Z2071 104) 112)⟩,Z3372,Z4753⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z5048 u76 76),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1290,Z6847,Z1290,Z1290⟩,⟨(R u49 Z2595 49),(R Z7656 u110 110),(R u49 Z2595 49),(R u49 Z2595 49)⟩,Z3671⟩,⟨⟨Z349,(R Z5640 u107 107),Z349,Z349⟩,⟨Z1478,(R Z6968 u70 70),Z1478,Z1478⟩,(R (R Z2882 u24 24) u40 40),(R Z3935 u100 100)⟩,⟨⟨(R u79 Z648 79),(R Z6066 u70 70),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1871,Z7104,Z1871,Z1871⟩,Z3188,(R (R Z4568 u100 100) u107 107)⟩,⟨⟨(R u88 (R u84 Z1001 84) 88),(R Z6666 u118 118),(R u88 (R u84 Z1001 84) 88),(R u88 (R u84 Z1001 84) 88)⟩,⟨(R u108 (R u106 Z2178 106) 108),(R Z7254 u82 82),(R u108 (R u106 Z2178 106) 108),(R u108 (R u106 Z2178 106) 108)⟩,Z3436,Z4837⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z5163 u124 124),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1326,(R Z6881 u118 118),Z1326,Z1326⟩,⟨Z2647,(R (R Z7703 u30 30) u118 118),Z2647,Z2647⟩,Z3742⟩,⟨⟨(R u65 Z440 65),(R (R Z5759 u100 100) u124 124),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1545,(R (R Z6991 u30 30) u70 70),Z1545,Z1545⟩,(R u113 Z2956 113),Z4045⟩,⟨⟨(R (R Z720 u80 80) u110 110),Z6135,(R (R Z720 u80 80) u110 110),(R (R Z720 u80 80) u110 110)⟩,⟨Z1923,(R Z7173 u82 82),Z1923,Z1923⟩,(R u63 Z3239 63),Z4618⟩,⟨⟨(R Z1071 u86 86),(R Z6723 u70 70),(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨(R Z2347 u111 111),(R (R (R Z7288 u82 82) u110 110) u118 118),(R Z2347 u111 111),(R Z2347 u111 111)⟩,Z3498,Z4878⟩⟩,⟨⟨⟨(R Z167 u20 20),(R Z5475 u107 107),(R Z167 u20 20),(R Z167 u20 20)⟩,⟨Z1370,(R (R Z6902 u70 70) u82 82),Z1370,Z1370⟩,⟨(R u113 Z2738 113),(R Z7772 u110 110),(R u113 Z2738 113),(R u113 Z2738 113)⟩,Z3799⟩,⟨⟨(R u106 Z503 106),(R (R Z5805 u107 107) u124 124),(R u106 Z503 106),(R u106 Z503 106)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z7015 u70 70),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,(R u63 Z3019 63),(R Z4110 u76 76)⟩,⟨⟨(R u79 Z749 79),(R Z6203 u82 82),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1977,(R Z7196 u82 82),Z1977,Z1977⟩,Z3317,Z4725⟩,⟨⟨(R (R Z1153 u24 24) u31 31),(R Z6754 u82 82),(R (R Z1153 u24 24) u31 31),(R (R Z1153 u24 24) u31 31)⟩,⟨(R u49 Z2524 49),(R (R Z7442 u30 30) u118 118),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3560,(R (R Z4956 u76 76) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R (R Z5019 u76 76) u100 100) u124 124),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1262,Z6819,Z1262,Z1262⟩,⟨(R u49 Z2545 49),(R Z7630 u118 118),(R u49 Z2545 49),(R u49 Z2545 49)⟩,Z3641⟩,⟨⟨(R u22 Z267 22),(R Z5574 u107 107),(R u22 Z267 22),(R u22 Z267 22)⟩,⟨Z1410,(R Z6931 u70 70),Z1410,Z1410⟩,⟨(R u63 Z2823 63),(R Z7852 u118 118),(R u63 Z2823 63),(R u63 Z2823 63)⟩,Z3864⟩,⟨⟨(R Z587 u44 44),(R Z6022 u118 118),(R Z587 u44 44),(R Z587 u44 44)⟩,⟨Z1788,(R Z7050 u82 82),Z1788,Z1788⟩,(R u127 Z3151 127),Z4404⟩,⟨⟨Z917,(R Z6522 u30 30),Z917,Z917⟩,⟨(R Z2104 u42 42),(R Z7235 u82 82),(R Z2104 u42 42),(R Z2104 u42 42)⟩,Z3393,Z4767⟩⟩,⟨⟨⟨(R u65 Z63 65),Z5101,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1297,(R Z6854 u118 118),Z1297,Z1297⟩,⟨(R u49 Z2607 49),(R Z7665 u118 118),(R u49 Z2607 49),(R u49 Z2607 49)⟩,Z3686⟩,⟨⟨(R (R Z377 u24 24) u40 40),(R Z5664 u100 100),(R (R Z377 u24 24) u40 40),(R (R Z377 u24 24) u40 40)⟩,⟨Z1482,(R Z6973 u70 70),Z1482,Z1482⟩,(R u104 (R u88 Z2895 88) 104),Z3996⟩,⟨⟨(R u79 Z660 79),(R (R Z6086 u70 70) u110 110),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1892,(R (R Z7126 u30 30) u118 118),Z1892,Z1892⟩,(R Z3202 u30 30),(R (R Z4584 u100 100) u124 124)⟩,⟨⟨(R u88 (R u84 Z1013 84) 88),(R Z6702 u118 118),(R u88 (R u84 Z1013 84) 88),(R u88 (R u84 Z1013 84) 88)⟩,⟨(R Z2212 u44 44),(R (R Z7263 u82 82) u118 118),(R Z2212 u44 44),(R Z2212 u44 44)⟩,Z3456,(R Z4860 u100 100)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z5192 u124 124),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R Z1335 u82 82),(R Z6885 u70 70),(R Z1335 u82 82),(R Z1335 u82 82)⟩,⟨Z2661,Z7733,Z2661,Z2661⟩,Z3749⟩,⟨⟨(R u65 Z450 65),(R (R Z5766 u100 100) u124 124),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R (R Z1550 u86 86) u96 96),(R Z6998 u70 70),(R (R Z1550 u86 86) u96 96),(R (R Z1550 u86 86) u96 96)⟩,Z2969,(R (R Z4081 u76 76) u100 100)⟩,⟨⟨(R u15 Z727 15),(R Z6162 u118 118),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1931,(R Z7180 u82 82),Z1931,Z1931⟩,(R u127 Z3253 127),(R Z4642 u124 124)⟩,⟨⟨(R u22 Z1082 22),(R (R Z6729 u70 70) u118 118),(R u22 Z1082 22),(R u22 Z1082 22)⟩,⟨Z2368,(R (R Z7292 u82 82) u118 118),Z2368,Z2368⟩,Z3506,(R (R Z4892 u107 107) u124 124)⟩⟩,⟨⟨⟨(R u1 Z201 1),Z5502,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1382,(R (R Z6907 u70 70) u82 82),Z1382,Z1382⟩,⟨(R u113 Z2745 113),(R Z7785 u118 118),(R u113 Z2745 113),(R u113 Z2745 113)⟩,Z3826⟩,⟨⟨Z512,(R Z5816 u124 124),Z512,Z512⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z7026 u70 70),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,(R u127 Z3057 127),Z4136⟩,⟨⟨(R (R (R u79 Z757 79) u80 80) u111 111),(R Z6222 u82 82),(R (R (R u79 Z757 79) u80 80) u111 111),(R (R (R u79 Z757 79) u80 80) u111 111)⟩,⟨(R Z2002 u40 40),(R Z7215 u82 82),(R Z2002 u40 40),(R Z2002 u40 40)⟩,Z3321,(R Z4736 u76 76)⟩,⟨⟨(R u88 Z1159 88),(R (R Z6760 u82 82) u110 110),(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨(R u113 Z2528 113),Z7458,(R u113 Z2528 113),(R u113 Z2528 113)⟩,Z3589,(R Z4970 u76 76)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p19868 ok19868)
