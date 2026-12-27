import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1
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
private def s37262 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3490073) (lf 14966784080) (lf 57349)) (node (lf 1564827) (lf 927820693310210064) (lf 118759605043220) (lf 1564827)) (node (lf 1035941177349128326) (lf 11677319212) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 7181262891) (lf 9150539936938691559502) (lf 7181262891) (lf 7181262891))) (node (node (lf 2885787659) (lf 3260741) (lf 122610043666506) (lf 2885787659)) (node (lf 128655344124075) (lf 8043618164838932889616) (lf 118758664699946) (lf 128655344124075)) (node (lf 118211795902611) (lf 1117009263874179116) (lf 118211795902611) (lf 118211795902611)) (node (lf 132507192107241) (lf 909801897895477256) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 720655664502898824) (lf 3211631) (lf 828739306377019400) (lf 720655664502898824)) (node (lf 64325524299797) (lf 136347495268376) (lf 1044943972181000240) (lf 64325524299797)) (node (lf 136354476007636) (lf 9150593962542034059310) (lf 136354476007636) (lf 136354476007636)) (node (lf 16577781975) (lf 1004400583371014164) (lf 16577781975) (lf 16577781975))) (node (node (lf 1261025489527685128) (lf 107214866432044) (lf 8560054939110678544396) (lf 1261025489527685128)) (node (lf 68723839311901) (lf 6862972507520915324956) (lf 882808886426894396) (lf 68723839311901)) (node (lf 1876163) (lf 8265006138411358617658) (lf 1876163) (lf 1876163)) (node (lf 1139548161054703804) (lf 122610043404330) (lf 1139548161054703804) (lf 1139548161054703804)))) (node (node (node (lf 1597579) (lf 3309863) (lf 118760075132988) (lf 1597579)) (node (lf 4362346513) (lf 8264843985735028801552) (lf 9002893894868871446548) (lf 4362346513)) (node (lf 8634058124478159274122) (lf 138546787024940) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 110016824881924623630630956) (lf 8855419056655101018196) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 15944059559941) (lf 3178833) (lf 127556167467088) (lf 15944059559941)) (node (lf 11068532865974057410572) (lf 119856431841296) (lf 8707746001783609655338) (lf 11068532865974057410572)) (node (lf 64327135158341) (lf 819750793317351470) (lf 64327135158341) (lf 64327135158341)) (node (lf 16846332147) (lf 1098953083654496264) (lf 16846332147) (lf 16846332147))) (node (node (lf 12013707411) (lf 3473785) (lf 8707628889501600137224) (lf 12013707411)) (node (lf 7010591510958326464662) (lf 426008) (lf 129756868476976) (lf 7010591510958326464662)) (node (lf 9224371956382669815962) (lf 12885426228) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 136905775456473) (lf 81370236551188) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 12550627467) (lf 954858784151683107) (lf 891813890684928012) (lf 12550627467)) (node (lf 532543) (lf 1008892084880834588) (lf 945863680062013508) (lf 532543)) (node (lf 1908965) (lf 116561118134336) (lf 1908965) (lf 1908965)) (node (lf 2056415) (lf 107764957872176) (lf 2056415) (lf 2056415)))) (node (node (node (lf 13221601413) (lf 3326257) (lf 118760409915460) (lf 13221601413)) (node (lf 56628003266567) (lf 1116971880478507024) (lf 6936741474914936373286) (lf 56628003266567)) (node (lf 100949364644900102929465414) (lf 1008908577555300396) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 7449960527) (lf 9298239996915272777818) (lf 7449960527) (lf 7449960527))) (node (node (lf 1140973579) (lf 3440987) (lf 1062972121699680338) (lf 1140973579)) (node (lf 35737416622125) (lf 9150548910053085855760) (lf 1062947375842476080) (lf 35737416622125)) (node (lf 119311307415701) (lf 9297978763947629002798) (lf 119311307415701) (lf 119311307415701)) (node (lf 66528305913909) (lf 882782499154460684) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 46732801187861) (lf 3539327) (lf 118759604944904) (lf 46732801187861)) (node (lf 94902964506261946789871642) (lf 15033171992) (lf 9003056040948131495986) (lf 94902964506261946789871642)) (node (lf 778331) (lf 1008919572671742004) (lf 778331) (lf 778331)) (node (lf 8389615675) (lf 846767993639108646) (lf 8389615675) (lf 8389615675))) (node (node (lf 85837127663781805736280084) (lf 131954482479156) (lf 1098997065730392076) (lf 85837127663781805736280084)) (node (lf 106115624304800) (lf 116558702215196) (lf 134154915053660) (lf 106115624304800)) (node (lf 15638257863) (lf 116562057658446) (lf 15638257863) (lf 15638257863)) (node (lf 8657969249) (lf 6376095792) (lf 8657969249) (lf 8657969249)))) (node (node (node (lf 11208351879) (lf 3391803) (lf 1004418178912763974) (lf 11208351879)) (node (lf 15637733513) (lf 9664102416) (lf 7305757421183091310630) (lf 15637733513)) (node (lf 1513262256791076880) (lf 14630469676) (lf 1513262256791076880) (lf 1513262256791076880)) (node (lf 62129856913489) (lf 1004393985495842824) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 9346855575561) (lf 3162467) (lf 127558314950748) (lf 9346855575561)) (node (lf 30240126951443) (lf 981870486713761816) (lf 945859281344233520) (lf 30240126951443)) (node (lf 119311441649815) (lf 8043708253324154880046) (lf 119311441649815) (lf 119311441649815)) (node (lf 1135041812513980628) (lf 122610043158540) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 5838675991) (lf 1116999919636250640) (lf 666609713886167052) (lf 5838675991)) (node (lf 1548349) (lf 783712100156801052) (lf 118760813297738) (lf 1548349)) (node (lf 15101313184) (lf 105565330604086) (lf 15101313184) (lf 15101313184)) (node (lf 68727732019293) (lf 105014769352746) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 270363) (lf 1008922877850550356) (lf 891794094777827348) (lf 270363)) (node (lf 15369674949) (lf 9298113862040845713436) (lf 15369674949) (lf 15369674949)) (node (lf 1621361844068098148) (lf 136353804124246) (lf 1621361844068098148) (lf 1621361844068098148)) (node (lf 3260681) (lf 882810542271004722) (lf 3260681) (lf 3260681))))) (node (node (node (node (lf 548869) (lf 3391773) (lf 12819300444) (lf 548869)) (node (lf 1826967) (lf 1116971880478343184) (lf 1098979474081218580) (lf 1826967)) (node (lf 58829979639883) (lf 1080959575597105196) (lf 58829979639883) (lf 58829979639883)) (node (lf 15906726059) (lf 8265123242996786741326) (lf 15906726059) (lf 15906726059))) (node (node (lf 5033385995) (lf 3211591) (lf 1044957722653294666) (lf 5033385995)) (node (lf 33538393350187) (lf 9297996761853464100880) (lf 6936777505910978658346) (lf 33538393350187)) (node (lf 133605361377491) (lf 1080981565829988396) (lf 133605361377491) (lf 133605361377491)) (node (lf 16175186152) (lf 122604673957896) (lf 16175186152) (lf 16175186152))) (node (node (lf 87970662170760) (lf 3457393) (lf 8707493781512778776584) (lf 87970662170760)) (node (lf 1387172460461703188) (lf 837765192095219736) (lf 115454224498736) (lf 1387172460461703188)) (node (lf 51133398278171) (lf 9298276001523035996206) (lf 51133398278171) (lf 51133398278171)) (node (lf 2039929) (lf 882786897200971796) (lf 2039929) (lf 2039929))) (node (node (lf 3959660571) (lf 1597484) (lf 846753699786522636) (lf 3959660571)) (node (lf 68723570745373) (lf 8043564128240474112028) (lf 1062952873400860732) (lf 68723570745373)) (node (lf 1990851) (lf 131953878499386) (lf 1990851) (lf 1990851)) (node (lf 1056891) (lf 1044957720505810986) (lf 1056891) (lf 1056891)))) (node (node (node (lf 872488965) (lf 3391789) (lf 1062972120223285308) (lf 872488965)) (node (lf 12953329821) (lf 783705503087034384) (lf 1098959680724140052) (lf 12953329821)) (node (lf 15906414733) (lf 927841584031383596) (lf 15906414733) (lf 15906414733)) (node (lf 13429788193594314358828) (lf 9150593983432754987092) (lf 13429788193594314358828) (lf 13429788193594314358828))) (node (node (lf 9887652990688889487364) (lf 3293521) (lf 129749620613200) (lf 9887652990688889487364)) (node (lf 61026049777679) (lf 138548129792016) (lf 1098997067743658026) (lf 61026049777679)) (node (lf 51132995510293) (lf 954858784151732270) (lf 51132995510293) (lf 51132995510293)) (node (lf 16577880243) (lf 1004384090159480844) (lf 16577880243) (lf 16577880243))) (node (node (lf 12013756563) (lf 3219847) (lf 882780298319101960) (lf 12013756563)) (node (lf 9076653868811560468630) (lf 138546787024920) (lf 134148203970608) (lf 9076653868811560468630)) (node (lf 68725718605909) (lf 1135012667535654964) (lf 68725718605909) (lf 68725718605909)) (node (lf 136905641238713) (lf 1062930883168428052) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 15944730714125) (lf 1116999921649516590) (lf 1044936278015803404) (lf 15944730714125)) (node (lf 1581247) (lf 8043600157037493141532) (lf 1062968272469459012) (lf 1581247)) (node (lf 16443547845) (lf 136352327729216) (lf 16443547845) (lf 16443547845)) (node (lf 2023615) (lf 108858027065392) (lf 2023615) (lf 2023615)))) (node (node (node (lf 1105927) (lf 3309875) (lf 1044942878508122180) (lf 1105927)) (node (lf 12282355879) (lf 6862972500923845558288) (lf 101166210220070) (lf 12282355879)) (node (lf 113813078204559) (lf 12885426220) (lf 113813078204559) (lf 113813078204559)) (node (lf 16175194343) (lf 122605479125012) (lf 16175194343) (lf 16175194343))) (node (node (lf 5301723143) (lf 3195229) (lf 14496292956) (lf 5301723143)) (node (lf 62126769446959) (lf 9298140877041540218896) (lf 108863999754288) (lf 62126769446959)) (node (lf 972894631594852500) (lf 9150422825756193669166) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 112434676543674628493180980) (lf 1004411577950584844) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 117108525670547) (lf 79169333854224) (lf 846751502105542664) (lf 117108525670547)) (node (lf 103916399648939) (lf 963883575726948376) (lf 103366441697340) (lf 103916399648939)) (node (lf 1827035) (lf 1008922871206674484) (lf 1827035) (lf 1827035)) (node (lf 16980599027) (lf 1004413778718703654) (lf 16980599027) (lf 16980599027))) (node (node (lf 86322065875085) (lf 1008913531129298998) (lf 828753600833699860) (lf 86322065875085)) (node (lf 614467) (lf 136349911810076) (lf 1099005860212703324) (lf 614467)) (node (lf 16577781959) (lf 131955220676686) (lf 16577781959) (lf 16577781959)) (node (lf 3187075) (lf 127550328922160) (lf 3187075) (lf 3187075)))) (node (node (node (lf 13356032135) (lf 3522875) (lf 1044943978019749958) (lf 13356032135)) (node (lf 15637880969) (lf 1008885487811067920) (lf 8707709970787567370278) (lf 15637880969)) (node (lf 1513271053890756624) (lf 16912449580) (lf 1513271053890756624) (lf 1513271053890756624)) (node (lf 62129722695729) (lf 74773166424072) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 18143082815497) (lf 3309923) (lf 134155384815708) (lf 18143082815497)) (node (lf 92487031319405306755432466) (lf 95660598984728) (lf 1062952873400696880) (lf 92487031319405306755432466)) (node (lf 9076798002144061571222) (lf 9298086850338686091310) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 8121147495) (lf 1044912086343999500) (lf 8121147495) (lf 8121147495))) (node (node (lf 12282159251) (lf 1597464) (lf 666609716838957068) (lf 12282159251)) (node (lf 68723839311931) (lf 864776894657429532) (lf 134152767570000) (lf 68723839311931)) (node (lf 942181) (lf 131953610063926) (lf 942181) (lf 942181)) (node (lf 68727329366077) (lf 860290894329774122) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 221207) (lf 1135026965952036954) (lf 81370034864148) (lf 221207)) (node (lf 56630687948871) (lf 8855419025868775440412) (lf 56630687948871) (lf 56630687948871)) (node (lf 136905372803301) (lf 136354072559706) (lf 136905372803301) (lf 136905372803301)) (node (lf 3195149) (lf 1044940128856637490) (lf 3195149) (lf 3195149))))) (node (node (node (node (lf 1106053) (lf 3359007) (lf 129755191378028) (lf 1106053)) (node (lf 1318945) (lf 702640710196887568) (lf 846758099175309332) (lf 1318945)) (node (lf 12175328513094792527882) (lf 102258474123308) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 16846250155) (lf 8855446074954330406990) (lf 16846250155) (lf 16846250155))) (node (node (lf 11476770955) (lf 3162443) (lf 1098989367538212938) (lf 11476770955)) (node (lf 59927477723179) (lf 8043645186436697161744) (lf 1062950678538584106) (lf 59927477723179)) (node (lf 8043744303020015894674) (lf 1117012562409111596) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 8255348851) (lf 74773166784520) (lf 8255348851) (lf 8255348851))) (node (node (lf 1812111379) (lf 3178869) (lf 972858892499451912) (lf 1812111379)) (node (lf 11437512784544503578662) (lf 954858784151683096) (lf 129749620490288) (lf 11437512784544503578662)) (node (lf 67626072629275) (lf 1008906378532012084) (lf 67626072629275) (lf 67626072629275)) (node (lf 13872528070710259515496) (lf 1004413777510744084) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 6107389979) (lf 123158389325868) (lf 76971988353036) (lf 6107389979)) (node (lf 139101174472861) (lf 9297942725255005323292) (lf 1098981670956793916) (lf 139101174472861)) (node (lf 7852597349) (lf 8855392020763685584954) (lf 7852597349) (lf 7852597349)) (node (lf 1007735) (lf 1098983323848310826) (lf 1007735) (lf 1007735)))) (node (node (node (lf 4630618117) (lf 3408175) (lf 1004411581708681284) (lf 4630618117)) (node (lf 15101075617) (lf 864770297587662864) (lf 118757188665364) (lf 15101075617)) (node (lf 15839346828) (lf 1008906378532012076) (lf 15839346828) (lf 15839346828)) (node (lf 139104396091621) (lf 8265123247394833252438) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 86321394720907) (lf 3227987) (lf 118761350226002) (lf 86321394720907)) (node (lf 96218744414351) (lf 8855364976076177129488) (lf 846774590507466800) (lf 96218744414351)) (node (lf 12544308438262509764628) (lf 1135002771930906670) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 9224480056519836713138) (lf 765688908842614796) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 1220629) (lf 3441021) (lf 118756382998536) (lf 1220629)) (node (lf 16711688377) (lf 954865381221548056) (lf 846777896961278002) (lf 16711688377)) (node (lf 53332555767837) (lf 14630469684) (lf 53332555767837) (lf 53332555767837)) (node (lf 1121531563521933496) (lf 860280998456541222) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 18143888187405) (lf 1597492) (lf 846753701128798220) (lf 18143888187405)) (node (lf 1581121) (lf 7822257242551085383708) (lf 8707908145663846449220) (lf 1581121)) (node (lf 7449944167) (lf 8043735284817523802176) (lf 7449944167) (lf 7449944167)) (node (lf 1126035162746568894) (lf 12818448432) (lf 1126035162746568894) (lf 1126035162746568894)))) (node (node (node (lf 4764803079) (lf 3424565) (lf 1062957271447494724) (lf 4764803079)) (node (lf 15503646887) (lf 8043564121643404345360) (lf 118758396264486) (lf 15503646887)) (node (lf 1071978770998050958) (lf 981890277923356716) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 16040943791) (lf 14497079391) (lf 16040943791) (lf 16040943791))) (node (node (lf 11745239183) (lf 3318163) (lf 129756869156972) (lf 11745239183)) (node (lf 62125695672337) (lf 9150666003643397701648) (lf 14497022000) (lf 62125695672337)) (node (lf 1761367) (lf 8855301942174068244526) (lf 1761367) (lf 1761367)) (node (lf 139104933028069) (lf 105012756348940) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 116558702747794) (lf 79169333919760) (lf 118756383260680) (lf 116558702747794)) (node (lf 138001394393259) (lf 1117009263874179096) (lf 1062952878501363772) (lf 138001394393259)) (node (lf 70925010313297) (lf 1008926169741606964) (lf 70925010313297) (lf 70925010313297)) (node (lf 16846315739) (lf 122606687322150) (lf 16846315739) (lf 16846315739))) (node (node (lf 103914654638221) (lf 15033983072) (lf 828755799856988180) (lf 103914654638221)) (node (lf 1663171) (lf 8043708243428550230044) (lf 1663171) (lf 1663171)) (node (lf 1908841) (lf 119860995244116) (lf 1908841) (lf 1908841)) (node (lf 3252619) (lf 129749620613168) (lf 3252619) (lf 3252619)))) (node (node (node (lf 13745036271621) (lf 3440961) (lf 1062972120894373958) (lf 13745036271621)) (node (lf 58827026571307) (lf 7822239221555506102288) (lf 1062968270456193062) (lf 58827026571307)) (node (lf 50033618214931) (lf 1008919572671741996) (lf 50033618214931) (lf 50033618214931)) (node (lf 62129454063665) (lf 122607895642120) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 44533509398541) (lf 3228009) (lf 1099005860212703327) (lf 44533509398541)) (node (lf 102266796662930) (lf 105557411594264) (lf 945863679390810160) (lf 102266796662930)) (node (lf 136903762043093) (lf 9150539919346505515054) (lf 136903762043093) (lf 136903762043093)) (node (lf 7986896951) (lf 1062972117002059788) (lf 7986896951) (lf 7986896951))) (node (node (lf 14429905047) (lf 85766403686428) (lf 747674507178983436) (lf 14429905047)) (node (lf 33539064438813) (lf 963856087935975452) (lf 127557845844072) (lf 33539064438813)) (node (lf 942187) (lf 8855419040162426601526) (lf 942187) (lf 942187)) (node (lf 114852675792889672658288700) (lf 891817740988891178) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 86441664369572614215221262) (lf 702640708586242064) (lf 828760197903564820) (lf 86441664369572614215221262)) (node (lf 12027664488512300269574) (lf 9150593952646429409308) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 1117024664621465828) (lf 138553498501216) (lf 1117024664621465828) (lf 1117024664621465828)) (node (lf 3457297) (lf 1098976173398679602) (lf 3457297) (lf 3457297))))) (node (node (node (node (lf 1138823) (lf 3162407) (lf 882810542942093372) (lf 1138823)) (node (lf 6509830173) (lf 85771570872336) (lf 7748515297854340235284) (lf 6509830173)) (node (lf 15772377291) (lf 116553870114860) (lf 15772377291) (lf 15772377291)) (node (lf 62129722712109) (lf 9298239990318203011150) (lf 62129722712109) (lf 62129722712109))) (node (node (lf 13624500363) (lf 3359055) (lf 14496292944) (lf 13624500363)) (node (lf 59926672416781) (lf 9298023783451228373008) (lf 8560136020396645777450) (lf 59926672416781)) (node (lf 1744981) (lf 1135030259721961516) (lf 1744981) (lf 1744981)) (node (lf 8255332435) (lf 1044957718224109576) (lf 8255332435) (lf 8255332435))) (node (node (lf 5570256915) (lf 3375481) (lf 6936723444023752441864) (lf 5570256915)) (node (lf 101717107957911) (lf 1080959575597105176) (lf 1062964968028782640) (lf 101717107957911)) (node (lf 1126021967331868874) (lf 954865381221548084) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 1693423836756607080) (lf 1004418175557320724) (lf 1693423836756607080) (lf 1693423836756607080))) (node (node (lf 12550643867) (lf 136352529055788) (lf 8560090967907697573900) (lf 12550643867)) (node (lf 1135012671898730652) (lf 10469408796) (lf 1044942872669454404) (lf 1135012671898730652)) (node (lf 7852564549) (lf 9298167921729048674362) (lf 7852564549) (lf 7852564549)) (node (lf 974943) (lf 12819300400) (lf 974943) (lf 974943)))) (node (node (node (lf 1122437) (lf 3178801) (lf 107758515519556) (lf 1122437)) (node (lf 1876101) (lf 963849490866208784) (lf 1098959680724238356) (lf 1876101)) (node (lf 44535523139655) (lf 864793387331960876) (lf 44535523139655) (lf 44535523139655)) (node (lf 1135039063399416036) (lf 9298167937122211463254) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 9731940485) (lf 3424599) (lf 122609640112210) (lf 9731940485)) (node (lf 855780147877691534) (lf 8855391997673941401616) (lf 97861903990832) (lf 855780147877691534)) (node (lf 134704470319301) (lf 8043600166933097791534) (lf 134704470319301) (lf 134704470319301)) (node (lf 68727329415221) (lf 122604942131212) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 29139004497941) (lf 3383707) (lf 1098953083654111240) (lf 29139004497941)) (node (lf 67624059232307) (lf 13825064984) (lf 1098979476094484530) (lf 67624059232307)) (node (lf 12839366271999406669852) (lf 16912449588) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 2056315) (lf 860285396503117862) (lf 2056315) (lf 2056315))) (node (node (lf 51131384569877) (lf 123151745187875) (lf 118756651696140) (lf 51131384569877)) (node (lf 11806492703664705503264) (lf 8265006121918684200988) (lf 1062977062656868432) (lf 11806492703664705503264)) (node (lf 7449927719) (lf 8265105220901695832128) (lf 7449927719) (lf 7449927719)) (node (lf 8658067521) (lf 122609640030256) (lf 8658067521) (lf 8658067521)))) (node (node (node (lf 9597689991) (lf 3473719) (lf 1099000917779185732) (lf 9597689991)) (node (lf 1368201) (lf 9297942718657935556624) (lf 1098969576328527910) (lf 1368201)) (node (lf 53331750412305) (lf 1135012667535654956) (lf 53331750412305) (lf 53331750412305)) (node (lf 8855513644349823500462) (lf 1004379691844468744) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 11745222791) (lf 3473761) (lf 134154915053663) (lf 11745222791)) (node (lf 11216124835161333678096) (lf 783712100156669976) (lf 134152767569968) (lf 11216124835161333678096)) (node (lf 12618104422856248573974) (lf 131953073193006) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 9298276040563618513108) (lf 945832893937762316) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 1237015) (lf 878307490117713936) (lf 1062968268442927112) (lf 1237015)) (node (lf 9224227824150620029098) (lf 1117012562409111576) (lf 1062957276547874884) (lf 9224227824150620029098)) (node (lf 12987084341976450695200) (lf 1135030259721961524) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 16846119099) (lf 1062972118746890278) (lf 16846119099) (lf 16846119099))) (node (node (lf 846764701413228692) (lf 16912449571) (lf 801722100888240148) (lf 846764701413228692)) (node (lf 1459212463387459588) (lf 8043735265026314502172) (lf 1459212463387459588) (lf 1459212463387459588)) (node (lf 13282196226605860044900) (lf 138552693194836) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3350935) (lf 134148203995184) (lf 3350935) (lf 3350935)))) (node (node (node (lf 9731907717) (lf 3547567) (lf 111057050402890) (lf 9731907717)) (node (lf 90068884532267569981440010) (lf 9150404794865009737744) (lf 801734195516145706) (lf 90068884532267569981440010)) (node (lf 102158438020455122562727954) (lf 963886874261880876) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 111225344864161882050265136) (lf 1004410478170505224) (lf 111225344864161882050265136) (lf 111225344864161882050265136))) (node (node (lf 82209907429036952849072140) (lf 3195245) (lf 1099008066416705644) (lf 82209907429036952849072140)) (node (lf 1089973376620322962) (lf 117653515894808) (lf 1062957271447273520) (lf 1089973376620322962)) (node (lf 123159866687700) (lf 8265123225404600696878) (lf 123159866687700) (lf 123159866687700)) (node (lf 16712130775) (lf 860278798225293332) (lf 16712130775) (lf 16712130775))) (node (node (lf 10330320810210796666888) (lf 3490021411) (lf 765688905688498188) (lf 10330320810210796666888)) (node (lf 35738221977629) (lf 1116978477548273692) (lf 134152767570012) (lf 35738221977629)) (node (lf 106994141370981130044981282) (lf 9298239977124063477814) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 139105067245757) (lf 93464864358442) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 1564833) (lf 819734300642705424) (lf 891813891221798932) (lf 1564833)) (node (lf 118211393151111) (lf 95661001654316) (lf 118211393151111) (lf 118211393151111)) (node (lf 7315742795) (lf 7896161339924160348238) (lf 7315742795) (lf 7315742795)) (node (lf 3326229) (lf 122608701341764) (lf 3326229) (lf 3326229)))))) (node (node (node (node (node (lf 90117) (lf 3522841) (lf 122609640865874) (lf 90117)) (node (lf 1826971) (lf 954842291477086224) (lf 101165002620948) (lf 1826971)) (node (lf 1035945575395639430) (lf 927837185984806956) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 16040960235) (lf 9298113889528636407886) (lf 16040960235) (lf 16040960235))) (node (node (lf 5033271307) (lf 3293509) (lf 111057050501194) (lf 5033271307)) (node (lf 128654538793098) (lf 8264979093723850162192) (lf 1044928579018031146) (lf 128654538793098)) (node (lf 133605361361107) (lf 1135023662652096556) (lf 133605361361107) (lf 133605361361107)) (node (lf 132507124990184) (lf 1004413776705437704) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 720655664502898824) (lf 3285391) (lf 6936606350433440595976) (lf 720655664502898824)) (node (lf 1387141674136125460) (lf 138546786959384) (lf 1098987168514752560) (lf 1387141674136125460)) (node (lf 1794139) (lf 9298167915131978907694) (lf 1794139) (lf 1794139)) (node (lf 16577781943) (lf 101165002645524) (lf 16577781943) (lf 16577781943))) (node (node (lf 1261025489527668744) (lf 107215269134380) (lf 8707628891700623392780) (lf 1261025489527668744)) (node (lf 33538661785629) (lf 95667980976156) (lf 8560172059089269456956) (lf 33538661785629)) (node (lf 1925351) (lf 8855301948771138011194) (lf 1925351) (lf 1925351)) (node (lf 139105000128700) (lf 105014769713194) (lf 139105000128700) (lf 139105000128700)))) (node (node (node (lf 1597587) (lf 3326247) (lf 122608163717180) (lf 1597587)) (node (lf 6509830161) (lf 8855139796094808195088) (lf 9002902902068126203924) (lf 6509830161)) (node (lf 15906463941) (lf 837769590141796396) (lf 15906463941) (lf 15906463941)) (node (lf 13429734148749317144620) (lf 9150566961834990714964) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 24740957921293) (lf 3211601) (lf 127550328922192) (lf 24740957921293)) (node (lf 1433647) (lf 123154966773776) (lf 1062942977796210730) (lf 1433647)) (node (lf 46734814781461) (lf 837765192095268910) (lf 46734814781461) (lf 46734814781461)) (node (lf 16443662547) (lf 1099000913752653832) (lf 16443662547) (lf 16443662547))) (node (node (lf 14161191059) (lf 3506553) (lf 801715503818473480) (lf 14161191059)) (node (lf 9076653869361651925158) (lf 119852807651352) (lf 134154915053616) (lf 9076653869361651925158)) (node (lf 53332555817045) (lf 954868679756480564) (lf 53332555817045) (lf 53332555817045)) (node (lf 136905775456441) (lf 122605479362580) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 14698111115) (lf 954858784151855150) (lf 101164465651724) (lf 14698111115)) (node (lf 516155) (lf 1080949679992504348) (lf 9002956971651933814852) (lf 516155)) (node (lf 16443613413) (lf 117660629778496) (lf 16443613413) (lf 16443613413)) (node (lf 2056383) (lf 107758515421232) (lf 2056383) (lf 2056383)))) (node (node (node (lf 1220741) (lf 3162419) (lf 122610043617348) (lf 1220741)) (node (lf 56628540137479) (lf 1134986279256424464) (lf 972870989140803622) (lf 56628540137479)) (node (lf 100949364644900102929465358) (lf 1080966172666970156) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 7449731119) (lf 9150666047623862812768) (lf 7449731119) (lf 7449731119))) (node (node (lf 3154255887) (lf 3490139) (lf 1098993765584724050) (lf 3154255887)) (node (lf 26941189365777) (lf 8265123208911926280208) (lf 1098976173398310960) (lf 26941189365777)) (node (lf 134704738771093) (lf 7600896323561772761134) (lf 134704738771093) (lf 134704738771093)) (node (lf 68727329169461) (lf 1004410478438940684) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 83418980732527781374738436) (lf 107212047581200) (lf 101164197314568) (lf 83418980732527781374738436)) (node (lf 94905178124558541550665770) (lf 16107044888) (lf 9003074055346641010738) (lf 94905178124558541550665770)) (node (lf 778327) (lf 1080977167783411764) (lf 778327) (lf 778327)) (node (lf 8255332411) (lf 860290894061338662) (lf 8255332411) (lf 8255332411))) (node (node (lf 85837127663781805736280076) (lf 138551552344116) (lf 8707908114877520871436) (lf 85837127663781805736280076)) (node (lf 106115624272032) (lf 119857237147676) (lf 1062977069904658536) (lf 106115624272032)) (node (lf 15638257831) (lf 117661569302606) (lf 15638257831) (lf 15638257831)) (node (lf 8657969217) (lf 14966030384) (lf 8657969217) (lf 8657969217)))) (node (node (node (lf 13355835527) (lf 3440955) (lf 122610043633734) (lf 13355835527)) (node (lf 1515657) (lf 927820693310439440) (lf 846767994779959334) (lf 1515657)) (node (lf 1513271052884099088) (lf 15033172012) (lf 1513271052884099088) (lf 1513271052884099088)) (node (lf 62129856716849) (lf 860280996443275272) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 26939175854093) (lf 3195235) (lf 129749620613212) (lf 26939175854093)) (node (lf 63225610018867) (lf 1008892084880637976) (lf 118759872757808) (lf 63225610018867)) (node (lf 118211661586583) (lf 8265069182209072152622) (lf 118211661586583) (lf 118211661586583)) (node (lf 1135043461982748884) (lf 76972190040076) (lf 1135043461982748884) (lf 1135043461982748884))) (node (node (lf 3691175955) (lf 1135014318145765392) (lf 828743704692031500) (lf 3691175955)) (node (lf 35738222026805) (lf 85765396987932) (lf 14497022032) (lf 35738222026805)) (node (lf 123709958062240) (lf 113261912113206) (lf 123709958062240) (lf 123709958062240)) (node (lf 70926889558125) (lf 122606955397162) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 270359) (lf 1135023662652096547) (lf 81369229557780) (lf 270359)) (node (lf 14295801989) (lf 8265105201110486532124) (lf 14295801989) (lf 14295801989)) (node (lf 136905372803303) (lf 138552827412566) (lf 136905372803303) (lf 136905372803303)) (node (lf 3293449) (lf 1004410480989077554) (lf 3293449) (lf 3293449))))) (node (node (node (node (lf 90119) (lf 3440925) (lf 14966784092) (lf 90119)) (node (lf 1564815) (lf 1134986279256260624) (lf 7231970434992514236436) (lf 1564815)) (node (lf 50033081278475) (lf 1116988373152940076) (lf 50033081278475) (lf 50033081278475)) (node (lf 16040943819) (lf 8855419053356566134862) (lf 16040943819) (lf 16040943819))) (node (node (lf 5033517067) (lf 3227975) (lf 1062960575552520266) (lf 5033517067)) (node (lf 26941055131661) (lf 105562780467216) (lf 9002812842170206535722) (lf 26941055131661)) (node (lf 120410953375891) (lf 1117010363385823276) (lf 120410953375891) (lf 120410953375891)) (node (lf 16175169768) (lf 118756383383560) (lf 16175169768) (lf 16175169768))) (node (node (lf 87970662154376) (lf 3482023) (lf 666607514862911496) (lf 87970662154376)) (node (lf 1387172460931489812) (lf 864786790262095896) (lf 14496170032) (lf 1387172460931489812)) (node (lf 67626206978123) (lf 12214255668) (lf 67626206978123) (lf 67626206978123)) (node (lf 66528440393833) (lf 1004410478975811604) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 6107144219) (lf 116561319460908) (lf 882782497342357516) (lf 6107144219)) (node (lf 106115557187741) (lf 8264925057125391384604) (lf 1098981670956695612) (lf 106115557187741)) (node (lf 1089999768121016514) (lf 136351925076026) (lf 1089999768121016514) (lf 1089999768121016514)) (node (lf 1056887) (lf 1062954526829281322) (lf 1056887) (lf 1056887)))) (node (node (node (lf 1409359877) (lf 3440941) (lf 1099000917242314812) (lf 1409359877)) (node (lf 15100813469) (lf 79168327221264) (lf 972892978165727252) (lf 15100813469)) (node (lf 15839346884) (lf 954863182198259756) (lf 15839346884) (lf 15839346884)) (node (lf 139104396091627) (lf 9298167936022699835476) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 9887652997286160605194) (lf 3342673) (lf 129757338239056) (lf 9887652997286160605194)) (node (lf 91277957943850287122169870) (lf 7822347307946563190800) (lf 8707908131370195288106) (lf 91277957943850287122169870)) (node (lf 64327672045589) (lf 963865983540690990) (lf 64327672045589) (lf 64327672045589)) (node (lf 16846315731) (lf 860278797688422412) (lf 16846315731) (lf 16846315731))) (node (node (lf 14161240211) (lf 3375485) (lf 891787497708060680) (lf 14161240211)) (node (lf 12953526455) (lf 12214255640) (lf 1062977062656868400) (lf 12953526455)) (node (lf 51133398294557) (lf 13825065012) (lf 51133398294557) (lf 51133398294557)) (node (lf 136905641107641) (lf 1062972117538930708) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 33537051025429) (lf 1135014320159031342) (lf 1062950676525318156) (lf 33537051025429)) (node (lf 1564859) (lf 8855256896282189807644) (lf 1098997069488488516) (lf 1564859)) (node (lf 2007269) (lf 138551351017536) (lf 2007269) (lf 2007269)) (node (lf 1958111) (lf 111063492804656) (lf 1958111) (lf 1958111)))) (node (node (node (lf 1006706695) (lf 3326259) (lf 1044942872669577284) (lf 1006706695)) (node (lf 11745419399) (lf 7084333429808762830864) (lf 846767993437683750) (lf 11745419399)) (node (lf 131405532684431) (lf 927847081589604396) (lf 131405532684431) (lf 131405532684431)) (node (lf 16175194319) (lf 105013293342740) (lf 16175194319) (lf 16175194319))) (node (node (lf 5301985295) (lf 3244381) (lf 14967046236) (lf 5301985295)) (node (lf 62125695688721) (lf 8855446040869469945872) (lf 111063023042608) (lf 62125695688721)) (node (lf 9002984002601856041108) (lf 9297996778346138517550) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 139104933028083) (lf 909832137485139980) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 117108525670533) (lf 107212047745040) (lf 8560136001704948105224) (lf 117108525670533)) (node (lf 103916399648923) (lf 981897974504865816) (lf 118759873773628) (lf 103916399648923)) (node (lf 1827031) (lf 1080980466318344244) (lf 1827031) (lf 1827031)) (node (lf 16980599019) (lf 122606687223846) (lf 16980599019) (lf 16980599019))) (node (node (lf 103914386186389) (lf 981891933633462330) (lf 6936723450620822208532) (lf 103914386186389)) (node (lf 680003) (lf 138548935098396) (lf 9003074085033454960744) (lf 680003)) (node (lf 16577781927) (lf 136353267253326) (lf 16577781927) (lf 16577781927)) (node (lf 3195139) (lf 127558314950704) (lf 3195139) (lf 3195139)))) (node (node (node (lf 7305658333200028598407) (lf 3350935) (lf 1044957722384859206) (lf 7305658333200028598407)) (node (lf 127555698213000) (lf 1080943082922737680) (lf 8707745999584586399782) (lf 127555698213000)) (node (lf 1728595) (lf 954876376337989676) (lf 1728595) (lf 1728595)) (node (lf 70926084186193) (lf 860285394489851912) (lf 70926084186193) (lf 70926084186193))) (node (node (lf 26939175837705) (lf 3342691) (lf 1062977068226936936) (lf 26939175837705)) (node (lf 102816619585683) (lf 3490021400) (lf 1098981670956531760) (lf 102816619585683)) (node (lf 9076798002144061472918) (lf 8043735274921919152174) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 8121147479) (lf 1044957718492545036) (lf 8121147479) (lf 8121147479))) (node (node (lf 14429642899) (lf 107212853051420) (lf 8559955859918876213260) (lf 14429642899)) (node (lf 33539064504365) (lf 10469343260) (lf 118761350168658) (lf 33539064504365)) (node (lf 827427) (lf 136351656640566) (lf 827427) (lf 827427)) (node (lf 68727329235005) (lf 882810541734133802) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 221199) (lf 1117015865977405536) (lf 1044916484390125588) (lf 221199)) (node (lf 47834057990151) (lf 9150566931048665137180) (lf 47834057990151) (lf 47834057990151)) (node (lf 16175145189) (lf 138553095848026) (lf 16175145189) (lf 16175145189)) (node (lf 3244301) (lf 1044957721042681906) (lf 3244301) (lf 3244301))))) (node (node (node (node (lf 1138821) (lf 3440927) (lf 129757338861676) (lf 1138821)) (node (lf 2214830105) (lf 6715317483540607893520) (lf 8560136008302017871892) (lf 2214830105)) (node (lf 12175328519691862294538) (lf 105557411659820) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 15772246187) (lf 9150593980134220103758) (lf 15772246187) (lf 15772246187))) (node (node (lf 13624254603) (lf 3195211) (lf 1099000918181838922) (lf 13624254603)) (node (lf 59926403964941) (lf 8265006115321614434320) (lf 1098979475557613610) (lf 59926403964941)) (node (lf 8929188018558074372242) (lf 1135026961187029036) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 7852679251) (lf 122604674056200) (lf 7852679251) (lf 7852679251))) (node (node (lf 3422724115) (lf 3277173) (lf 8707529810309797806088) (lf 3422724115)) (node (lf 11437512784544503578646) (lf 963865983540641816) (lf 134148203872304) (lf 11437512784544503578646)) (node (lf 104576584825608357357961242) (lf 1080963973643681844) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 1693423836756623476) (lf 81370236452884) (lf 1693423836756623476) (lf 1693423836756623476))) (node (node (lf 85232590957988797898440714) (lf 131954482479148) (lf 1044912086343614476) (lf 85232590957988797898440714)) (node (lf 105565801365660) (lf 819740897712701468) (lf 8707908141265799938108) (lf 105565801365660)) (node (lf 7047258181) (lf 9298113878533520130106) (lf 7047258181) (lf 7047258181)) (node (lf 1007727) (lf 1099000916034355242) (lf 1007727) (lf 1007727)))) (node (node (node (lf 4630683653) (lf 3440943) (lf 909834889686761540) (lf 4630683653)) (node (lf 319523) (lf 9664036880) (lf 1044953870738718740) (lf 319523)) (node (lf 129755929673868) (lf 1080963973643681836) (lf 129755929673868) (lf 129755929673868)) (node (lf 16175177957) (lf 8855419057754612645974) (lf 16175177957) (lf 16175177957))) (node (node (lf 9731940491) (lf 3277139) (lf 118761349439570) (lf 9731940491)) (node (lf 131403384971431) (lf 9150512881256066826256) (lf 882803388063301680) (lf 131403384971431)) (node (lf 119311307530437) (lf 100067235512366) (lf 119311307530437) (lf 119311307530437)) (node (lf 2007157) (lf 1004396184787566604) (lf 2007157) (lf 2007157))) (node (node (lf 15944596496403) (lf 3506557) (lf 74772965097480) (lf 15944596496403)) (node (lf 136352328261814) (lf 12885426200) (lf 101167015788594) (lf 136352328261814)) (node (lf 68725987057693) (lf 15033172020) (lf 68725987057693) (lf 68725987057693)) (node (lf 1121531563521802424) (lf 1004396186532397094) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 51129505521677) (lf 113262784528436) (lf 8560136003903971360780) (lf 51129505521677)) (node (lf 11806208975238779502624) (lf 8855274910680699322396) (lf 9003056050843736145988) (lf 11806208975238779502624)) (node (lf 7047274567) (lf 8265096213702441074752) (lf 7047274567) (lf 7047274567)) (node (lf 8658067577) (lf 6375997488) (lf 8658067577) (lf 8658067577)))) (node (node (node (lf 2617368583) (lf 3359031) (lf 1062972120760156228) (lf 2617368583)) (node (lf 100617059360903) (lf 8264925050528321617936) (lf 91265639514150) (lf 100617059360903)) (node (lf 1071978770998018190) (lf 1008911876090232876) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 16040911055) (lf 127558314950719) (lf 16040911055) (lf 16040911055))) (node (node (lf 13892722831) (lf 3375457) (lf 129756868477023) (lf 13892722831)) (node (lf 62126769446929) (lf 9298239956233342550032) (lf 12348784688) (lf 62126769446929)) (node (lf 65426781003847) (lf 9150449847353957941294) (lf 65426781003847) (lf 65426781003847)) (node (lf 139104933028053) (lf 76972189941772) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 116558232961156) (lf 107212047810576) (lf 1044909887320621064) (lf 116558232961156)) (node (lf 138001260109995) (lf 1135023662652096536) (lf 1098981675520393276) (lf 138001260109995)) (node (lf 70925010313249) (lf 1080983764853276724) (lf 70925010313249) (lf 70925010313249)) (node (lf 16846315707) (lf 1044940128051331110) (lf 16846315707) (lf 16846315707))) (node (node (lf 103914386137229) (lf 16107044899) (lf 6936741465019331723284) (lf 103914386137229)) (node (lf 1728707) (lf 8265069172313467502620) (lf 1728707) (lf 1728707)) (node (lf 66528037642343) (lf 123159530176596) (lf 66528037642343) (lf 66528037642343)) (node (lf 3285391) (lf 129757338239024) (lf 3285391) (lf 3285391)))) (node (node (node (lf 1188959098322862084) (lf 3473729) (lf 1098987168514957382) (lf 1188959098322862084)) (node (lf 90068884532267570048622626) (lf 8043600150440423374864) (lf 8707908129171172032550) (lf 90068884532267570048622626)) (node (lf 102158438020456222141603906) (lf 1080977167783411756) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 70926083956785) (lf 860290892048072712) (lf 70926083956785) (lf 70926083956785))) (node (node (lf 26940249612297) (lf 3309929) (lf 1099005867393450088) (lf 26940249612297)) (node (lf 133053390700723) (lf 360472) (lf 118760409694256) (lf 133053390700723)) (node (lf 136904298930391) (lf 9298113871936450363438) (lf 136904298930391) (lf 136904298930391)) (node (lf 7986667575) (lf 1098983321835044876) (lf 7986667575) (lf 7986667575))) (node (node (lf 963870385950048390) (lf 107212853116956) (lf 828753600296828940) (lf 963870385950048390)) (node (lf 68723570860077) (lf 981870486713892892) (lf 129756869099628) (lf 68723570860077)) (node (lf 876579) (lf 8855446061760190873654) (lf 876579) (lf 876579)) (node (lf 114852675792889672121417788) (lf 1004411579963850794) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 1319067) (lf 79167790186512) (lf 8560090972305744085012) (lf 1319067)) (node (lf 12027736546106338197510) (lf 9298167905236374257692) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 1925227) (lf 136355548954736) (lf 1925227) (lf 1925227)) (node (lf 3490065) (lf 1099000916571226162) (lf 3490065) (lf 3490065))))) (node (node (node (node (lf 1204359) (lf 3211559) (lf 103360469008444) (lf 1204359)) (node (lf 2214797329) (lf 7600761199080276983824) (lf 972885281584218132) (lf 2214797329)) (node (lf 14698504331) (lf 119852807651372) (lf 14698504331) (lf 14698504331)) (node (lf 68726792478765) (lf 9298276019115222040654) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 1155085) (lf 3457359) (lf 14967046224) (lf 1155085)) (node (lf 59927477723149) (lf 113259361976336) (lf 8707709972986590625834) (lf 59927477723149)) (node (lf 51132995625029) (lf 1117024657037197356) (lf 51132995625029) (lf 51132995625029)) (node (lf 8255332403) (lf 1062954524547579912) (lf 8255332403) (lf 8255332403))) (node (node (lf 5570453523) (lf 3408249) (lf 765686706665242632) (lf 5570453523)) (node (lf 135802102669491) (lf 1116988373152940056) (lf 1098993765584617520) (lf 135802102669491)) (node (lf 999919527894007962) (lf 1008908577555300404) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 136905775554793) (lf 118760074805268) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 14698127515) (lf 138551552344108) (lf 9002812825677532119052) (lf 14698127515)) (node (lf 138551150198940) (lf 927827290380206108) (lf 1062957271447371844) (lf 138551150198940)) (node (lf 15906709733) (lf 9150666026733141884986) (lf 15906709733) (lf 15906709733)) (node (lf 115457138689183988937637950) (lf 14966784048) (lf 115457138689183988937637950) (lf 115457138689183988937637950)))) (node (node (node (lf 13221568645) (lf 3211569) (lf 122608700489796) (lf 13221568645)) (node (lf 1867908) (lf 981863889644126224) (lf 8707908119275567382548) (lf 1867908)) (node (lf 61028331806795) (lf 12482723884) (lf 61028331806795) (lf 61028331806795)) (node (lf 1957999) (lf 8855446081551400173658) (lf 1957999) (lf 1957999))) (node (node (lf 10537279629) (lf 3490135) (lf 1044950569250971730) (lf 10537279629)) (node (lf 1071961176664260774) (lf 9150539902853831098384) (lf 118759201587248) (lf 1071961176664260774)) (node (lf 117112149942421) (lf 8264961095818015064110) (lf 117112149942421) (lf 117112149942421)) (node (lf 68727597867109) (lf 105015709630476) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 46731190542357) (lf 3408255) (lf 9002812823478508863496) (lf 46731190542357)) (node (lf 67623924949035) (lf 14227767320) (lf 8707746006181656166450) (lf 67623924949035)) (node (lf 12839492374438441811996) (lf 954876376337989684) (lf 12839492374438441811996) (lf 12839492374438441811996)) (node (lf 8389615731) (lf 1004400584578973734) (lf 8389615731) (lf 8389615731))) (node (node (lf 51131384569869) (lf 123151745310772) (lf 1062926485121794060) (lf 51131384569869)) (node (lf 106115557171361) (lf 8855301932278463594524) (lf 118761349414994) (lf 106115557171361)) (node (lf 6912794663) (lf 9298140903429819285568) (lf 6912794663) (lf 6912794663)) (node (lf 8658034801) (lf 14497079344) (lf 8658034801) (lf 8658034801)))) (node (node (node (lf 10134560903) (lf 3506487) (lf 909835989198389318) (lf 10134560903)) (node (lf 1908903) (lf 819734300642934800) (lf 846777896155971622) (lf 1908903)) (node (lf 62127843434513) (lf 13825065004) (lf 62127843434513) (lf 62127843434513)) (node (lf 1974385) (lf 666607518017028104) (lf 1974385) (lf 1974385))) (node (node (lf 13892706439) (lf 3490145) (lf 134155385634932) (lf 13892706439)) (node (lf 11216124835161333661712) (lf 864776894657298456) (lf 882808885621522480) (lf 11216124835161333661712)) (node (lf 119311441748167) (lf 136351119769646) (lf 119311441748167) (lf 119311441748167)) (node (lf 1135043461982863588) (lf 1004418175020449804) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 1677910035) (lf 981891930814890000) (lf 8707908112678497615880) (lf 1677910035)) (node (lf 9224227824150620029082) (lf 1135026961187029016) (lf 1098986073566904388) (lf 9224227824150620029082)) (node (lf 106390194929471084095471648) (lf 1135039055815114804) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 2072701) (lf 1098983323579875366) (lf 2072701) (lf 2072701))) (node (node (lf 846764701413228684) (lf 16912449603) (lf 101165002260500) (lf 846764701413228684)) (node (lf 1459221259480481796) (lf 8265096193911231774748) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 1621357445551800420) (lf 119861129461846) (lf 1621357445551800420) (lf 1621357445551800420)) (node (lf 3178761) (lf 134155384815664) (lf 3178761) (lf 3178761)))) (node (node (node (lf 79174032212100) (lf 3178821) (lf 945866978798223434) (lf 79174032212100)) (node (lf 102816082649227) (lf 9297978747454954586128) (lf 101166478655530) (lf 102816082649227)) (node (lf 102158438020456222074355730) (lf 981901273039798316) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 111225898279995991998988336) (lf 891817738707189768) (lf 111225898279995991998988336) (lf 111225898279995991998988336))) (node (node (lf 82209907429036952849072136) (lf 3244397) (lf 5460866824533992112136) (lf 82209907429036952849072136)) (node (lf 33538661834773) (lf 119852807585816) (lf 1098986069003108400) (lf 33538661834773)) (node (lf 1117015867454570708) (lf 8855419035764380090414) (lf 1117015867454570708) (lf 1117015867454570708)) (node (lf 16712130743) (lf 1004393986301149204) (lf 16712130743) (lf 16712130743))) (node (node (lf 10330320810210796666888) (lf 4496719916) (lf 828755799320117260) (lf 10330320810210796666888)) (node (lf 68723839311925) (lf 1134992876326191132) (lf 1062977067757174888) (lf 68723839311925)) (node (lf 1892581) (lf 105565599039546) (lf 1892581) (lf 1892581)) (node (lf 139105067180221) (lf 122606955659306) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 1826977) (lf 837748699420622864) (lf 909828289731313684) (lf 1826977)) (node (lf 127007486173319) (lf 819750793317302316) (lf 127007486173319) (lf 127007486173319)) (node (lf 7315742763) (lf 8043735292514105196622) (lf 7315742763) (lf 7315742763)) (node (lf 3375385) (lf 108864470450246) (lf 3375385) (lf 3375385)))))) (node (node (node (node (node (lf 155653) (lf 3244315) (lf 14497079480) (lf 155653)) (node (lf 1237135) (lf 1008885487810838544) (lf 1044936278552674324) (lf 1237135)) (node (lf 8486466157489704943750) (lf 954858784151683116) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16846266603) (lf 8043744299713359953998) (lf 16846266603) (lf 16846266603))) (node (node (lf 2885804043) (lf 3342661) (lf 122609103241290) (lf 2885804043)) (node (lf 128655344099466) (lf 8855274904083629555728) (lf 1062942977795948586) (lf 128655344099466)) (node (lf 120410819158163) (lf 981902372551442476) (lf 120410819158163) (lf 120410819158163)) (node (lf 132507124990184) (lf 105012487913480) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 79724123619464) (lf 3375473) (lf 7231754255613330292744) (lf 79724123619464)) (node (lf 1387172460931489842) (lf 95661001654296) (lf 118760812396592) (lf 1387172460931489842)) (node (lf 51133398278219) (lf 9150666020136072118318) (lf 51133398278219) (lf 51133398278219)) (node (lf 16577650871) (lf 122607895740436) (lf 16577650871) (lf 16577650871))) (node (node (lf 1269787) (lf 360483) (lf 801717702841729036) (lf 1269787)) (node (lf 68723570810925) (lf 7600842270470639566876) (lf 8707746011679214305340) (lf 68723570810925)) (node (lf 1990887) (lf 116560715481146) (lf 1990887) (lf 1990887)) (node (lf 139105000063164) (lf 93464864456746) (lf 139105000063164) (lf 139105000063164)))) (node (node (node (lf 873778601320824964) (lf 3162411) (lf 1044940129527726140) (lf 873778601320824964)) (node (lf 6510092321) (lf 9150287701274697891856) (lf 1044916484390387732) (lf 6510092321)) (node (lf 13624713357) (lf 864791188308672556) (lf 13624713357) (lf 13624713357)) (node (lf 13429788193594314407980) (lf 9298140914424935563348) (lf 13429788193594314407980) (lf 13429788193594314407980))) (node (node (lf 80999653353768227677749252) (lf 3244369) (lf 127558314950736) (lf 80999653353768227677749252)) (node (lf 26941189349415) (lf 131951059927056) (lf 1044953872215113770) (lf 26941189349415)) (node (lf 64327135158293) (lf 11677368366) (lf 64327135158293) (lf 64327135158293)) (node (lf 16443662515) (lf 860268902083624972) (lf 16443662515) (lf 16443662515))) (node (node (lf 12013723795) (lf 3539321) (lf 101164196954120) (lf 12013723795)) (node (lf 9076653869361651925142) (lf 123151745187864) (lf 127550328897584) (lf 9076653869361651925142)) (node (lf 68725987057755) (lf 963875879145439284) (lf 68725987057755) (lf 68725987057755)) (node (lf 136905775325369) (lf 1044916484390510612) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 14698373275) (lf 981891932828155950) (lf 118759604977676) (lf 14698373275)) (node (lf 516151) (lf 100066027552796) (lf 118760409890884) (lf 516151)) (node (lf 15906676933) (lf 123158187999296) (lf 15906676933) (lf 15906676933)) (node (lf 2023663) (lf 122608700391472) (lf 2023663) (lf 2023663)))) (node (node (node (lf 13221666949) (lf 3195187) (lf 107758515617860) (lf 13221666949)) (node (lf 10847144907794593103878) (lf 783705503489703952) (lf 8707628905994274553894) (lf 10847144907794593103878)) (node (lf 100949364644900102929432590) (lf 1116994970222805036) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 110620845065368920025317422) (lf 9298240000213807661152) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 5301739535) (lf 3539291) (lf 1099000918718709842) (lf 5301739535)) (node (lf 62125695688749) (lf 8855419019271705673744) (lf 103366441533488) (lf 62125695688749)) (node (lf 134704470204565) (lf 8264979110216524578862) (lf 134704470204565) (lf 134704470204565)) (node (lf 112434676557187077582389332) (lf 891817738975625228) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 83418980840614172431630340) (lf 878287698908119056) (lf 1062950676256882696) (lf 83418980840614172431630340)) (node (lf 94905178124558541550665754) (lf 16643981336) (lf 882808893406216252) (lf 94905178124558541550665754)) (node (lf 778319) (lf 1135020364117164084) (lf 778319) (lf 778319)) (node (lf 8255266875) (lf 1004410480183771174) (lf 8255266875) (lf 8255266875))) (node (node (lf 85837127663780156267462668) (lf 878304194132918326) (lf 9003056020057410568204) (lf 85837127663780156267462668)) (node (lf 565315) (lf 123155772080156) (lf 1099005866923688040) (lf 565315)) (node (lf 16040911047) (lf 119860592590926) (lf 16040911047) (lf 16040911047)) (node (lf 8657838145) (lf 127550328660016) (lf 8657838145) (lf 8657838145)))) (node (node (node (lf 11208417415) (lf 3473723) (lf 108858027245638) (lf 11208417415)) (node (lf 1908921) (lf 954842291477315600) (lf 972880884745601062) (lf 1908921)) (node (lf 12396716473473078771728) (lf 16107044908) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 70926084186217) (lf 1004396184519131144) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 26939175854089) (lf 3228003) (lf 129757338239068) (lf 26939175854089)) (node (lf 63225878470707) (lf 1080949679992307736) (lf 103360267518000) (lf 63225878470707)) (node (lf 9076798002144061571270) (lf 8855364992568851546158) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 2023543) (lf 122604942491660) (lf 2023543) (lf 2023543))) (node (node (lf 5838659603) (lf 13086588952) (lf 6936642381429482881036) (lf 5838659603)) (node (lf 35738222026797) (lf 819740897712635932) (lf 127555697705040) (lf 35738222026797)) (node (lf 843877) (lf 116560447045686) (lf 843877) (lf 843877)) (node (lf 70926889492573) (lf 860285396771553322) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 270351) (lf 1008923977362178134) (lf 945837291111579668) (lf 270351)) (node (lf 1026937276495052932) (lf 8855401011470265925660) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 16175145191) (lf 123159932829786) (lf 16175145191) (lf 16175145191)) (node (lf 3326217) (lf 118760075051058) (lf 3326217) (lf 3326217))))) (node (node (node (node (lf 155659) (lf 3490077) (lf 127556168122472) (lf 155659)) (node (lf 1826959) (lf 702640709660016656) (lf 7305757411287486660628) (lf 1826959)) (node (lf 12175328519692063694914) (lf 1135002771930857516) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 16040943787) (lf 9150566958536455831630) (lf 16040943787) (lf 16040943787))) (node (node (lf 9597722763) (lf 3260743) (lf 1062960569982378058) (lf 9597722763)) (node (lf 59926672416811) (lf 7822284257551779889168) (lf 846777896424407082) (lf 59926672416811)) (node (lf 133605092909203) (lf 1008926169741606956) (lf 133605092909203) (lf 133605092909203)) (node (lf 1990771) (lf 122610043125768) (lf 1990771) (lf 1990771))) (node (node (lf 1204243) (lf 3506545) (lf 828743704423596040) (lf 1204243)) (node (lf 1499191) (lf 11677319192) (lf 6174670896) (lf 1499191)) (node (lf 67626072694859) (lf 954863182198259764) (lf 67626072694859) (lf 67626072694859)) (node (lf 70926621122665) (lf 1004411578487455764) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 3959644179) (lf 117660831105068) (lf 76971183046668) (lf 3959644179)) (node (lf 139101174472891) (lf 8855220867485170778140) (lf 1098997068951617596) (lf 139101174472891)) (node (lf 1876069) (lf 138550948364346) (lf 1876069) (lf 1876069)) (node (lf 1056879) (lf 1062942977796333610) (lf 1056879) (lf 1056879)))) (node (node (node (lf 4630585349) (lf 3457325) (lf 891820491177246788) (lf 4630585349)) (node (lf 12953329809) (lf 819734300642869264) (lf 945837291782946836) (lf 12953329809)) (node (lf 13557596300) (lf 963870381587218476) (lf 13557596300) (lf 13557596300)) (node (lf 16175177963) (lf 9150666041026793046100) (lf 16175177963) (lf 16175177963))) (node (node (lf 9887652997285959254020) (lf 3162451) (lf 134148203995216) (lf 9887652997285959254020)) (node (lf 91277957943850287122137102) (lf 7896134284241535614992) (lf 9003056036550084984874) (lf 91277957943850287122137102)) (node (lf 64327135043605) (lf 1008901980485484590) (lf 64327135043605) (lf 64327135043605)) (node (lf 16846315699) (lf 1004393985764278284) (lf 16846315699) (lf 16846315699))) (node (node (lf 14161436819) (lf 3391869) (lf 909801896485978120) (lf 14161436819)) (node (lf 136902151184567) (lf 954863182198259736) (lf 1099005860212703280) (lf 136902151184567)) (node (lf 68725718605853) (lf 14227767348) (lf 68725718605853) (lf 68725718605853)) (node (lf 136904835801273) (lf 1098959680724262932) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 51129237069845) (lf 107214597963828) (lf 1098979473544347660) (lf 51129237069845)) (node (lf 1564855) (lf 7084387479601361141788) (lf 1062957271447470148) (lf 1564855)) (node (lf 1876165) (lf 7896134310629814681664) (lf 1876165) (lf 1876165)) (node (lf 1958079) (lf 111057050353712) (lf 1958079) (lf 1958079)))) (node (node (node (lf 1543577607) (lf 3375413) (lf 1044957722250641476) (lf 1543577607)) (node (lf 15503581351) (lf 95667175669776) (lf 882796790993518630) (lf 15503581351)) (node (lf 1071978770998051014) (lf 954868679756480556) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 16175194287) (lf 12818571312) (lf 16175194287) (lf 16175194287))) (node (node (lf 9731956875) (lf 3277149) (lf 127557845901416) (lf 9731956875)) (node (lf 35737416605713) (lf 9150593946049359642640) (lf 12348686384) (lf 35737416605713)) (node (lf 1098995421161226388) (lf 105564793733166) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 136905641320661) (lf 909804096918732812) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 85771907383428) (lf 878297594512916496) (lf 8707709954294892953608) (lf 85771907383428)) (node (lf 138001394393267) (lf 981901273039798296) (lf 103366441795644) (lf 138001394393267)) (node (lf 1827023) (lf 1135023662652096564) (lf 1827023) (lf 1827023)) (node (lf 16980599003) (lf 1004418176765280294) (lf 16980599003) (lf 16980599003))) (node (node (lf 103914386186381) (lf 13087801408) (lf 8707610881700160389140) (lf 103914386186381)) (node (lf 1614019) (lf 7822347314543632957468) (lf 1614019) (lf 1614019)) (node (lf 15503777959) (lf 138552290541646) (lf 15503777959) (lf 15503777959)) (node (lf 3219847) (lf 129749620351024) (lf 3219847) (lf 3219847)))) (node (node (node (lf 1122313) (lf 3375425) (lf 1062958376529264710) (lf 1122313)) (node (lf 1400875) (lf 1134986279256490000) (lf 1062940778772955174) (lf 1400875)) (node (lf 50033618231379) (lf 963883575726948396) (lf 50033618231379) (lf 50033618231379)) (node (lf 70926084186161) (lf 1004400582565707784) (lf 70926084186161) (lf 70926084186161))) (node (node (lf 44531361882121) (lf 3178857) (lf 1062977062656868447) (lf 44531361882121)) (node (lf 133603213631667) (lf 100059182366744) (lf 909834881834975280) (lf 133603213631667)) (node (lf 9076798001593970114710) (lf 8265096203806836424750) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 8121147447) (lf 1062954524816015372) (lf 8121147447) (lf 8121147447))) (node (node (lf 12282159239) (lf 878297595318222876) (lf 9002677717688710758412) (lf 12282159239)) (node (lf 33539064504349) (lf 927827290380140572) (lf 1098993770148298834) (lf 33539064504349)) (node (lf 876647) (lf 138550679928886) (lf 876647) (lf 876647)) (node (lf 68726792364093) (lf 882798991828877354) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 778267) (lf 1135039060579942512) (lf 1062930883168043028) (lf 778267)) (node (lf 56630687883271) (lf 9298140883638609985564) (lf 56630687883271) (lf 56630687883271)) (node (lf 16712016101) (lf 131956428636256) (lf 16712016101) (lf 16712016101)) (node (lf 3293453) (lf 1062972119552196658) (lf 3293453) (lf 3293453))))) (node (node (node (node (lf 1204357) (lf 3490079) (lf 134152767570015) (lf 1204357)) (node (lf 2214830097) (lf 6862891436130552741904) (lf 8707709960891962720276) (lf 2214830097)) (node (lf 99740291233317385788735498) (lf 426028) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1941613) (lf 9298167932724164952142) (lf 1941613) (lf 1941613))) (node (node (lf 11476787339) (lf 3244363) (lf 115455096930384) (lf 11476787339)) (node (lf 33538393350157) (lf 8855301925681393827856) (lf 7231970447087142141994) (lf 33538393350157)) (node (lf 8929206032956583854226) (lf 1080987063388209196) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 7852679219) (lf 1044940126038065160) (lf 7852679219) (lf 7852679219))) (node (node (lf 5570207763) (lf 3309941) (lf 9002677715489687502856) (lf 5570207763)) (node (lf 11437512784544503480342) (lf 981880382318559256) (lf 118761349333040) (lf 11437512784544503480342)) (node (lf 104576584825608357357895706) (lf 1135007169977434164) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 1693419988264583272) (lf 122605479264276) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 10537361555) (lf 136347495268387) (lf 1062926485121531916) (lf 10537361555)) (node (lf 138551351550138) (lf 837755296490618908) (lf 9003056046445689634876) (lf 138551351550138)) (node (lf 7852630117) (lf 8855446063959214129210) (lf 7852630117) (lf 7852630117)) (node (lf 1007711) (lf 105015306240048) (lf 1007711) (lf 1007711)))) (node (node (node (lf 9463472261) (lf 3506479) (lf 909834883244310596) (lf 9463472261)) (node (lf 352291) (lf 927820693310373904) (lf 1062968269248233492) (lf 352291)) (node (lf 15839297676) (lf 1116992771199516716) (lf 15839297676) (lf 15839297676)) (node (lf 16980517101) (lf 8855446079352376918102) (lf 16980517101) (lf 16980517101))) (node (node (lf 10537246859) (lf 3424597) (lf 122610043732050) (lf 10537246859)) (node (lf 131403384971407) (lf 8043735258429244735504) (lf 891810587452260400) (lf 131403384971407)) (node (lf 134704738771155) (lf 7600878309163263246382) (lf 134704738771155) (lf 134704738771155)) (node (lf 68727597867123) (lf 105012756086796) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 29138736029715) (lf 3539325) (lf 1044909887320358920) (lf 29138736029715)) (node (lf 1531963) (lf 954868679756480536) (lf 118759605289010) (lf 1531963)) (node (lf 68725718556701) (lf 16107044916) (lf 68725718556701) (lf 68725718556701)) (node (lf 1121531562716496056) (lf 105014500917286) (lf 1121531562716496056) (lf 1121531562716496056))) (node (node (lf 33537050976269) (lf 116553870114851) (lf 8707709956493916209164) (lf 33537050976269)) (node (lf 11806492703664705601568) (lf 105563585773596) (lf 9003074065242245660740) (lf 11806492703664705601568)) (node (lf 7047274535) (lf 8855392024062220468288) (lf 7047274535) (lf 7047274535)) (node (lf 8658067569) (lf 14965932080) (lf 8658067569) (lf 8658067569)))) (node (node (node (lf 4764917767) (lf 3408183) (lf 1098986074036666436) (lf 4764917767)) (node (lf 1035927981531652230) (lf 8855220860888101011472) (lf 1044926379994775590) (lf 1035927981531652230)) (node (lf 8781650092016033906830) (lf 1080969471201902636) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16040911023) (lf 860264503768612872) (lf 16040911023) (lf 16040911023))) (node (node (lf 11745222795) (lf 3408225) (lf 129757339123820) (lf 11745222795)) (node (lf 11215908654132681342992) (lf 9298275985030361579536) (lf 127555697705008) (lf 11215908654132681342992)) (node (lf 12618104422856248672326) (lf 116559910174766) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 136905641205973) (lf 122604942393356) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 954848892909928580) (lf 878301992559493136) (lf 1062924286098538504) (lf 954848892909928580)) (node (lf 138001260109979) (lf 1008923970718318616) (lf 945863686236028996) (lf 138001260109979)) (node (lf 12987084341976450695248) (lf 1135026961187029044) (lf 12987084341976450695248) (lf 12987084341976450695248)) (node (lf 16846250203) (lf 1044957720237375526) (lf 16846250203) (lf 16846250203))) (node (node (lf 6936696433977169445004) (lf 16107044931) (lf 972870987932844052) (lf 6936696433977169445004)) (node (lf 1613893) (lf 8855364982673246896156) (lf 1613893) (lf 1613893)) (node (lf 66528037642341) (lf 131955623329876) (lf 66528037642341) (lf 66528037642341)) (node (lf 3293443) (lf 134148203733040) (lf 3293443) (lf 3293443)))) (node (node (node (lf 1188963496369373188) (lf 3506497) (lf 1099000917913403462) (lf 1188963496369373188)) (node (lf 90068884478223274941366282) (lf 8264961079325340647440) (lf 9003056034351061729318) (lf 90068884478223274941366282)) (node (lf 102157552558725185994768402) (lf 1117005965339246636) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 111225898279995991999184976) (lf 882810539452432392) (lf 111225898279995991999184976) (lf 111225898279995991999184976))) (node (node (lf 44532435656713) (lf 3342697) (lf 1099008064269221996) (lf 44532435656713)) (node (lf 133053122240658) (lf 113254932512792) (lf 107758314094640) (lf 133053122240658)) (node (lf 136904298930389) (lf 8265105211006091182126) (lf 136904298930389) (lf 136904298930389)) (node (lf 16712130803) (lf 1098955282677751820) (lf 16712130803) (lf 16712130803))) (node (node (lf 13745439023113) (lf 878301993364799516) (lf 6936723446222775697420) (lf 13745439023113)) (node (lf 68723570860061) (lf 1008892084880769052) (lf 134154915610740) (lf 68723570860061)) (node (lf 942147) (lf 9150593966940080570422) (lf 942147) (lf 942147)) (node (lf 114852675792886373586534460) (lf 909832139498405930) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 1319063) (lf 783705503086870544) (lf 846777894948012052) (lf 1319063)) (node (lf 12027736550504384708614) (lf 9150666010240467468316) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 7449976939) (lf 138554572243056) (lf 7449976939) (lf 7449976939)) (node (lf 3522833) (lf 105015978426428) (lf 3522833) (lf 3522833))))) (node (node (node (node (lf 1597575) (lf 3227943) (lf 122608163618876) (lf 1597575)) (node (lf 4362346521) (lf 7822122127965194256400) (lf 882786896999645204) (lf 4362346521)) (node (lf 129207314800843) (lf 123151745187884) (lf 129207314800843) (lf 129207314800843)) (node (lf 68727060930605) (lf 8043744303011894837332) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 15944059559947) (lf 3490127) (lf 6376095824) (lf 15944059559947)) (node (lf 11068316686594672508940) (lf 116557896908816) (lf 7453367404769078444074) (lf 11068316686594672508940)) (node (lf 64327672045651) (lf 1135039055815114796) (lf 64327672045651) (lf 64327672045651)) (node (lf 7718199347) (lf 1062924286098661384) (lf 7718199347) (lf 7718199347))) (node (node (lf 10134659219) (lf 3424633) (lf 6936741458422261956616) (lf 10134659219)) (node (lf 100617327796375) (lf 1135002771930857496) (lf 14496268336) (lf 100617327796375)) (node (lf 1126021967331868826) (lf 1080966172666970164) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 136905775554777) (lf 118757188689940) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 12550627475) (lf 107214061076526) (lf 846777894411141132) (lf 12550627475)) (node (lf 138551351550108) (lf 954848888547082268) (lf 1098986069003206724) (lf 138551351550108)) (node (lf 16443580645) (lf 9298239979323086733370) (lf 16443580645) (lf 16443580645)) (node (lf 2056439) (lf 105015977410608) (lf 2056439) (lf 2056439)))) (node (node (node (lf 10000375941) (lf 3244337) (lf 945863680263340100) (lf 10000375941)) (node (lf 1368103) (lf 1008885487811002384) (lf 9003056024455457079316) (lf 1368103)) (node (lf 61028331806791) (lf 954865381221548076) (lf 61028331806791) (lf 61028331806791)) (node (lf 7584211023) (lf 9150593986731289870426) (lf 7584211023) (lf 7584211023))) (node (node (lf 10537246853) (lf 3539287) (lf 1044957723190165586) (lf 10537246853)) (node (lf 1071961176664260750) (lf 9298113855443775946768) (lf 97862709297200) (lf 1071961176664260750)) (node (lf 134704470319253) (lf 8855256906177794457646) (lf 134704470319253) (lf 134704470319253)) (node (lf 68727597867093) (lf 122607895674892) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 29138736029701) (lf 3441023) (lf 846777894142705672) (lf 29138736029701)) (node (lf 67623924949019) (lf 14362001432) (lf 9002893911361545863218) (lf 67623924949019)) (node (lf 1826911) (lf 963883575726948404) (lf 1826911) (lf 1826911)) (node (lf 8389615723) (lf 105015709843494) (lf 8389615723) (lf 8389615723))) (node (node (lf 85835946946058649289785356) (lf 131948911951907) (lf 1098955282677628940) (lf 85835946946058649289785356)) (node (lf 869299194305118368) (lf 9298023790048298139676) (lf 1098997070428012626) (lf 869299194305118368)) (node (lf 16040927463) (lf 8855446067257749012544) (lf 16040927463) (lf 16040927463)) (node (lf 8658034785) (lf 14496292912) (lf 8658034785) (lf 8658034785)))) (node (node (node (lf 11208302727) (lf 3522871) (lf 909835982755938374) (lf 11208302727)) (node (lf 12416508041) (lf 837748699420852240) (lf 118759605190694) (lf 12416508041)) (node (lf 62128917192721) (lf 14227767340) (lf 62128917192721) (lf 62128917192721)) (node (lf 62129856946281) (lf 1004384089891045384) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 13892968591) (lf 3514795) (lf 127556167467100) (lf 13892968591)) (node (lf 1466419) (lf 10469212184) (lf 891816085010481200) (lf 1466419)) (node (lf 135804250415315) (lf 138550143057966) (lf 135804250415315) (lf 135804250415315)) (node (lf 1135043461982863572) (lf 118760074739724) (lf 1135043461982863572) (lf 1135043461982863572))) (node (node (lf 1677910023) (lf 1080943082922598416) (lf 9003074032256896827400) (lf 1677910023)) (node (lf 9224227824150619963546) (lf 1117015860944044056) (lf 118760544862278) (lf 9224227824150619963546)) (node (lf 12987084341976450596896) (lf 7822257256844736544822) (lf 12987084341976450596896) (lf 12987084341976450596896)) (node (lf 68727732084845) (lf 1098969576328912934) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 846763051944411276) (lf 16913031292) (lf 846758097833033748) (lf 846763051944411276)) (node (lf 11953940565910645915652) (lf 8855392004271011168284) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 1621361843598311524) (lf 123159664394326) (lf 1621361843598311524) (lf 1621361843598311524)) (node (lf 3211529) (lf 105015709941810) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1138699) (lf 3195205) (lf 118760813355082) (lf 1138699)) (node (lf 129205167055019) (lf 102264245534736) (lf 846770192460939306) (lf 129205167055019)) (node (lf 120410953392339) (lf 1008922871206674476) (lf 120410953392339) (lf 120410953392339)) (node (lf 111225898279995991730552880) (lf 1004411577682149384) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 79724190736521) (lf 3260781) (lf 6272523563778688778248) (lf 79724190736521)) (node (lf 64325524299827) (lf 123151745122328) (lf 108857020432432) (lf 64325524299827)) (node (lf 136354006221012) (lf 9298140893534214635566) (lf 136354006221012) (lf 136354006221012)) (node (lf 16577880279) (lf 1004396185324437524) (lf 16577880279) (lf 16577880279))) (node (node (lf 1261025489527685140) (lf 13086654508) (lf 6936741460621285212172) (lf 1261025489527685140)) (node (lf 35738221912093) (lf 783712100559470620) (lf 1099005864776204392) (lf 35738221912093)) (node (lf 1925349) (lf 7822284280641524072506) (lf 1925349) (lf 1925349)) (node (lf 139104664527037) (lf 118760074985514) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 1269911) (lf 864770297587499024) (lf 101165002522644) (lf 1269911)) (node (lf 1035945575865442498) (lf 837765192095219756) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 7449960523) (lf 8265096221399022469198) (lf 7449960523) (lf 7449960523)) (node (lf 3408153) (lf 122608835559494) (lf 3408153) (lf 3408153)))))) (node (node (node (node (node (lf 286725) (lf 3375389) (lf 14967046328) (lf 286725)) (node (lf 1564823) (lf 1080943082922508304) (lf 1062950677062189076) (lf 1564823)) (node (lf 1663051) (lf 1008901980485435436) (lf 1663051) (lf 1663051)) (node (lf 15906726091) (lf 8265105228598277226574) (lf 15906726091) (lf 15906726091))) (node (node (lf 2885902347) (lf 3162439) (lf 1044946177043005514) (lf 2885902347)) (node (lf 1053944579064422538) (lf 9150422809263519252496) (lf 1098971775351783466) (lf 1053944579064422538)) (node (lf 133604958691475) (lf 1008923970718318636) (lf 133604958691475) (lf 133604958691475)) (node (lf 16175186156) (lf 74773166686216) (lf 16175186156) (lf 16175186156))) (node (node (lf 87970662170764) (lf 3441009) (lf 972854494452875272) (lf 87970662170764)) (node (lf 11363716799950764785684) (lf 819750793317302296) (lf 1044946171204288560) (lf 11363716799950764785684)) (node (lf 67626206978131) (lf 9298239972726016966702) (lf 67626206978131) (lf 67626206978131)) (node (lf 9150697582724241866934) (lf 1004406080929234964) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 1946378259) (lf 548908) (lf 101164465389580) (lf 1946378259)) (node (lf 68723570810909) (lf 7822203199355556839452) (lf 1044938474622943292) (lf 68723570810909)) (node (lf 1990891) (lf 123157785346106) (lf 1990891) (lf 1990891)) (node (lf 139104597409980) (lf 1044940128319766570) (lf 139104597409980) (lf 139104597409980)))) (node (node (node (lf 1089541) (lf 3309867) (lf 1044957721713770556) (lf 1089541)) (node (lf 10805813393) (lf 9297861653864642740240) (lf 1062930883168305172) (lf 10805813393)) (node (lf 15906463885) (lf 12214255660) (lf 15906463885) (lf 15906463885)) (node (lf 13429788191944845590572) (lf 8855446078252865290324) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 9887580933094851559428) (lf 3260753) (lf 129755190755408) (lf 9887580933094851559428)) (node (lf 26941189316623) (lf 136349106503696) (lf 1062968270724628522) (lf 26941189316623)) (node (lf 64327672045637) (lf 927837185984856110) (lf 64327672045637) (lf 64327672045637)) (node (lf 16577880275) (lf 666609717040283660) (lf 16577880275) (lf 16577880275))) (node (node (lf 14161207443) (lf 3187075) (lf 846751500763267080) (lf 14161207443)) (node (lf 9076653869361651826838) (lf 131948911951896) (lf 129749620588592) (lf 9076653869361651826838)) (node (lf 53332555816989) (lf 1080969471201902644) (lf 53332555816989) (lf 53332555816989)) (node (lf 136905641238745) (lf 1044957719029415956) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 1286173) (lf 1008913530592428078) (lf 101164465750028) (lf 1286173)) (node (lf 516143) (lf 7822239228152575868956) (lf 1044953873959944260) (lf 516143)) (node (lf 1941733) (lf 131954281152576) (lf 1941733) (lf 1941733)) (node (lf 2023647) (lf 108864469516336) (lf 2023647) (lf 2023647)))) (node (node (node (lf 1613957) (lf 3277107) (lf 122608700588100) (lf 1613957)) (node (lf 10847144912192639614982) (lf 6715398548333900709904) (lf 801731996492890150) (lf 10847144912192639614982)) (node (lf 131405532717255) (lf 1135009369000722476) (lf 131405532717255) (lf 131405532717255)) (node (lf 16175194347) (lf 9298276037806919712880) (lf 16175194347) (lf 16175194347))) (node (node (lf 5301723147) (lf 3178845) (lf 14497079388) (lf 5301723147)) (node (lf 35737416622097) (lf 9150566924451595370512) (lf 107764488110128) (lf 35737416622097)) (node (lf 1098997070630109380) (lf 8855274920576303972398) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 112434528969722038816768052) (lf 891789698409218060) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 83418980840616371454885892) (lf 79167790276624) (lf 7231970428395444469768) (lf 83418980840616371454885892)) (node (lf 94905178124558541550600218) (lf 16912449560) (lf 891816092660973628) (lf 94905178124558541550600218)) (node (lf 1843423) (lf 981901273039798324) (lf 1843423) (lf 1843423)) (node (lf 8255135803) (lf 1004411579695415334) (lf 8255135803) (lf 8255135803))) (node (node (lf 85837127663781805736230924) (lf 981891933365026870) (lf 747678905225494548) (lf 85837127663781805736230924)) (node (lf 581699) (lf 131951865233436) (lf 1062977062656868444) (lf 581699)) (node (lf 16040911015) (lf 123159127523406) (lf 16040911015) (lf 16040911015)) (node (lf 3162371) (lf 127556167467056) (lf 3162371) (lf 3162371)))) (node (node (node (lf 13355901063) (lf 3506491) (lf 122608834805830) (lf 13355901063)) (node (lf 1908873) (lf 981863889644191760) (lf 8560136018197622521894) (lf 1908873)) (node (lf 12396716473473078771728) (lf 16643981356) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 62129722695761) (lf 105012487651336) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 44531361898505) (lf 3260771) (lf 134148203995228) (lf 44531361898505)) (node (lf 92487031301390908245950482) (lf 1134992876326060056) (lf 1044938474622779440) (lf 92487031301390908245950482)) (node (lf 8191327264458147414166) (lf 9150512897748741242926) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 8121147507) (lf 1044940126306500620) (lf 8121147507) (lf 8121147507))) (node (node (lf 5838921751) (lf 107214061027352) (lf 7231790286609372577804) (lf 5838921751)) (node (lf 35738222026781) (lf 837755296490553372) (lf 129754720993360) (lf 35738222026781)) (node (lf 876645) (lf 123157516910646) (lf 876645) (lf 876645)) (node (lf 68727329366109) (lf 122607895920682) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 778273) (lf 1008926176385433690) (lf 118757188304916) (lf 778273)) (node (lf 1630279) (lf 8265123215508996046876) (lf 1630279) (lf 1630279)) (node (lf 16712016103) (lf 131956025983066) (lf 16712016103) (lf 16712016103)) (node (lf 3178765) (lf 122607492628530) (lf 3178765) (lf 3178765))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3522845) (lf 127558315606120) (lf 77978150488493595035746308)) (node (lf 8191210140627507527822) (lf 6420169578360718196752) (lf 7453331363877431509012) (lf 8191210140627507527822)) (node (lf 12175256455500754599946) (lf 100059182432300) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 16846250187) (lf 9298140911126400680014) (lf 16846250187) (lf 16846250187))) (node (node (lf 10403029131) (lf 3293511) (lf 1062972121162809418) (lf 10403029131)) (node (lf 33538124898317) (lf 7896071233846752313360) (lf 118759605223466) (lf 33538124898317)) (node (lf 8929206034056162730178) (lf 1080983764853276716) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 7986913395) (lf 105012488011784) (lf 7986913395) (lf 7986913395))) (node (node (lf 1543675923) (lf 3539313) (lf 6936642379230459625480) (lf 1543675923)) (node (lf 11437260579116744491030) (lf 927837185984806936) (lf 127550328799280) (lf 11437260579116744491030)) (node (lf 67626072694811) (lf 981884780365135924) (lf 67626072694811) (lf 67626072694811)) (node (lf 13872528070710259515496) (lf 909808494965243924) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 6107127819) (lf 119859854393388) (lf 118756651433996) (lf 6107127819)) (node (lf 139100906021021) (lf 9150368772665060474908) (lf 1044938474623041596) (lf 139100906021021)) (node (lf 7315726437) (lf 8043735281518988918842) (lf 7315726437) (lf 7315726437)) (node (lf 1056863) (lf 1062972119015325738) (lf 1056863) (lf 1056863)))) (node (node (node (lf 1409392645) (lf 3359023) (lf 891820484734795844) (lf 1409392645)) (node (lf 15100813457) (lf 837748699420786704) (lf 9002956945263654748180) (lf 15100813457)) (node (lf 129755929673868) (lf 981884780365135916) (lf 129755929673868) (lf 129755929673868)) (node (lf 16980484331) (lf 9298239993616737894484) (lf 16980484331) (lf 16980484331))) (node (node (lf 9887652997286160605188) (lf 3195219) (lf 134155384815696) (lf 9887652997286160605188)) (node (lf 91277957943849737030778894) (lf 8265069165716397735952) (lf 101167015542832) (lf 91277957943849737030778894)) (node (lf 12544308438262509879316) (lf 1080959575597154350) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 16309182643) (lf 860280996711710732) (lf 16309182643) (lf 16309182643))) (node (node (lf 7748434236364146507923) (lf 3416479) (lf 74772159791112) (lf 7748434236364146507923)) (node (lf 16711622839) (lf 12482723864) (lf 1099008059235991600) (lf 16711622839)) (node (lf 68725987057749) (lf 14362001460) (lf 68725987057749) (lf 68725987057749)) (node (lf 1121531563521933528) (lf 1099000914557960212) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 51129237069837) (lf 548916) (lf 7231970430594467725324) (lf 51129237069837)) (node (lf 1564847) (lf 102265050841116) (lf 1098986069003305028) (lf 1564847)) (node (lf 1892455) (lf 8855365002464456196160) (lf 1892455) (lf 1892455)) (node (lf 1827007) (lf 122609103093808) (lf 1827007) (lf 1827007)))) (node (node (node (lf 2617319431) (lf 3391797) (lf 1062957277017636932) (lf 2617319431)) (node (lf 12282290311) (lf 7822203192758487072784) (lf 91264834207782) (lf 12282290311)) (node (lf 999912930287337614) (lf 963875879145439276) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 16040943823) (lf 107764958093380) (lf 16040943823) (lf 16040943823))) (node (node (lf 9731956871) (lf 3293533) (lf 127558315868264) (lf 9731956871)) (node (lf 62126769446957) (lf 9298167898639304491024) (lf 115461069619248) (lf 62126769446957)) (node (lf 1098997070629994644) (lf 7822284274044454305838) (lf 1098997070629994644) (lf 1098997070629994644)) (node (lf 139104664576213) (lf 1004413776973873164) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 954848892909928580) (lf 79168327147536) (lf 8707745983091911983112) (lf 954848892909928580)) (node (lf 103916399583387) (lf 1008922871206674456) (lf 1044938479991849020) (lf 103916399583387)) (node (lf 1843297) (lf 1008923970718318644) (lf 1843297) (lf 1843297)) (node (lf 16980598971) (lf 122610043371558) (lf 16980598971) (lf 16980598971))) (node (node (lf 88521223348365) (lf 14227767331) (lf 765693303735009300) (lf 88521223348365)) (node (lf 1630403) (lf 7896134290838605381660) (lf 1630403) (lf 1630403)) (node (lf 9076870068535266164902) (lf 117661971955796) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3227907) (lf 129755190755376) (lf 3227907) (lf 3227907)))) (node (node (node (lf 13745036271623) (lf 3408193) (lf 1062958370959122502) (lf 13745036271623)) (node (lf 32438747504683) (lf 100065222246416) (lf 1098969576328790054) (lf 32438747504683)) (node (lf 63228026216531) (lf 981897974504865836) (lf 63228026216531) (lf 63228026216531)) (node (lf 62129722499121) (lf 105015709597704) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 44532435656717) (lf 3211625) (lf 1062977070374420584) (lf 44532435656717)) (node (lf 133603213598867) (lf 102258474057752) (lf 107757508788272) (lf 133603213598867)) (node (lf 123709622509781) (lf 8855392014166615818286) (lf 123709622509781) (lf 123709622509781)) (node (lf 7986896983) (lf 1062926485121916940) (lf 7986896983) (lf 7986896983))) (node (node (lf 14429642887) (lf 85765396914204) (lf 6272640659568023879692) (lf 14429642887)) (node (lf 68723570860085) (lf 954848888547016732) (lf 14497022044) (lf 68723570860085)) (node (lf 942183) (lf 8855392018564662329398) (lf 942183) (lf 942183)) (node (lf 114852675792889672658419772) (lf 1004410480452206634) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 778263) (lf 1135043453861691459) (lf 1098959680723877908) (lf 778263)) (node (lf 12027736550504854511682) (lf 8855446047466539712540) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 16712081641) (lf 136354475212896) (lf 16712081641) (lf 16712081641)) (node (lf 3326221) (lf 1098983324385181746) (lf 3326221) (lf 3326221))))) (node (node (node (node (lf 1597573) (lf 3522847) (lf 134155385372788) (lf 1597573)) (node (lf 4362346525) (lf 7084252365015470014480) (lf 9002857866071852417044) (lf 4362346525)) (node (lf 14698537163) (lf 113254932578348) (lf 14698537163) (lf 14698537163)) (node (lf 68727060930667) (lf 9150666037728258162766) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 11476885643) (lf 3260747) (lf 122609640030288) (lf 11476885643)) (node (lf 59927477755949) (lf 9150449830861283524624) (lf 846770193803214890) (lf 59927477755949)) (node (lf 8929206034056095482002) (lf 1117015860944044076) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 7986896979) (lf 1044909887320743944) (lf 7986896979) (lf 7986896979))) (node (node (lf 3422773267) (lf 3252619) (lf 747672308155727880) (lf 3422773267)) (node (lf 101717107957927) (lf 1008901980485435416) (lf 115454895603760) (lf 101717107957927)) (node (lf 120410684874907) (lf 12482723892) (lf 120410684874907) (lf 120410684874907)) (node (lf 1693423836756623464) (lf 945837291984273428) (lf 1693423836756623464) (lf 1693423836756623464))) (node (node (lf 10537361547) (lf 136347495456812) (lf 1098955282677366796) (lf 10537361547)) (node (lf 1135012671898730652) (lf 864776894657495068) (lf 8707773037675025088580) (lf 1135012671898730652)) (node (lf 7315693637) (lf 9150593969139103825978) (lf 7315693637) (lf 7315693637)) (node (lf 974959) (lf 122607492284464) (lf 974959) (lf 974959)))) (node (node (node (lf 10000343173) (lf 3522863) (lf 107764957970500) (lf 10000343173)) (node (lf 417827) (lf 954842291477250064) (lf 1098997066267262996) (lf 417827)) (node (lf 1695823) (lf 1135007169977434156) (lf 1695823) (lf 1695823)) (node (lf 16980484325) (lf 9150593984532266614870) (lf 16980484325) (lf 16980484325))) (node (node (lf 86321394720901) (lf 3359063) (lf 115455097012306) (lf 86321394720901)) (node (lf 131403384938639) (lf 8265096187314162008080) (lf 909824986230177840) (lf 131403384938639)) (node (lf 119311307530389) (lf 7822239238048180518958) (lf 119311307530389) (lf 119311307530389)) (node (lf 66528306159669) (lf 76972189679628) (lf 66528306159669) (lf 66528306159669))) (node (node (lf 29139004465171) (lf 3359103) (lf 1062924286098276360) (lf 29139004465171)) (node (lf 33539064487979) (lf 1008911876090232856) (lf 1044936280565940274) (lf 33539064487979)) (node (lf 12839492374438441861204) (lf 16643981364) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 1121530463204868280) (lf 122606686961702) (lf 1121530463204868280) (lf 1121530463204868280))) (node (node (lf 51129237020685) (lf 116553870237748) (lf 8707745985290935238668) (lf 51129237020685)) (node (lf 96718788228421268288176160) (lf 7822284264148849655836) (lf 9003074066341757288518) (lf 96718788228421268288176160)) (node (lf 7449927751) (lf 9298113881832055013440) (lf 7449927751) (lf 7449927751)) (node (lf 8658067553) (lf 115455096930352) (lf 8658067553) (lf 8658067553)))) (node (node (node (lf 4765048839) (lf 3424567) (lf 1098986069003329604) (lf 4765048839)) (node (lf 1515687) (lf 9150368766067990708240) (lf 1062940778772693030) (lf 1515687)) (node (lf 62128917192783) (lf 1116998268757737516) (lf 62128917192783) (lf 62128917192783)) (node (lf 16040714415) (lf 630578720997998600) (lf 16040714415) (lf 16040714415))) (node (node (lf 13892706443) (lf 3440993) (lf 134154915668084) (lf 13892706443)) (node (lf 11216124826914795126800) (lf 85764859985944) (lf 129754720993328) (lf 11216124826914795126800)) (node (lf 12618104422856248672278) (lf 123156980039726) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 139104664461525) (lf 945860934504169484) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 116558702747780) (lf 878304191582781456) (lf 1098953083654373384) (lf 116558702747780)) (node (lf 7010609527555859234970) (lf 1008926169741606936) (lf 118760410644548) (lf 7010609527555859234970)) (node (lf 12986944728738600452128) (lf 1080987063388209204) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 16846250171) (lf 1062954526560845862) (lf 16846250171) (lf 16846250171))) (node (node (lf 720662262378037388) (lf 16107724912) (lf 765693306687799316) (lf 720662262378037388)) (node (lf 1459221260487139394) (lf 9150512887853136592924) (lf 1459221260487139394) (lf 1459221260487139394)) (node (lf 13282196226605860044900) (lf 136353669906516) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3326211) (lf 134153237332016) (lf 3326211) (lf 3326211)))) (node (node (node (lf 9731907719) (lf 3522881) (lf 111063492853834) (lf 9731907719)) (node (lf 90068884532266470469812234) (lf 8855256889685120040976) (lf 9003074048749571244070) (lf 90068884532266470469812234)) (node (lf 102158438002440724053245970) (lf 1135020364117164076) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 111225898279995991999184944) (lf 882780300131205128) (lf 111225898279995991999184944) (lf 111225898279995991999184944))) (node (node (lf 44533509398537) (lf 3178861) (lf 1099008059235991647) (lf 44533509398537)) (node (lf 133053390676114) (lf 116553870049304) (lf 1044942872669356080) (lf 133053390676114)) (node (lf 1117015867454570708) (lf 9150548926545760272430) (lf 1117015867454570708) (lf 1117015867454570708)) (node (lf 16712130791) (lf 1099000914021089292) (lf 16712130791) (lf 16712130791))) (node (node (lf 18143619751945) (lf 107214061027372) (lf 8707610877302113878028) (lf 18143619751945)) (node (lf 35738221977645) (lf 1080949679992438812) (lf 129754720993372) (lf 35738221977645)) (node (lf 942115) (lf 9150666024534118629430) (lf 942115) (lf 942115)) (node (lf 139105067245805) (lf 105014769614890) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 1319055) (lf 79168327057424) (lf 882806691967041556) (lf 1319055)) (node (lf 127008023109831) (lf 9298239962830412316700) (lf 127008023109831) (lf 127008023109831)) (node (lf 8255283307) (lf 138555109113976) (lf 8255283307) (lf 8255283307)) (node (lf 3293461) (lf 107764958822468) (lf 3293461) (lf 3293461))))) (node (node (node (node (lf 1204363) (lf 3260711) (lf 1004418178241675324) (lf 1204363)) (node (lf 6509830169) (lf 8043483056850111528976) (lf 8707745989688981749780) (lf 6509830169)) (node (lf 129206509461643) (lf 131948911951916) (lf 129206509461643) (lf 129206509461643)) (node (lf 13429788193594314408036) (lf 8265123246295321624660) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 24740152582155) (lf 3539279) (lf 14966030416) (lf 24740152582155)) (node (lf 11068532865973856059404) (lf 117657408552976) (lf 972885283060613162) (lf 11068532865973856059404)) (node (lf 51132995624981) (lf 1135043453861691436) (lf 51132995624981) (lf 51132995624981)) (node (lf 16577896691) (lf 1062972116733624328) (lf 16577896691) (lf 16577896691))) (node (node (lf 10403094675) (lf 3449251) (lf 972870987127537672) (lf 10403094675)) (node (lf 135801968418983) (lf 105557411659800) (lf 127557845188656) (lf 135801968418983)) (node (lf 1126021967331803290) (lf 1135009369000722484) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 136905775554745) (lf 122610043224084) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 14698111123) (lf 878301994572759086) (lf 882806691430170636) (lf 14698111123)) (node (lf 1564735) (lf 981870486713958428) (lf 972892981386952772) (lf 1564735)) (node (lf 15638241477) (lf 113262583201856) (lf 15638241477) (lf 15638241477)) (node (lf 2056431) (lf 122608163455024) (lf 2056431) (lf 2056431)))) (node (node (node (lf 1155205) (lf 3309873) (lf 1004418178778546244) (lf 1155205)) (node (lf 56628540203047) (lf 1080943082922672144) (lf 9003074038853966594068) (lf 56628540203047)) (node (lf 43435743043599) (lf 981886979388424236) (lf 43435743043599) (lf 43435743043599)) (node (lf 7584210991) (lf 9298167939321234718810) (lf 7584210991) (lf 7584210991))) (node (node (lf 702640716170477700) (lf 3391835) (lf 1062964968028889170) (lf 702640716170477700)) (node (lf 1071961176664227982) (lf 8855401004873196158992) (lf 1044932977064558640) (lf 1071961176664227982)) (node (lf 134704738771141) (lf 9150404811357684154414) (lf 134704738771141) (lf 134704738771141)) (node (lf 68727597867061) (lf 882810539720867852) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 46732801155093) (lf 3506559) (lf 101164197216264) (lf 46732801155093)) (node (lf 67623924883483) (lf 14630469656) (lf 8707908135768241799218) (lf 67623924883483)) (node (lf 794719) (lf 981897974504865844) (lf 794719) (lf 794719)) (node (lf 8389615707) (lf 122607895887910) (lf 8389615707) (lf 8389615707))) (node (node (lf 85837127537679366701088780) (lf 131948912074804) (lf 1044953870201847820) (lf 85837127537679366701088780)) (node (lf 106115624304824) (lf 113260167282716) (lf 1098993765584699474) (lf 106115624304824)) (node (lf 16577798375) (lf 9298239982621621616704) (lf 16577798375) (lf 16577798375)) (node (lf 8658034753) (lf 12818546736) (lf 8658034753) (lf 8658034753)))) (node (node (node (lf 13355786375) (lf 3359035) (lf 108864469598278) (lf 13355786375)) (node (lf 15637880999) (lf 864770297587728400) (lf 7231970444888118886438) (lf 15637880999)) (node (lf 1513271053890756686) (lf 14362001452) (lf 1513271053890756686) (lf 1513271053890756686)) (node (lf 62129856946257) (lf 860278797419986952) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 1187857) (lf 3539297) (lf 127550328922204) (lf 1187857)) (node (lf 32439284441139) (lf 954848888546885656) (lf 103359462211632) (lf 32439284441139)) (node (lf 135804250415303) (lf 7822347324439237607470) (lf 135804250415303) (lf 135804250415303)) (node (lf 1117027414004498644) (lf 118756651819020) (lf 1117027414004498644) (lf 1117027414004498644))) (node (node (lf 3691192343) (lf 1080943082922860560) (lf 6124985642184786214924) (lf 3691192343)) (node (lf 9224227823600260169882) (lf 1135030259721961496) (lf 1062958376059502662) (lf 9224227823600260169882)) (node (lf 15101313240) (lf 8855274924974350483510) (lf 15101313240) (lf 15101313240)) (node (lf 68727732084797) (lf 1099000915765919782) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 846764701413179532) (lf 1008919579315667022) (lf 882786895388868628) (lf 846764701413179532)) (node (lf 11953940565910645915652) (lf 9150539909450900865052) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 1621361844068098150) (lf 131955757547606) (lf 1621361844068098150) (lf 1621361844068098150)) (node (lf 3227913) (lf 122607895986226) (lf 3227913) (lf 3227913)))) (node (node (node (lf 1812045835) (lf 3227973) (lf 118760812568650) (lf 1812045835)) (node (lf 102266259726474) (lf 7822257235954015617040) (lf 93463857463338) (lf 102266259726474)) (node (lf 133605092925651) (lf 1080980466318344236) (lf 133605092925651) (lf 133605092925651)) (node (lf 111225898279994892218925104) (lf 909832137216704520) (lf 111225898279994892218925104) (lf 111225898279994892218925104))) (node (node (lf 88520417976457) (lf 3309933) (lf 630578717843881992) (lf 88520417976457)) (node (lf 64324987412501) (lf 131948911886360) (lf 118760543928368) (lf 64324987412501)) (node (lf 136354476007638) (lf 8855446057362144362542) (lf 136354476007638) (lf 136354476007638)) (node (lf 16577880247) (lf 122605479002132) (lf 16577880247) (lf 16577880247))) (node (node (lf 1261021641035644936) (lf 107214597963820) (lf 7231889365801174908940) (lf 1261021641035644936)) (node (lf 68723839311917) (lf 6715398554930970476572) (lf 1099008063799459948) (lf 68723839311917)) (node (lf 1990885) (lf 8043645209526441345082) (lf 1990885) (lf 1990885)) (node (lf 139105000128748) (lf 118758665084970) (lf 139105000128748) (lf 139105000128748))) (node (node (lf 1269903) (lf 9663873040) (lf 945857086750343188) (lf 1269903)) (node (lf 963883583311200390) (lf 864786790262095916) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 8255266891) (lf 8855392031758801862734) (lf 8255266891) (lf 8255266891)) (node (lf 3424537) (lf 122609103994954) (lf 3424537) (lf 3424537)))))))
set_option maxRecDepth 524288 in
private def p37262 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x156c0df945d91aa516e4978808a81b503444c54578e961d242c5544f845a512e0688108a893182c32c544787520cb41e1544387520f0aa20c1eb01f150ee3a6878488a3153406e8450a8731d44241851ca86f14fc11294110ab650ce43a88db91ba236aa08c22507714dce01e941500494dbe3a3819106891d5e1d5875726c3191c3d8535d8da61e0a47dc6af025a0bd20efc0d1045a04020eec1dd03e6077a477c579286e189a3eec2ff095a044c0a347d18b76015c1fa47cd92521f722bbc5770b424dc22bbc57722821f443e648918e9e1ec23e8c02d28911f363e683c528911f36a2485ab26ea1634448887d10fe1f343e888ef11f64dbc9b185a726e61d9c3339357a822187a99ac74d0efd22462c683da904b1d9c31347c9805203b405445778aee5122310c88710f515de3109357234a024494785ab26ea1634a19887b0f9220942d385ab26ea224434a93350aee15c4310807d003e4dcca25857f26b94d5e2d5937511221a5499a85770aea15c42b7862100fa007c2c6857f0b4e50cc9b9887b0f9220949ab928f05264d7613b833505ed4d5e018945728860a6c9a54891a88218842d593750b1a16b49ab943310f61f2444893610132024c94791a500620a4ca1c48918bf218842d69357078a01f400f80190b564dd42c6889111c2104421b944f26ba16cc2bc943b046a511c947934b0ed20244313829b2349513e2c0857b0801511e11a8237251e510c99a543b878a01f400f858d0b0215fc47b88fb0f921f44448887f08260f5c2818499094250eaa1bc8f7124e23829b5c6690c45497606f807a9033199c312c5f90c4518863108581007200942d393730b5a4d5c2d593750b1a15f431291a5006220649f980df26d621f43e6883b04b24974968829905ae0a8c1528283251d4dae1e2943107be4804250812326d54fce01c807a9033169ca1b93728c4b169c9b988192696511ca1b85a726e616ac9ba876927e61892a23d34b0b4e4dcc14b92d0a7e716349f988f89033401c80280390c4216040128819240216b49ab83c50b4e4dcc2d593750b1a50c4968887d0cd24fce3e688ef04b2176c2da925c903351340e9941501fa02fa310c5810022006ca2385a726e618849a585ad26ae00c401991a52402074ca2746218b1a16ac9ba804900ba497402f935d0b66006ca238621251e0a442fd876910321f249f94819852217ec00182330afe20644128843048e09dc9fb830d066a0be499a4621a88e016c02c80110b564dd42be9005200e16b42d3935726e600c401991a524020a0c151862128b302fc0e481cf041d188606f862125a1511ea23928f00ba49742d6935700be4d742d983c7009216341ed887b0f922064119857d05060a8c12254578b1a0f6c43d87c911c2169c9b9857928aa1a543b4933528864d2aa23c5ad26ae169c9b985fb00be4d741e385ab26ea1634a23934b05221da4a2ac3db0c4e514e43f9451922e23eaa23c05d24ba16b49ab85a726e617ec02f935d04660f1c2c6944b28a2469404083db10f61f24412944704e9514602d8059003600442c09005200e513410781cd289f1b8c05f544d83a203fc05f544b851a4b42a24c5ad26ad511e15292d0a87b50f441247d38fa6244c36454458e0a05c419254438afe0d2417b54418b4e4dcaa1fc891287b249c43d54398b4e4dcc2fd85ad26ae0f142d0937107b621fc3e888fb287150ee24a936aa873188ca1bc66925a150d600c801300f550ce1e283d7094e4dbaa18c599006612b41ef542f843207c42ac88111272234aa16c71b0f6150ae0db80aea8530584375942783021c5ca12c80111ba248aa11c4c302a150863258686a83f07dc0fa82bf0f4a0c9aa0ec64d057d506e1d2815f0dda0c5438b8853127224620abc74d0a3905460ab801502a118a604880be8ac7151c2b146258c52159c3125419a82a0532a0bd35104ae49a2310c6690b1e0a5c3b482d7107620f43e687d111f223c431094118ada176a003c007000a5042a0ac11f023a083aa09c5dd280f501c40c44518cae114215ec3af0579211647685dc801300240018844a8231a54173540f8a9a1142411c5a10b564eca3ecc7d91045223e468888ea81b24e4482540b924e2242443c7c9110d502600380010b6a09129fbc007000a0bf49fb5407924e23b2a02c9271049500e4448892a80302fc00f814ca53b17ec2fc929c91671f4c45953ff801200049fec5b307e54fee3e688eea7f317742b786c4a7ef0cdc34a82e8908f1f4c42348898f9a22229fac5ad047521162fc84109037206c4948844a7e723dc31353f19122249c47b53ef9252206a9f6c5a10b5a169c9d842b9875e0ae29f5c4c127cd4fa64938818a7cf0f341f253e58b6a17729f1c8d90fe3242c3f853e182d605bc012416982da05a401243c187520f029efc74d033614729eec549082e114294dc38b04520f026c0c85f127224aa1dbc3a1076d35fe09082f48dc701dc03c80248dbb1b8c2bf86dc98a30a64145929a987f31441bb8363187e31042918c3c98a34f746bf836b18a2148c6294d7f9b02148c6bf53dd989a469e1b58d7ca287469c0759142a7b719c4337937aa6674d2499982fd26d14f660fb81ff03b54f5e2c282ed04a94f569ea866f0cce4b9a9ead2e90ce24e4a9e9c06100ca083a9e8c03d02a94f3e14d8297052245e29e6c2250769) (ReplayFast.packedGroup 6 0x9da13cc23504f109d611a8274882b0f2420a455b8a7e156a1f7c3c707dd0fd61e383f4862b0e9418a42478466091a122c23304890ab61d382ac88230f242084311874a0c42187c3a5061d0d0e1d18342855f0e9c15742e9846e0ba243cc3a127990ed61d083b487670e841d943db878a0f6a1ebc3c507ad11de1e5847687e30f1c1f843f3878e0fca239c3cb08e511ee1e5847a88eb0f2c23a45158a821452221c5450885204643c881090ef21e443b486990f221a242ec87910b920de43c8836900721e440147f590f21fd20f8c8dd03e1203646e880c913b237444e486b91ba230a3f9c8dd0fe5200646e8800801f21ac007484190d621023f7c86b0fdd1f9643587e4909721ac42547d591a21f52467c8d1119d22a646888a88fdb23443f649099216242244dc90b113520b6485882c916b247c45a4851923e214245cc91f1171240e497892c917f24bc45f4861925e2182427c92f109d20a6497882891cb24e447247d792721f5a45bc939116d226649c889890bf24e442f48539272214a480c9031225233648188cc8327245c0c948cb922e232a452c9171149225648b8894907b245c41e47eb922e1faa322c9290c89228e49488a2907724a441d4817924e205a3e3c9270f8d22b649388ac8f3725043cd48eb92761e6a474c93f0f35239e49e879a91cb24dc3cd4645920219122bcc8e70af1238e472857891c3238c2bc481791c215e240ac8eb0af1204e474857883e320540f84811902e07c2402c81303e11f5e40881f0832720140c9400f8fae003a3eac7d5001d1f3e3e7800e8f971f2c00747c78f8e003a404c2190a7e156c46a892f101206240e0892d0e821dc4469893910be0bfc1a2434187460d021a2c3a306890d1e1d183468a27150428944d58a86135226bc54309ad13662a184d88883151422044458a8a1112207c3c9081d104e1e48412881b0f242064479879611e2a82c53f0ab1155629f85548aaf14fc2ab54df844a537aa69c3ab29a50f961e683e482af15240ab43c384620f0aa5dc3ab297551ce1119472a8231f14a08548f8c02523aa81c22d28f551a63579468a8630f14a1855018456158a9b7c3a326dd1f461e387d0a8731524a1c541d875e50729f5c59f27d5208e2d6882285770ebc15d44558a9a115228cc5490a3110861e88420889f1534227444d8a9a1132229c54d08a50c8e1d68322864f0eb41934329875a0ca2247c3d3091d0d7e1d5835e86b30eac1ac435787560d5a24bc3d3092d12461e9849088070f3c20144ed8a9613b2275c54b09d513a62a584e886430eb41904325875a0c9294dc3ab253510161e7840488030f3c20043fd879e0ff21ffc3cf07fd12561e9849489cb152c27244e78a96139a1dfc3a9077d0ef61d483bc8a431524290451d8a92147228dc5490a35147e2a4851e8abf151c2af45618a8e1582a71c3cf29c553061e994c0a8f308a4a3c5445875a5112a7fc59d0db553f63268688a9f702eca3d54f982fa53de46b87ff923e1ffaa7ac12302a953ce01983dca9e3051ca4183dca9df161436d48bb91ba22ea42bc91f10ad53b636383dd29d7220c48a54e98226532aa73c229078153963fb89148b97172c2e18730856f1ec415b820ea9c701a42e68404a9c3036406a802487bb0f141ee54df8a7e1f142ac54dda3d24b940da9190a9b31f14298813b277e5174a6c54dba9b61294250921aa9b748ac256939e89270f4c24954d9842e0d9c0c481c0a74312949d054d78f7a14c49df821929ab237c0e0880f90f2203aa62c2252989534e3a783588abb14fc2ae43e580760f92a68c6490c8e162aa67c8d7123b247c48e53bf8a7e08642988558a75f48e49d784a3277d53363ce877ea9970f14019814529060f72249c6af0925532697d91ef09464c6a249c12d0925531e9b094bf0b15531629f87c50ab250cc1db435b87560d6aa61c54b0a8e13eaa60c5490a96123aa5fc5cb0b8e1ec2173c23705cd52f61e98123092552ee3a7835aa97317ec11a829111dd52de1e98492a96b23cc3f1c8d10fc552ce1e785c1080152c606182ac86bb0eac1ae54af87561d3c1ae54ad8332076aa55c61301320a129e7c7b30d7e1dc215fc3af057d46d61d482290779460e2d5823aa2fb52ac8c1917d051a46d28c1d3cf0512460aa55d17923120a448ca4c51852a3142a54c5930bb9529e15d94a58caa19442c543d9878a0f62a51c235010209daa1ec293287952862c983dca93f095c1928254a93b527489280ed230d527607880f72201526e021814ca9331e7439a54978f6a1dc2a4ac3ab0d421a941af549380620f7aa48c3ab0d421a941ac548f846a022c13b548d8dba1a8c26443df8b2e0f7aa1ec5970bf60f1411a8081006209dca1e83de91072344441548b8b561b6a3fbc8d10fed522601f823aa90f168c3be86daa90b0f140db94310fba520e44287f990d61fe2a40c141038151fe11883c0a8fb18fc1d382cb01860aaaa3dc0d1020d51e61c883c0a8ef18fc30e867aa8eb1ee41da54738a7e1f0422e855aa8e308b41e0546f878a165c1ed47c981021f22a36d4570f6151ae1e7854d0a961012a25c22f2895210e39187b08217249c4214105821607dc0825469825a125a189c3a50625519e3e6887ca8230e84a085465805a0f6aa31c54b27c200940ca820e905f24e4417546183f2082c081545f8a7e)) (q (ReplayFast.packedGroup 6 0x365c1d48d3706562d746ba82df02be219471e95dd25824af40cd89eaa57b325c6cb8d0104de55fc93c49ebaae6325c16889eb2b3a4af4af64865992e0b446cb819126de559443188651a02215c484959d2b2a0c4a49bc45d0a4a319c168893707164b7a49bcc671bd2066c22e82d10c3a4af4ab995ef05a2117411187b507520cacaf689371992569c2ae493785a2117449b8cdaabdf0f4c1e8851aa57b066c0a4848503ae4af428d55ed8a92538410795ed0f3e19440d18025050a019415c55ed857a0afca55824b0a3611f40b955ab81ba0afaacec45b0d72384aab2c26f28fa24d41a352bd884e4c424cbd5652b3a4af44cb92e4a57b1ed41c58c971b2e0b4430e87410ee624ac42f832b1b2e34dc6ba82df26de4af4aee8e3cab3b325c16892d2aacb1e4c63349958de60c4a35cc4512956545220dc6b91329068e20d81a30a3d547e01b807b00360532a87d51f037951061688c66a857147c6c5c1ff281d2fae195944297af203c0e1499785a2325a4cac5611bdd24d64308830901306243a0893503851fd63ff88048d731edc40486b917ea289422e8223132a2e3c06182cb16f21fd43c9852517d61d640d295390a3e2f5c203959c932b11743db8b7905a218743c9852517d61d640d295192b551e4e30e82d108ba1edca39950f11b21e4ca1546b98d722a9a3f8c59307b51ae64048df31a6e14cca3988d512061ae410c945b2aca236448487f111a620bcab4845d0f6e362cab19441013a02844ca89971816030c31f947d01f60ab433e804f0cf617ec2c785b528ed558e1658c0a9b1734dc299947311a62264ab4845d1b1632443ac95629b1755a4299947311aa0864a2d818b1b160702ab1c1a52a32558c63a55eb901e1dc2af4c03d017d20265e48aa7101237caaf3c3a310be1f5c1a2815905ba0c92404c5330f6e34dc22e8808abcb07fc28f55e3a7f62382aefc24905760ae43d295de9b1704e458048099012362aaf0c249057e577e1028326ab572f5c28f80c50c7a101cad555dd85e60bc40949438abb717340348402abb311f4201551581ba545235cc6b90e76525aaebc0a92bab1fbc44255d384ee013c3ea8826aacb04dcab255d18bba573e9fd887cab9b01b4ae5c23d0ba209aaacdc3ab2b35572601b94850049571e0ff8108ab8b0df4ada55c38ffe21c41dc553b8e9a54ea44fc2190276227c9df55c1898a4f9aadfc12102a55556141827f0c265552adec5a1291156ee01c95b98b4e08eaadbc2310ac156d61db81c32b67203443a55b18d9e5342ad7c8b711a61572129c25305d60092a31c0b728c556060c49580ab5b06540cb8024ab030dd4ac055ab8cf6503422155a9833252baacac7970cf553de0ca814903b124162ae889fa9ee060a3fac63f0186227c44c87f5106e2414aca55a78c7e030c46988d9105e1fc44849595a8fa565407c5563aac6147aad2c79d0f09568e3a78784ab4318d43c2559f8dfa1ec2acec6430885566e3a9835b0d531aa43d85599845252b2acbc04323055656149867aab27010c11d559190ea563e46d855cab1b030c31f9464ab171a7c36f558987021ee41db55878a661edc2ad55858f3e0d72ac1c1892b031d041a3557f8c120a02abec3b70ee655ee481886eaaf3066ca9d5577aa3a19eaabac55d29ee0602ab9c0bd0296075aa87c7c12a1e51caab8c2b9057e1944142556f8e9a5502ab6c3b52a360602ab5c0cb088955a6299952caacf1d642905565830e0702a96c21908ba0b4405194732a5a23640f587f101f154a622e82d32a51558e20395278c7a549aab0c01505e9557e2bf82f4aabb0b1c061955b876e54cc07c55598ea60674177835eaaaf23ec1af5555834a147a49ac773101f203c49a5553845e55460698108aa9f0564107554d85d60c82aa5c28306bd5526a87855aa88351040e1554782c20602aa2c22b0ac1550e0cd851eaa8311f428c553f8c7a110aa9ec1ff020514560c5852d0e7e1452a9dc4170a3d54b610c952caa33105c22849378e8224dc31f826f120a20bc42f9519055554e620b878d834a1d6428f467f8276070233cc67f0f1a19e2a9bc2190ab554d63e183b6aa671fcc43a482d81a20af2150c3b7054220b443955318f8a0edaa97c6370dae1dfaa96d4732a5751740e155298f8a0edca19855aaa4f03142215525921219f2487c877121d548e3e3887aaa4308bc2b0551fa8b61ff2a8ed5170ab9546e4008874aa3307ac1a3551791b62432a8ac6570579544e32182acaa2322cc440550f8ee6543648188d4aa174f8c07d43c387520f0aa84c8831025541e96b927b258e50f48c354b191ca234aa53c7d711a552861149442a90b016402d820ea8ef1f54409547583e223a2a32c0f90cf61fd4487545f8b3253b2a2cc9010af151563258682a89b031407d54378f6e14cca82542f8942477aa15c9090cf5507e32682baa7fb04b435782f6a7f3026c08242b7875e0ada9e6c03d28b14d8629f942e92830f14a2a493f8b224fe249ec3af294d24ee10c945e9273536c9d545598f7a156249bc7b528ed24be017942a904b1654412492d874250da494c02d2941249e3a59360923f0e9ca584917874251d21efc3c507bd244e1e29464921700cca4247c985261f2246ec1f9283d23461e393fc918700d4a2647dd80661f721dcc3a107710aae1d382aa84e708d41394277846a) (q (ReplayFast.packedGroup 6 0x5b7e7b596bf20655b7601683dd28ce01ca446c7d311195b6e1d583ad14d62a1416f8a76adb31a54af156d784b239bab6acbf9058e304ab50c3ab075a0ebc14096a104fd403612b900d0b265b4e12b8ff6ada3215c40256cf82c258bcb66d42502f9333e16982cb199d53a625694e8acf359e469056cb8b0e1b6ab64c6a3024612f4a5b56c787560eb41d782f305e2161400d8254a0ab0eac1d690552d3a3f82b62c08101515b0eb5d8f98ad835a941d683af0b5e16cc12a805d1cf551961689464ad7f0eac1d796bd8c26026414356bb8cd2176ab5cc8bb11d15adeaf185dcad6b17ec40b56b38c021042ac7d58f10b55ac607580ed1f615abe2a280cb03e15ab644487caad57221c46856a98f5a1a2410584531dce3b147658eb52d4f10e43388ab0ad4b0eb41d796a38b9a01a412a56a18b065a7e00c8254ab6756cc0e0569b8b660fbab41c4db27d7017c2014f5b811618042094f5790b620040be4f5387560eb409686af05f13d0e02293ea906f20dc3cd4f3d87560ebcb414f39808e3cd62d693e69e63011c9f34ef987560ebcabf4eab83a60e4a72fc7ad1e623be47ad8f571cbe3d0c79c8f35052e3aac7a986850cd2307a755c2651e79397e7988f5b2d36397c3d194890b561dfa72fcf351eb63d5c3d6820b03f23aac14c8f3d04c6099472f81011ea61a140758669147d5a6e1d583a907295a562c7936a9e730eac1d68f389eb73be41d583ad2d363d0cb4a8f3986020bec7ad8f392d3b1a941795695ad323aac77c969b1e8606d40fc820103aa0ea4b4a8b96ad375a64b42c3ab03f208041d49684ad2b5a641d581f904023d0cb4a81d5172a0d945b156998b4e5222b4ac3ab06ce0df46084f31ab2e0eb41d595ef1e72010c3d183af075208ec2be85a705023d5c79896952d2f1dfc1ca56958c2a3d6c3d183ab1e861e0417e87692d270cdc68f569184ca1a12b47c08101595a3600f8152ad171d6c3705675808a59d2b44c59f27cd5a1e2ce86dead0b075c1c95683812209fa172c2e5102d5a06384833287eb16cc02883f4acff16cca5454bd89b652f2b3ec4db0b82100ab3dc69d023611dab3ccca5059234d2594c12302a52c965928b230a4a2ca2b3bc5a9097e0f92b3ac5a92b8159ce02293e6ace316a41f2566f8b3e0f92aeec63f2bb959b61d1874111c959aeb358d2106d2345ab35c36f06f635eab34c7c304420b4caad5667acce59a46e3845b154559a622e84571535599e5528dc908b237b2b32cb991a720dd468b448d8b0a100424684ecacc717bc34246a98d5a1aa2188c6ed05be0c423b9c7410ee5598636786d72949597e1178562acbb1e94342489b8446031444d855cacb702ec11381daacb3013c016807528ce0f62b2bc1a50eb21472af6c7b72bd9595606680cf004954cea9983b8aca706243a08344aca31c0c194564f8f6e14942ad564d8de6059c18a564b845a59261989442ac8f4a6cab85645871209bcac1564387120dd462156418a66070ab1fc1610dd6135ab1ec85710c558ee43088ea90130dd4404485d8aba58dc42e88dea6e702449b947118dda1c42b0dd61b1be558e622b8bc6aa5708640c585272a565412b1bc15f0dda0c52b1ac5250a662dcab19c17109d92b9e2928ae6932f1cfc4cb5631843e0602b17c6eb0e2558b60af8161185904ae0af962a824f04ac093820eac571ef4abac21f2ae958a610e837b122d589e1d58199041d58960cc835cac472a9c6f9845b1b95007600d801d0032089c05d86e3019e040ab10c19b0832147ab0fc52f29895876ab981950049586e22b8dcaac3302ec0825617ac2e390c56884591c2d585eb0b845d08b6384ab0bcacd08ae2acab0ac65701ba114ab09caa72c2637caa75c59907b653ac362499582ce2652b09c45d1bdd5846430886eac1f0244b0655d1aba20f6ab06c6090505582e14180950122041aad4c38f2b5154c61129530ac1337bcb03caa708b2372ab02c1992975580e35286dea95b08aca565601844251f43e1882f10da0ee2affc18b0a565202ab2c7472ac957f60b386f303e2216c18954a788fa13a2405c53f02c2529c2ae40e383120e8c10a880b037a038c07588050ffe05e2405c80b100e1ffc3eb80e502f151cea39819f05e157ee2d186daabf3013c12355ab8cae56aaa39c8fb28e60bcaafbc57f291157d63088284abe707040f48178abe31cfc3b955dd859619ea3c9c80110b5106e20d87931b5151ce356851ca72300dc03d4931a90a01ea44dc44310cb226c46c4195832a05240eb47938eb634dc43286dd0f262b4455d86c312620e2ca3f8acd0a5e4e42498ca87126228226cbc2df26dd35d616f834492631d0436187b5027e290430e876f126221441854b5d8a5e087caf64793a5361e4a5a8c1672bb91e4e2b0886528861d6c36e8d3728e61ed45ae82d116a20cac3c98e291b2e35d4361813f05be4b0caf791ee8f271e4c2978dd6abdf0484178550d82e213aaa39ce430f6e57ba5aecc9719023114361852f0e821dc4a86947296a32d745a8852f0f2557be7218d9b1c5a088c3a0852f0d8657b6a82950d0ee157762a183a30de60b7cacec3132b2b21743cd48658ac22192aa4c0c50186339a95ec497099921964328aa6932f1edcaa4493784960afa432cdf3132e510c49b929b10c927aea7082be90cb510c3da8d970e82325c30e8c9705a2) (ReplayFast.packedGroup 6 0x1af42ac94cf0e25422eb1c8bbe95cf2b845738ae2925f573c2ed48fd83e654f2467c05704892096376959c8fef21841a241438ae211e2077c4a50d2604540db882511ee23fc47e88ad0fee233c4808477028605842ca84a50d2604540db8767104a050c29d86c52c561d9c0db8595094a1a4c08a88f711fe23f445687f70fda233c4808477028624bc29d86c501de1544a145087acae108283bc79f0a3141b63a6851880ff01fc3e350698b6a013c1224411810617e4208505f8bf60a4ca51505b8e9e1e0282ac5b52bf140de9f787caa05b1c14b194ffb848a0b5c7e7c83d10393eae48082e90fba0dd43644fa7854a3eea7c5c3b51f0f3aec3894f77ab121f5c4364f718b3a1a8c39386de9de7085cada4eed82361a7423c4ee78b461b8276bc00d05d13b4616582448c4f17ec3134ecb86d2304a762c72b0dbd3aee43b89249d6b52a4479888307ad3abe48088fc90970ba440ac84b10293a963df83b880a708cc0428053001d3a562c386d88fb31f644424e559d8a23fc313428787560eb474d82f30afe0a1ca448ef2850f0eac1d682f30afe3a1414394891d490a1e1d583ad05e20bcc2bf8587075e007c143868d1d6a3a5472a94891d7d39562569489078a00241198ebb1d5e098c13285fb1caa3b9c49485b52a113ad674d8ecb1da23ad477683ab075a57dc1794eb5878a3d4c0048ef92d323b5c75784a11d76098c1328e551dce3ad402789290b6a0a9443d93e904893a5674a85990b2a3b4675f9699209d3a561d583ad1d2a165cb4e8ecb9de65a6487a4ec5910650c274dc3ab075a5a7274ac2dd20a93a161d583ad2bdd39fe2fd88249cf7020c28284129ceb16cc02885db00e6116c1f94e6f8b66398e33385da9cbf01cca5a85da80135b9c72f8e63001239bc773825900523a52737ce5f04b2398c0048e751cbe5a9473780291d8a095c2d98eb51ee223c4a288f870bf617e47654e6f8012395473a86152dce1eb410581f902021a147428e668013398c004802d1eee397a004ce7f1cea1854b738e5f2d4a1eb410581f91cde00242128561206e114c34181092ccd39beb73820b03f204247378fc6801339fc73a8e5f2d4a082c0fc8e9b0012042473d8fa69d37082c0fc81091cf63eaa004ce751cfe398c004820b03f2042473d8fb0801310e4004940327fd39fe12c8e5e9ceb398c72f82591cfe3a6c7688e75005a00a475f4e759cea00c472a4ed19cbe0964b7396a50f5a108ca3086891da23a54b608e549da35b9c72f96a500523b4274dceed00523a6a73fc0032dce397cb528e7f084a10a4853908b21d641b421c93ff1116225420886012d423e2a73fce5f1cfe00b47bbc2572dad39fe72f96e72d4a1eb4105902d2092413c2138455206640dc21c8f770d1219c46e44e639cbe3fec7318e7f1eee5b4c72f82592dce1eb410581f908521a0c853810921d63a6c33880f720b53dde7d084291f9d39fe7318ffb2dce397cb528e7f04b2095c7e38fa71f42399c21280511eee3ec47d588ed08725aaa73fce631ff6397c10581f904b2042473dc7ad2dce18543428e5f04b239bc3348e7b20b617ec2fc96df084a41dc07b8e7e9cdf5b9c8248e6f084a421a73dce5f04ae09643d696e70c2a1a14b52858f0cd2416c834862311f24fec7bb905f01ee39ea834c3af0752334616182cd19a139be3d68e5f2d4a082c20384552dce185434290691d2a4284337843901ee2ac2731d6e71cbe1eb410581f91cc6096408086851cde3a547e390eb1dce03ac82d866f214140463f487cd00e539be3d696e71cbe1a1410581f904b2040412b90111cde17ec2fc8ecb1d0a3d84b5f8faa9d0b19a47424ecb9d5e5afc7654e859cbe096482d80eb01e23a1282dc2572d8e5b6c7ee4e6f9cbe095c7378f991f0f163c72f86690c460a3414c96a11d5d3dde2d98f718b1e5b0a737ce5f04ae0964b5288ff11f21fb49fd8f771cde3e642c7866905323dd472f96a51cf63dc407596bf0152020c82d4f778b1e3ad476286691eeb16cc2ed4e6f91fe1fb472f825701020a4c0548f9904ae09640758e6e9cc73fecb5496e71cbe5a943d6820b03f2096477c8f6102023dac7c38e631ee23abc075842308a63ddc34496a71ee95aa67fd96e71cbe5a9412c96a9209241a474a8fc71dce108cb58828b0102428484396c5087218043f3940b08215aa6b7584231cbe0964b7496a8add75b4c72f56a9841607e408096e71cbe5a94b758e551da33ad476880f72d515bae3d696e70d12397cb5296c12d6201cc3ed87df110e1facb62828b1f4e3ec47d5843911a15ba672f8259041607e408096a52dd6108cb748e5500a23b12b75ce7500a240b2b74c7ad2dce397c34482592d4a5b040288e5f2d4a417c10587ad08a607e42b09666ad83082c3d684531cf6399c7428e7f0ce203c421c8ab0a01b500c2084827904e1fb4b474ffb9cbe09641ea96e71cbe40347fd8e951cce5b041ed887d27f6176c3388e849ff75ba472f83d52dce4034489887d27f622143f2887b110e5a947fd8fa700a223442d980730bb6116c7d84ffbadd6397cb5282571ff55baeb748e5f07aa5b9c806891310fa4fec44287e5075e0ea402885b300e6176c16582d319995ba672f83d52dce403448988850fca5a948348fc700a201cc07b90a0adcf096c72f56e58d4652dab71c59d097e4f9ab70c7270be1)))) (q (q (ReplayFast.packedGroup 6 0x433c2618f270066438424c83d910f622b4a0584b5217a045421d800f2112141421c84790ae21032007d0f3209a0324b6f90cf09863c9c01990e109320f6421d887d114621ec456888503b60fbc0b084b5217a04541e28e530a7a5bbc7c48235087a06b42b783ed07d211e40078509010a204410f821b08c106b621e90f3209a152421396ef1f1208d43d586832dbe032486784b5217a0fbc2618f270066438424c83d91102233443d81db02c204541e28e530a8e14f42a696d309a614e47048213035a031c40844d38a9215346f384571b8910f6879904d0a92109c87785972dde3e242fd82350f561a0cb6f80c9219e12d485e83ef09863c9c01990e109320f6421d84d310fa228c44088cd10f622b408a83c51ca614f42a685072da6205c34c85b70aa210f43cd865f1c1516de2a3853d0a9214dc71d87650cbe1e6a283c4d30ade16dc1f484790a0e1e6c2a8866b08bd10eeb6f80c9219e438425a90bd20d610ec28296c7211110ee2a6854b20d6538c7aa82331102233443d88ad2816076c1f7816121e6413406496df219e130c793803321c212d485e8115078a1264729853d08f215c434c869709b222f445d96c72112103420980c70876022447488110aa2084c29c56d387de5b7c06490cf21c212d485e90f3209a0f14282846f21125bbc2138f8921de17ec2cb881687df43cc82680c92dbe433c2618f27006612d485e811509321eacb809089084e43bc852868307be21ec44388ad08ee15bcb69970707dd5c2648e88e6ae0f151c2a597059bba115c6ef5701a1e6413406496df219e130c793803321c212d485e81150932141423a96c39166560e44083d8a1e75b7c06484bf219d403eacb8f2696a75bbc844443d887a15443cd40ef80ae16ec1f940c9a1e61e842a480c9209a03bc86790e12dbe12cc85e842508524224877877f0a0a1d9c6f548c188ae37d2077c0c9209a43cc46090cf1dd6151c2a581fb0406152427c84b30982438485e8f2703ae06dc07790890a0a2f0a077c5470a9613e42608f27096642f4870806d01dd23162a4854d087214145e840ef805e5bbc2118f8921de0a4c2fd80ee9183032482690cf15ce3a648708eeb041a07ec10184c11e4e075c0db90a5020603b450c48698f9e225420840c9a1e621a424c80c890d321a4807802d04c63a62434d0f30b320f540ed83dd11022404b80886908d61a4c462813116a61b14363813921e6151c87084cd0a4a1d9c4608bda9fd70a4cb4748c5918a2d4e38485470a965b0a462cf2721e621a4349859907ba220448086c516a64382434d70121e616641ee8881120221ec085888503b6394c2a5853d0a9242f41e994691fd621a47938123092e15fcac948c1adb643ba434c6950ff216641e282ff0fba044c36486c70426062c85382e905ce14b4289837502be2304462885710d22044b1b80532b055c06879859907ba220448088850ff221ec08583c503b6394c2a585492e0242f41e994691fd608dc34a90e1219e5c0c79382ff0fba044c3638213035a0b9cb8285330d915c162a3854b0a7a15242a68e311c12059cb1f80c711722012b81c4b72c655c0687090f30b320f74440890108d61a4cb8090ef0b320f7443d88ad0d2611e408a953d1e4d5c062cc83d50f42151c2a585490c2a1d9c3bf8e250d8a567426340c9895a12840648f26adff1244a6080150afe4f9ab7ec54b0a9a4f92b7dc7d311015be622b8e20adef12ecb1956f5808e08ea73fc2931cfd5bce2a3854917c238942938e2aade30064a4f56ef8a92153404c861308415bb635282f6add71a0c84556e9ac3637bab73c019017d5b7e8678ae78a8e152c27c40c9ac6642f2063c0c701921f1a570c9010d89076e0ed90e10a8e152457096c115cd5b6e0fd8203204f54f47e5d69903ad2d6e2d59488964b004c11d41dba1c243cc5928f2703b62d4e3b3953d21dd076e0ed8b251e4e54f487790e10a8e15245708ae703a63bac7e582991605076e8708ae121e6151c2a48ae703f6080c81381db0ed65a648778b03052e3f2a592c1fb21c2151c2a48ae115ce080c09881d721e612ac59282ff1fd65a64a4496d721de16b43b384cd16a52c962a3854916492b8680790e10f4208340fd820316b63c9c570877f2d32098c77581d71f96040474c81b701d627c2570cb5b1e4e43842a3854b03f6080c2a485ab29123bac0eb81b715c62b842918adf0da65b0a56fc5470a922b7ab6bc54b0a9255f2b69d06b2d8f152c2a4854d07fa0ffc2c18019084153961a4839296bf0ca41994b5b8f4254f45abd5970efd2d3ea7286c895cf2b9c5a78b570a662d6a5a7c5270a5a2d7a56fcb4d169e149c56f56c389fe433ab60c5ab2b2e07ec101948903ad5afe39884fead635aac2ad5477822a1a4ca3b5525aa4a0ee2b55d5170cf95aa63a3963b1b2d5496a928872ad4f0a941224ee18246125a764cec91dc15a9632d8638ac67152c2a496329d933b24775569d8242526ab1cc6a3298158ce09184909f571a5408983dd10f62214440810b0ff23eaaabec3d328d13b462ed8ed100e53b26abe859307b621f49fd8ec92b6b151c2a5959d8e1213faabec0331d5254f62d39592a7cb017c1ff4ec98b26152c2a6967f1d92538c9f28eac8eeb1edc3ba54a38a4a2f62a01c759034a0d72875c7b90e7e55f2853c69b0e820ba2850c53f0a5e) (ReplayFast.packedGroup 6 0x8d42c796ef0f5e1eac10682090f4e15242a685850b0e1a8c3528421003251ac7808f0d0b6a16cc79a4f0d878a17ec11a858f11c24feca544f01a07e3bac1e596b68a170a4c11a8409001e163cb7797031e023e04786903f0796076c47b850b1f493c3600784092e063c047c0858f1e1a3c9c3469597218a126c34e943d1fe60cd40644f81801e16d42d995971d313cd67a382bd293d3c9e01883c50bf60a4c11a88e3102e23bc3f5887b2d1e14d4a494f0dab2e43a2780c5fb046a163c78083c51c921a5c85c84a10d265424a494f018bf60a4c11a858f207e3bac780904690071024ada88029e030f2c3b38efb8d2623ba401d6ef10063e0482190cb1c930f142538e7f28a6524a401c00f2dde565c2c790591f2600c41ed82930bf621fca28936b1fb51026b3a84090982436c20484c12dde3e0420484c12dee003c85a8693079617ec14982350b1e401c86582570ece3d3c2da88ee83671b047174001801e3cac02180010b1a164c2c890532b8243e2000c00f03660154b778f8f100600040148e9f215609647e98f59051603c433882a51ff5200e0078f2b10060f6c8298bf18b5a564a55fc01f02a922f6427830a900721f49fd81b30bba56d486a41b38a9615342da85b30365076e2fd9405102e417c34e8693066a3f8c0ed90588bfb149c72245739932149c64945538c6a0e72285d0531ede17ec9b54507824205321f9c54b0a920fca26ac43901dd10f6aea80ac8813011479a43f395722b142368abe836741c4a718f5882cb18241424163844a1f141dc943329bd015604d800f0a9607ec101853d0a9a10f42838f231e2239240eb8f2f0792020c2c88f891e1600c425383dd10f6221443e93e928161f943f793fb1e0e015420985730bfa17fc0b28f0d29c65bf477d8e5d009e3c9c3e394a900ea091c0b1870b0e1a200c0be41659e5e3c8c78584a70b2200c41ee887b2816020c04d81fb0406075c02a84130bfe17f42b9840f0792152c2a4843f0366376c253859100620f7443d83eb02ca1f1a0d9cf2f1e463c2c253854908d613346e8416582ca3c1c253859100620f7443e93fb11022334724854b0a7a152478c83d328d23c0408b81b30dd652a20d9c4d7117a22e440888e70366154c29c40559e0e129c2c8803107ba2204480887b110e0f24724854b0a7a1524282850b1e320f4ca348f01046e1a545f8870b0e1a205c2fe840911d222ec80784d509ae01541f9500f8a8e152c2a68e070a4e2f3a783c54b0a9a16d42d98efb29c63c325f8c6950a8e07ec362875b0ed614942968f0717e259241ce4f899e3e1d9478c8505013608340fd85491e2a3a3478696fd20ce3972746c5490a9a10e46e247658a96152425996fe8a0f10f43b28507201e3a347c496f70f4e1cbc2a490b50a0a37a2746c7650a0e403cb7b9031216a141404d820d03f615242a68dc5209a418cb7e8e8d2136419e08180ed1541413621c909aa0631c2426094c2a01f42047c4c4c115cd3c9e01881b301d2029a401c8030f3511c623883eb0f8d3bae2a5854d0b6a16cc770cf4529c640c2711c54b0a9a3d3ca71906295c300c42c985470a9215bc2da85b31d323b8425384c707ba388c71488810a4a2b82770c0310a961534b19849907ba220448086c50ece3b84a71953d20e13b86a9e8f589d33152c2a68f5f29c641d25a9c54b0a923b823b2c76516a6141a729c5a70c71382e2a3854b09fd2d4e26090ca8ecb2b9c86546998b4a4f9a34bc54b0a9a16d42d984b99ea2538c833443d887a565c25c45698936154657390428a13182431c4507813654f421944d38a8e374a25ccae71e3d10f604d800f03f6080c24c95971e463c440eb8083087a3cac269850909723c2c2c9803107ba21ec44287ef015a06ec2838f068a133c8c04d81fb0406075c78c85050a8e15245b98c8d037658d4783877d1925134eacb8f231e2210f4795800f0a1221ec791809b03f6080c0eb843d1e56003c2a8877d0b4612641cd84d31e3215a478083491dfa16de1458efe8ad3141477688b1112a39ec2b3823b004e011c1ee8f0a8a1314242a8cf07052a3bfa284c09b03f6080c0eb8f111e46141e3be88ad281612641cd84d31e32141473d8eed0c023c041a48efc89a71df42d184990f42152c101854907a651a425c86a306be3c2ca4386090b2600c41ee87090b1618e443e85af0cb64fec2eb443d8a961524269843d1e31134e2fc83c9093239eca05887b29263c2c2d496f487df4dac77f41db8d4a032609082f6801f032480783ef21e641340078eeb00625b7c24c80c921c2433c25a90bd022a134c1ee887b110a502c45687ef08f2076c2b88f891cf62d4a269d6df01920fbc00790cf096a42f408a90f3209a3bac01884990ad25b0c23c43ef87de438225ec5ab07d90fbe1f780c90a96152428290bd087b1a8c24b843b802a460a1f7d0f3209a003c77580312dbe1264064854b0a92153484496ef1f1202041f790bd097a1a8c793849721c206dc00f83d90842221430387ef21de0a4c05643efa11243840078eeb2dde3e2404090f3209a00c4b6f849907b221ec44287ef03b63c9ca9e90ef0b2e0a4c2fd80ad0a5a25020edc00f1dd6020411a90f3209a00c41e280c903b606dc08a968f014e1f1c149806f21de3a642d183ed807208ea0d6c2932d1e57541ef400fa14a43cc82680c92dbe)) (q (ReplayFast.packedGroup 6 0xa1279ac79f0efd3c8e0c58f229e6708640e04f2784461164b274f238432070a786c7bd2c5d3c1e46f887728210b9e34a82e69e03151c2a48de5178614cc6f54eff8f7a087cad7963e9dfb1a8c24b4efb923a1c4a764c6a50db53ab625f8ae69d335c24b174e7b8f7a54aa460cdff1c4e116455c41438ba2050c0ed45518b561b7a0a1cf510aa2050c7af45519d923d344608f450b261a4c2a885d11d320f7443d88ad1df611e473d8f490a0a3d4273dc5511c4623047a285d11d32164c1ee887b078e2d5c2a4854d2dde3ccc11a83ef102e3d642f985a71cf5050e2a88e2311823d142e88e990b260f7443d88ad28163b247a68efb02863d2428284790ae2103421c8f4a828715447648f4d118217447a28e990b260f7443d940b115a22143f7814310fe514443e93fb16ae109c3d78f4b1eb217cc2be85870cce187c2eb875b0e121b6a0a1cefb0a92153475681b71dfa168c0a18f490c0e39ee5928420828714140a18e7a9dfb3ab47ac84332dde3fac79948c19d923d347a881311c4607ec10185d11e9623047a484251d5a075c0db87ab0a8e153421196eb17893b262a88f4f0ba21d947a285931d321d947a2854b0a920f4ca348f3b0a8e3bf425a8f5f05fe1a547644efd8eca3d142a5854907a651a479d854709ee58e4a6087091ebe1a3417f94ec9df7152c2a4811502263d34abe8f3a9d3300cc0ed4e7d8da61cba2a8ce7d0ba2154474c8efb095a095c7af4efb84ae3d1274cc4991df63a648214efb893212b474c90da8aa3154424c96391e9a095c80145519cfa126425185509d8b16ac7624eeb8956436a772c4991e613b8624f90b49d33151c2a587a70e6213ea73ec4991e71388e7118e61808e4fd272ec0ed014d388e2a58e99078a39f424c8e611cba24a443e93fb0a8e388c77084fe9d935674a764e7d8ba2076c7648f391cfa3a62764cf391d32388c1e28e611cba24a443e93fb16ae151c2a58ec909f53b865ab8ec98e1252a274cc54b0a9a3b8273ec4ad09463a64b1c8e7c9d6700cc1ee887b0216044c17396372995383e369839c96af2d5c2d985b50b5e095c7078f469d5304c40ed4e8d90fe514430f4b578b6a16cc5ab4e7d8a9615347a694e320c13986b7e82591e8d39762a5854d1cfa538c7304e0f8a9615341fe4b578a9615347fe94e31e7d2d4e9f487da95c31d6c344863893df024414148458e56211247fcdfb0a5e383a460c5051d19211626194c290073b2476147af8a92153404984208d8b578c2ed43f390f60f5a1f7c2350b1e5ad20edc7a103b60fbc5ab83ef03b600041f987af108a230402181fb2306200c1e086c491831eac3d0820d0406074ca448257057e0e741cd857d0afe0caca4d8d7f003e552a422cee51de21d9cacb8ef6900743e4874876d20551ebeacb87af03f63bdc87c90e90eda40ac0e9944307391ebe0fd94430d8b1ebc3b3876b1de21b1481447af9dca43943b490230d8b074c1ce46978242557cac943f387de076c00083f28b6f05f42b9d51b07690fce3d58685001e0fcc7cd85730cd2404a2b9d00b03f6510c3d5820d0a8e152464e8e411c8a36fc2fe8523200e0b0471797030982341c2db96ef05790fce02191830f56083412b9593057e16342be857f0b5a098c5a983f321ca3f0c8748f51208e3a4c85c8669009e128464e8d0705865b721f9c20d0f560afc2a3854907e643e47ed86690ae61a5c2fe43f3841a1eac15f85470a921b141f987af0ae617f43348671215517f62fe8bf68f5f3f4c7d28f371f720f1425383d7046616d4349887b10fa205c9fd86190bb51b1610687ab057e1a5c75c8fd31f4a3cdc7dc81d3016a0f142da86931f3e0a0ca5c8f628d2f15242a685730b6e5bbc21080931de23acc334828d193916de0fd84330aea074c05d86690782327456982cd1b7d15d68478505218115ce6498e41058a33f21f7cf2303b63cac1f78f2f0ece1e843bf80011d5215cc2ba85270b6e02ec795800f0f5608340fd8eff0d0a19a464e8ad3059a0b0c6df8d072886095c15f45b79e56003c3d58eff0d0a19a45fb45759e56003c3d585491dfe1a143348e408ae73cac00787ab0a8e3bfc34286691c890fce2a385490ae62dea1f7c00116b63aa20edc0012a7a5a64754405591823862000c00f00aa5bbc00084232a7a076a056c28f037602b20edcefd1e2a3c2c2c9803107b622143f785b72d8a03c477f400183b63c7c02a96ef1dfa00040078f2307de0fcc7978e491cfe3c2c47f85ad07ca1fb478a87c91cb90fce007800103b60154b778efd1e3e0fbc791809b0f5608340fd96391e3215d478596710d063c5472e81030cce03b41f945758b5617ec1498f070b1e15d21f7cf230bf60a4c783858f09321a5c79784b5097e3c6478583cb292621fca2883ee8d2f17ec14982351c921d9c78584b31e320f2c77d457580623c9c4a0868d2d15076e00081db00a91026ae794a883b7102400796ef1006076c7b780310b1e152c2a683db10fa4fecae8967f0b6a3dcca718f328a171d9c36241db90061024007858f046a142c2ba856f0d1a2d4c34b903f03b6211234bc56f0b1e00c4ae8450b8a16200c204800f0b1e1e843d387af0efe1cbc4f78eeb15c21a5a775cf27219527be2fd8293046a163c775904720b21d9c4f788ee8f5f17ec11a858f0f5e2d4c7808f0d0b6a16cc71147af8bf6) (q (ReplayFast.packedGroup 6 0x4a8e0d28520a4b75424a184c7388b231ca6dfc79f0f0215fc2be858d0b5a168412b826325460a6414b828d23664e549c1926722964a64016804f01223cdcaaf938f24b636fc1669466a4b70a5c92d546780e64f26a338912a71f0a5c3379386a5471e7c3c08263271e4a8c337866d27921da461082fd2b0e0cc4a3f83c10656327c5818c99042230dc0af958f20cd4f26336866f271e098c9e49587066251fc1e0832b193e32641088c370e2257f6a67855cab0f308462c82c905a60de4b008a432b6a2dea9e4c5a1271e1db49e4538f8b424e3c6345561821a05329c7d39524b71d9c9c74319809216ac18c85a126f50c66024831924b5557e3cf83c129ce0cac0f9822d017e55841ad526581a20ae25cbc0eb14552a6635f8c1286331e7c3c085a104724f2c18c82950512557c8e192ab059e0b4454c83c129ce08b43144a99972e34a454c838301762ef25cbc389070a2e5c05d8a5e86331684131915b0472095c2bf87ad0f3e1eac95192652b8257f416482d32c02590415a95871842290c1bc830105fa2dec91d933f0332089c6bf8319041d561e1bd83811456561c05d8b62ac830d740ff82b8ac032fe41bd8c0ca4cb0f04a73822d24ca18a48e180eb148628341c38a2aa4cb07dc0f992730f3e0ae4955835d054a49945fe836f181957f662c8c1306020bf435f923b267e315c1978d7eabc70dec60f48d991b2573e4848674a4b716849c94049ab9e0124af185ad051a0a5c14c86690afa16349a2919d251a024414182a30566502492d55e38b56578a604c2c71811578e33485d10f3e1e943c08731193a326c95186692bab307c35f9352ab9f16acae780490f3e1e041df93512abe0b3c69095d1870a36aaae7c0490b561e7c3c083bf26a2571660a8c4906f631a2ae0d265188f57041bd8363188d570661c836f18b156d60689589844e0422ac3c1df01a2304c0808381044e2d8aa0bc12505e949966108c1106d20dd460994e716c5498601691bb809e41a473acb5300e501268dd94170afa16342d6825704c608e4ad78299052e0a34ac480490b6a39d48a39295292602444769587050539d6338857d0b1a3b44a04911d054627ba024c6710b0215f42c6857b0f4a497c88c924101ee42f401680911e6e21ec442887d0506221c3f2884127f60a8c32b8e7500e60b642f0926100920ec43848405004a0ccc93284e105d60ca2ad7c67118c9505e3389416ab4f017c20054098b6a5022a0bc58d0f3e16b42d582630f02505caaf92a2a813176c47688f327d2220ca0483daab3b042c174558d8d2a044c1745589a35e45d47689102ab0f0a8cab4d3e920d1557eaaf838506fe0e245d194e71a4d557e6ad838306ee2fdca738dbea82f4e14a0b8ed122995576018955b925e0f6a951c79f0b561e049514ed18b6a3b42aa5d0bd0fb241a2a95c66918c953b62da85daa52f089c080526f82260b9a8ddc57d2a9649bc14b92972376556c15989eea54732749518c1f06f60e1c62a929b16ed49beaa594ed04ae556c3348c9d0ed249ba9cec9190e2549be2d685ab04c64e749379157217a16d4a9552a3993a310c951836929ce3152aadc58d24da16d42d6826327364554768c02d217a013c43d888510fa4fa43f293fb1da1552e2c693890b5a095c131938124c645242da89132a57573ca4951bbaa560a5c14a91baaa5746c414c9388aa530064141550d812e0a0aa79c2b3050153b63cf85ab0f014a8e5bb964319394a5e94b829705124a8a94bd389051a4a5aa65c5932ba1530e27a8562a983150cafe4905843e2412405c21f101524de06c8936a97b0b2cac654b985a2569aa54c2212ab525062cb8940815b0204056450b8b2a142a731c58f1cc5527e01883daa1431ecc85054938b1e5aea4cbc525132d226e22c889aa90f0864b204b5d8f6e2d72a35c2212ab9403e2de900e9ebf08647af4f238a4e3c8aa34c59329e522461d58890a7eb00c41ee4e6f8b1e39ba40cc58f10314f7e1d396aea6d70b4cb0051b9871255a28a8c2232a51156629f8558a1131ef4a0d4fd3852642220b6c16d1fa5441e1ba9652a1f312dca5e50f3842e5622877c2192b0d43a61e2949292530f1449450e1845a158243cc7c510f1436e27a95009eab15249ef414382863d5286ac1f303fe041a867c39d03320d7a865c01729a142f62c98912a14b16b4a445089810217ec13a50818b320f7283ad57104fd0556a0a8154a0e31c14a86506b8b7a16fc3d850678dda0c4a831c5a104d52196048808d0579156e2ad88650889418623e9042a09b379455084591b89410e0cd851ca0531d44814503180ce0ffa815c1fd03ea075a814c19b2047122428e448d803605ac246460b8c161082807c6030b36162a7f9c5c508013fae031820e9fa7093c1934f9f9f3e03b407b918e9f3f441c07891309f37454407591b89f27089c067820e9f1f0b441698c489f1316d41224f819456305c22c8c1c9ee71534069820e9edf08740be4f63879e1734a2b4f5f8a4e54127acc217044208744f84e37919622c259ac53f0a8638da58fcf59163e348c09c8b34963f050409d8b1e9eb32b6c5cb813f176d3d4610d821f15990c1e16f83069e9f5a643454f4d8c9e162a7a5c4171e9315840f981f70a3e3d1e3cf940e9e8b08643e295c4925b1f144964f3f818a116c31e84449e7708c42b14f378122) (ReplayFast.packedGroup 6 0x28ca411c82318ad20f603494b290470b24605466d845e15f42bd944b2aa109ce9f785f711c104d61a780972ae103960728c6481e70874ac840e5953224842d080e50cde4d92072c9211532012493996bb04c61684072866f22a5039657983bb06620cac76883b1047219b433785a10b5615fc2c680e5026a03cc139833dad8e28ca139c5a10b5616b415191bf278a4e9c07586c121d20b5441e887e81e70d8419e89231232246c46d880110a6213c139830b0d821afc41180f3042628341c88a42904715740be816102be30b461884ef185509ce0ba813904e603ac5168a0d1046419a139c131238a466435f82ff05e6419c1c68c36826b16842bf863b28025c0c4a381350afa27bc33685a10b560cf449189191002214c13982cb145a057ca0d906702fa0a9417f92ac84e709cc51441358b42251c31d82a30cae04d24a3c0f302ee084c51691f3141a208e16f838b145d04d61d8866d0cde0cf44918801113a09cc4a48947145a0b5451a815f283620e40be804f27d200ac09a8245018e16ec2224273867a248c400891900de01c461388530b4216ac2be858d074a1bb40af941b02fa419c119813f026a0bfc16f882321e20f141ee88e510f617dca0287c704e601f495680bf07160a1219ec7170dda309a072c66d0c7625ec4bc8a2b181e5b0c07280f30cae305c2a2815f0dda0e9438b941b12462464400889d03e2214c472817d1e7e044483385f70d3616ec19e884aa4e7248454c82630cde16848a99275009216ac4908a9904c608e49398709020a16042be857b0f3e1eacac3865901a64cfa93ac0490b56248454c825704c608e4939870924ea19b433785ad2baa4fb2b45c0910571575638483610f4a0cccaea821d076a21c43ff88512d165b1418182dd065205640be56c5826204fc2679700ad170ed4438891d05a6564438c8717147a1b04375970109de28e2aeacf8f146149d63d2970718260b24a728bf8a4e708e413182570cda19bc2d085ab06c249cc60a95d524ea2bcab20c227103957563d28c570592302ca72d58729c949d613182570b4216ac1b087a50e5e0cbcaea821d076a564443887ff10ae590493a817cac8305840af8c2d09e630c293ac5ab0b421e94397813f24ea0bfcb2084f509e630ac4ca8c78ac8330c463e899509e2321a93ac0df0b4216ac2c688232d1649d2aeacc2502be590440e8211044e08bc5b48c532b9f04e4a95d4f90ab949ce3d294172e0e1cbc197927327db2bc416989f2a4e73e3c5188a2d043a56441da815f147a21c427a87ff146e04fc0be5199a38a45ac17f9198a2b705f40f481bc953354ac490c5a100922a649bd8c651242037c2d0826322b6095c939804f27da16349c755878b021e7c3d580d1267f1dfcaea49218b42098c8ad825724e6013c11c85ab27964fb41b0857f0b1a1e7c49091c301d628ac99f833114821afc3bf8a42a67f4f2c518933f282e1b04b6e533f8f860cbc51689f302be08741da88710ffe3dbc25696dc92434f2c31d958707760cc4195940124763b443dd9703267e0bfc51596c501ee573c490570385e60bd41c58dbead8b02bc6074ed1ad8a34dc32b8ed0ab0f4f2c3cf9703282e561cb83ca2b05a6304ab81d6430cae4f2c3d2872f280248ec256970109ea599c9dc5701946e0b4c626481d903a5bfe102810095332a6463256f781a61962b69d4df286621e2ac8c7c52b2221e2a5ad4b500e52a6654c96d2adeb08b4a2156eb8b6a532ab6fc051271d5b4e3389366a82f315c1698a40856f0acc3cf87ab0f4a0e541ce819903a2505c15b54b18e8e52c2b63c2cb18015b16ab18a409da30ec41b08a41160230d463a8ed102be15141c8838d16f20c6462256c397f20b2c5154ed18836327a54cc04915320cc41dd83b11da25aee1dd82632d6b15f42bd944f2aa3554432c56759832320c35f8c809da3098c12b83610b563cd47688c6908361afc60a540183a650026dfc01f017d2a660248a991b7d539693280d102020ccc0fa822729ca0ca2ac3c6bf2b0d36fe13182570b5615f42bd879f1b7e5ad432c80d32ce95ad63cf80d12ceb040499bc2272ce136fe2d68dbf2c852a66024823904ae16ac99b8a992cea5abe60082c918915a2e02796dcabab0e541ce80b12ba959d62c0857d0f3e1eac93280d11e6e0244aea96718efe0e72aeac1d12c4e05a41994a9984c6095c2d583612baa1d6c1ce81d11da22a6451586bf14812a661698a9908353b462d585ad0b1a4ed493b8ed122b94cde02485ab0afa15ec3cf832f266e1964b2196538efe15fc2be87ad0f3e0e541ce819903a23dcc0588283282f505c1af5643ac860b2c1648a30ac872ffc1698a28ac833cd4b00c0bb073957563cf95878efe31641698a42a66f16b412b82631b7f0a8c338939b24da45547c79260863304e4071404980920c646df9337052e561a99bc049063236fc99b558f82e24df61248326a66f1e7c3d285ab0b421e043989337193a326cac785ab2ba94cde2d585a1077e16043cf95872c02316416482d3184257049be8c0d14860de418082fd16f6481499b962502420acc13d86e320c558062d585a12b0e563e3b4937cab0f16849a74dbf8b5636faaafc13f16dd20762be857b0f5a23f40808f7301a219623f5c7eb1039519e3958500815f1bb438b40ab815e000c05553958dda56529c7c02d28cd))))) (q (q (q (ReplayFast.packedGroup 6 0x1472ba8c2271ee558eeb1d8342ae9f14cc1c096d2ae9b05ac24a574b98c65d2622b96af0cae316aba3c15f2ae924ee0f4893aae8b057c83347cb80e61f343e554b78a3e14640cf94b6ae871ef442e550f82be04e4a875741aa363dbab9fc6eb09b1217610f885cae7b1f042ae573b82be05f2a87c2132a1e05f2a2cd4590d915ce63608712ae6f303c1bc8b64ae6b314c578821f2e6901262d38048ae6b2bc46298c251896315c3e0845710b95cce5259643147e30266048c54ae6359c4b97d6af18c95cb65788ae905922bfab95c2cf16655ca602894b51ee95c9e16784572e22195c6cf48d98f8223642ae56f18aba235c469885711321114b788c748feb1fd40be4573843a04e41bc857302fd5c96094820eae47115c09553798eda1da49bc57218a0211f427f571f98a60b24603571d9892318cb25832b15e6319c60a9587184d5c6e3de8181284a1c4ab86c8ed27d2233ab81c171064d5bdea028fd2ade358dc61456b581ee28cab0bcc4b05a628d2af9c2df145d1f3e4c38c5b1466305461387cf18d151ee1df944304520e6aa2ecc5b08b628ca99bd435266d233e2dd88cea66f24846325173984a0b4c516434b82520d2a6d7cb5320d12f5e1c08916917f22fc43741e183162f5caf84179827205e20e3d6c70a3d07160e281e1038d060e277950082ff060c0f1817e95330504a6b4931842a14cc87781cd11ae235407587ff28b657ca461c1e903810ade495876e8473215c83341cd8a6643bca2e81c681cb100406c82b8809301240728239056e0734b7a83c30b5a16ac2d0825911865c0c2be97172de22a64b8c87a50e62163415186572c2e24c4b8680f12352467ca0491729263350c53584591aad230eb7a88c2839b0adc11c80e500920734498488f8b76015c4478244926316ac4988daf0afa15eca3d96f69b5f1e7c99b4a998506026421749318b4216ac12c8039149604d43d687ab2e2e5bc449887a50e625c64b5a8a4b0cae2a646d7970d2c2d5bc68d1829926cd073615b8239039a0122b29c2cf05a22a320e6c0350b0215f42bd85ab0b420964461807701fa03fcb7886592ca607340478393033a1b8ab29c5810af61eb43d5820f2ca605c40b484030126113ab29c79f2ca55bc607e80ff006a1e9439885810f5a1eac09a9265041e02449f0857729e7158427f481da7d23e2215bc23901ca012415b881d288607d483194f32e05341668282c315a153ce2be857b0f5a1e9415996f129e52076831857d0af61eb43d2971d103a07d411383932e365c0cb78c3492de20a0ab8eca4b2e370accb81d70323560a2c9485719a35a0a649bf570385320a348bd42b78472039402482b70b42418cb7a9443045207cc1e1809b06c215fc2be879f0f4a16ac01f8731233202fc049851f1e6a0e6c1af9703049219b416882c514a6283c5288e7b14ad2a5650789f50272291215bc23901ca0adc0244a4b952a0b3c16882c514950ade2d59063056e0924b3842b7ace250d43cf877f056d5c5e9ed93670cd24d9211cc26304715bdeb7b8106aadb0874ab6570180ae3e22ac8cd0705862b4aa1ad7012b21466679b838b0c51230ea1a8035233250d43d687ab006a230c4984197832e06841cd5715ac8234d2b89ccd719b62c346529587196559c6b389711859e0b14666570f834a0d7ab86c79f0d821afc55c952f15a55c2e4278854ad170354b4554078b6a41a4a0385da9b5f0b346d784591b795c261da8ebb0e2d5c1e027938eae030b441678a8aadcf087ca0d41b38d7e06caa0dc6ed21412a661158a988473506cadb8238826b07fc09a82b88837106c72347cf874a057c37680898d7e1ecc062854504361c4c4918919100222740f8966d11ca05f40c084430222022439f8139027a01bc0c9c1930f9d5b1e0d2819b07355b1650382c316315aee53582c3195d19b655282c319b10d2e1a582f68473506c11c80e50cda5642b5acd27059a29aab20d5871ad1506e02480e504725904a0d83bb2d69506e02480e50b5608e4a0d9640ace3369c1608cd8abab29dcac3c21f2b0d33461618d05197a32bc58c95d519fd2a566688a9505822952b20d59106560cc455282c319b2195cb338df31bda35a45a18d352bab088cac3c6ed02be1ef4ac35591954a0b346d355878aba235ca3ac7ff10ae2474a3a55518e822d42a72ca5b13ee29a469b815f0dda04ac3e0821f0aba235c3ff8857123a05f4b1b8717237700ac8dd5475a0ce05f417f8712a44b19a49cd515da44e489211cc04901ca095ca3a823907765ad416282d122b94fbe16f9066a2bb16842d585ad14c21e7c553915d0efe2aa28aec61d0d7e4fbc8ae927724c24ed211cd4750092039416282d1059e2a2c666823904ae16ac3d294e4a8eb16ac198804901ca0b3c1688a8b28371e7ca0d9670a44f19c4337923aa44b489c3349224a837089c05d881ca80304fc360830aa7df187435f93caa78b057c31d93a7030205fcb188213027e32545bb8c7f07220e2ca808c9d188613bc3d9874116a232229d3c6ed0ff62004429892306260b7c621838d193a1ecc35f8712a67f1ecc956c6ed02be51d293ac7bd043e1572939c0112dcd47163ec9468a37f22744915199839a02fa8a9c03d28013f3eb368918911f208444787d09da309147e782d495333cd41ce42b78afe0e7415b9640928f0894ac849219f1e) (ReplayFast.packedGroup 6 0x319c0af885d02561bb4bcc952b009e235c015891d00e61c5c40e87da8bff057cbac885d237602ba16ac7c105aa3094b9a88392eb255a40574441843e1f0429f94172c2e45cc376972308ae0e940af973d10ba54ac46b88d30466223c027802b123a22644728f3f088201cc05787130d2217fc4a487db0baa174c40b475f843e1f041f486510caa195c024863b0f4a0924624898918b65d247c78c67074203cc2c597990d1a235c48e958f0ebe317aac7c17106520bb460a836318755396346875fafd61d7a768d489020914461e986af0b150fae5208a2d2b0e28aa1f4c6572fde0fa463187c115e6592c519964906620efc1b0822916d6241460a43e998c6563c32b97ef11ba0ec4151863b0a7e1f04a728c8b160231d461a8161043e0e94379855d11ae234c45c885711ca135c26c846b07d60fa42888ed12c99144629f879f0c76031444d87d7080e14440c28521192153963e0958f0cae5fbc46e83b10ca2195415180490c76539406f82d5107220fc9f487e32de22bd457697ed15f22bacbec86b30d7e1c6458188d728f25cf410c8ad6ade3087cb1695752a5600ac039804b00a2013cb7854e58f82563c32b97ef11ba0a8c0b3971d29c9059e29f879f0c762bd457689f315f20e940b386ed044603142ae889b11ae234c20388b911ca1f5c26b8511030a11acbbcc52115f55c76ac786572fde087c3e0855d11ae247446e86510caa0a8c024971d0dda2174ac38713111e25f435987190b155c763e0821f2c5a54ac2ae88d7123a30b460786eb2c5e1c5c18086692ef123761958beb04922372ac7c6572fde194432a80490f4a563cb8e964b2c9208440fa82292fee318c3e097f2afef1004bfac01104755fce29f84ed07a6157462d8af3184e28cc5b588d30b160e940af80c509121f5c0c58c60ae3b319c32b97ef0e125c72bf7cc6308ae316ab8ecc632fde1e94ac783b10cae0a8c579971d29cb1eec10f855d11a62264a7257f190ba573609595cd015d5396bf89587182e3cfca7257f1945a3cfc61457ef98c61344151888f0f761e94ac78af310ba309ab8ed71d2de95fb64b2858aafcb26642c5558f8656563a3f0c98b0b151c6637981670f3e1e9445c88570e311f4e36787828ebf5e6446b891d11a614fc0b086eb2fca58bca95871711ca1f842c8875f06021f4aa7cc21f027653e49df57eb82c23bfcb1784a52a555fa6351872eafcf11fc2804c6d843e1f04338845718ea50a463657e5843e5e6446b88b90ffe1bac0b084d92c5605f41f5802b00e51e2eaaf8aeb15ee050456b471989ae265423582dd0d611c5638c878b0e295f8e64e947916ed252e4a5858aafc35f8416097d6afc333341618a8aafbf29041638c0aafbb30041638a32af575eac51e57db858e28aa2aac6bf0f7a1552becc7bd0dda1c4c491891911b62274429855d03ca078c22288cf06293bee46b86c11df55f5e52682cd199958ee16f963aafab214c83357a78dda5e9ab3ac6c12ce915562aa97d391ae235448e89030e261e449e757d188d61482be7c38f0f015d36275974d09c95f3604a8282af9737dc6ec86c11a715f2609c8b792b0e2d92684cd031a1232c4ac38cc09df71bb477d57c782c255b2be1d7c319e25f163618d36af871afc35e8ca8af83247448195d48093012431985a10d15575635f95d4af6f13fcbdb8500af7f0decb6957bd8e7a5eee11f884aaf731afc35e8c18af6f11f481657b58b5a16ac9da57b3843e428435e879116b95ec64fa82c113f9300e62582c718055ebe60682c718b15ea6bd597ad2f5203cc62457ad95d20b1c57857ab98a60b1c60357a986f63122945c26f05be4a2abd3d66d27395e96b668712af470d2414057a1871a290abcfd58714dd5e762a096a8af3732ec16f8cc4af0f04e4bc3577b8f7a5deabccc7bd0ab95e5e319868a861f214c187579599023114298818929aa155abc9c7b318e2310461897918a8a5e3e3a082df104b057c412430f90be0c3c1528342af1b53e42ab489f8a62086c3de978d01d6227abc6c1390f7a24eca95578b82e20ca2bc4c139070e43bc29988d711aa1ffca2d817b03d23ccabc3c38703995e16b459570af075e14bc18ba2af0b04e409d8d4aaf0704fc5ee555faf02557c5b15781827204ec60c51bba37654aa668d77715963344bbfd58718655df637683a50c764a6ca3c8d951c8a0b7c3a087b32b2b5654833577b8706241215bc63b253651e45418acf0e8259b435f82b6aef3087cac3855d145a2354481890516ca4a6ca3c8c23186e1afc3a0876e920b087c2ae88d528b604e4a95890503d203ac0de56a9874a5aa251ac45d14695dde6828c9a95972b2c64a5775858a0b44522577398e628fa51ac45714695dc660e885d181d5dbe5ed9587174d5db6615958718f94fbebb582c3197a4fbc663576b94ee2a149f7c15f27dd57563b787910e251dd6481877499a35aec5658cd12ba95da656282c319f52b2e56582c319fd5d9e51182c317194e9e60f8c9b18662ddc0af93a7042604e40be5765983a1afc64c57638f4a0cc43985761858a0b4452b47cf930a1f3abafc2c505a2291a19ec33d2ebb0b141688a4caeb75d6c16882cb180d5d6e52982c514795d660af87bb025658c433897579002248c05757558f5a1eac6598d670cae034409a8d63041e115c0ac962aa8835104553575383e6)) (q (ReplayFast.packedGroup 6 0x192c0a085310d824efca6b8af511ae062c44d88b515f6101cbe884ae98830544aaf889f8a0248021f5c32b07d6307469b8aeb18322d8c60787bd2b4d0fae195833d07d6326c5208b011902325c5bc8c350c96088c09c853102be31d422c978c87d70cac095879f07d628f46038afd16ea30c410d80c3074e04e4bc0815f0f1e1ecc0be8c990ff6214c3eb9067030a062416e8c41071a0d6a1f5c1510f7a0fac56b8b6f16ca087cba543eb8f7a0fac57b8aed1df64efa1f5d58f0f7a0cf409c96172c9e0facaca82690a0228cc07b911087d75db444f83eaac9f31fcad38c32ac2f30dc64195a782be53e2acac6350d15563e3d9958e867b0cf4579431185be235c469885710be0c441528340ab1f0864b784f0d880240b219ec12b067a5aba4bcc18906da52023c9c18526c10cf63c9964b0679208e3cf86cf0efd1e4ead38c67067a04ac41185850cb6161c32c822d0f2624ae06980bb020d1e4e19e9521067a08b41e0892b071a0d8409588230b0a196c2c386590f3e25e4ac787bb1e1a057caca8b75183a3104109813905be05f43c99066ab2b034cbac806d02113c366188b65181e04e4b808527185e25ee24184170a3125e63dd822d07820d84a72978112f6535461593f9183124ae19e822d0ac218ec095833d045a0f04a72892b0dda057c3dd897916ea3074bb28c2d842604e4bd2492b845a25e46184823825624ac41196171e1a04acaca8c2d2e3d565609597492b0e55a29fcc21f02be1eecac381390ce25d5c0be484980e61f8c4244f0d97f60b24612492b925630b6a90833c93175ee4b3a8c2092570cf411683c106c2585c09580490f3e18ec4c593f928f24a6c36d82f3185a302c64b8c35193e311469b87c1043e057c3a082df16a20c3c64588d31256418464885252be219bcb274c2da53651e4095863b0f76565419e961900da5d646134c23843e1574ac388d7186e308c48e86bf20c23c346164c23986e308c61786bf2fdb1d0429295eca7f3319cb0b93f918c55f9601e814cafa7180c31c53f9867a08b41e0812b0c7625ec4bc8c15067a08b41e08361071a30ec0c48c272eb2543c03693f892f325ec3dd836107360cd44bc8c3718425d644ca806d08ae04240698c7692f72d945b197592b0e01b422b810901a62db24bcc21f0a7e1eecb788533181e2fe44bc897b2a0a5c041d2815f0dda235c469813310ae2474472831506261c5c39d873d047e1754425498b867a08b41e083612c2e04ac024863b131651e494d86d905e65f4cbeccc971902327c6228d370d861d045ae57d38f765e9cacacc07188230c460e8c992eca0e9c16f874102be1bb47f89594af4f087cbd38c83186e5d2c61057a78a7e5ee4bd98c2b2f4e30f24c5c33d045a0f041b0898b192e32045bc87c10a6247ce09d970093171eec19e822d07820d84b0b80490dbe557c0a89781043e5cd44c58b6f16ca5d2c5b1498b867a08b41e0838d05e61eec1b0879f29aa262c6158c19187a1dfcbb682df201e19c48f9578198fa2dd461887cf18395d2e0af86ed1dfd5cd6b9a8c8329aa2deab9ac21f2f662dbcb788c18ae47533c38a571d8f3e1e0ab78c3872de15c06109950511ae23543ff945b1187230c0be56f18a661afcb26d7d32a09585eac795a6ab9f3fcc81655a782565abaacec5bd0be1563ea72833caad3304c1648bf8a9cb0cacb7a54d5843e5e04a7c8531277e07a4a6a54dfa87228ea7a6c6531e9951761768324867b04ac19e43e989de0fa2636c7a518d9505e447844492431ecc35e87128633248c48c889d10a611144478314825704ac3268c64825704aca90812b063245cc490523586f648ce1c38b68a37748d43349232a2e708c4b2450a78906410a18cc12b2a420c623e7c15f0dda084c77f43198256195c31d892118b65174a208a3311ba51fc2a28af3184e0d840af8c150f9e51e41c68b6b063230ea40ec21d10393e3e48e87190d6658ba4bec97d0b153bfe09f86c12f4907ae3cf863b03d606140c5844315f6101c244852098db13c41f4499582be087cae748b7849211040b895a706521444816481f84920cbcb81412b8256318a40ec13906f216da3afc6f302be1e7c3d287fb0ffe214c45b88710626135cb1482dd08d6326436586b089b3120c358444181a20924a44823b0202004c0fa957105da0ca2095c12b15e50fa623f833989d213940b7840082570fa409580492e96087cb9e88df10ee194432a8c491312251c2c58361182a1e7cb148c690d961e0a16ac3d3079e1392095c21f0f820fa432b875f025658b416a867108ae31b4625961718ea30a403680d1015e04244918925044e236c400887716da537c0be81b910f10b56095875f2c5a0fa410f87c10a7e194432a8657009218ecb9e952b11ae234c42b82d518ae505c6458c352fca0e8416989470de6265434696f1103a239408983392b3a1f6a16ac12b043e5cf446b891d0ebe58b43e083e92aea194432a86570546012431d844101be5bc416a87db0742251c9f484d910ba41a405744d9843e25fc6148c2d29ca162a220c21f2e7a235c48e88571172234c3e0952b0a7e45cc22083a510ba1bb4ac380af20ce3bfcb1797eb09b223942ea970102261a4c40f8901108e429c364481d82620d841b197c9188a089c0cc81d8825713443af821f0f820fa432b82a30c76110406f8c272e92) (q (ReplayFast.packedGroup 6 0x57025bcc50126e92db63cf864716ca089c4c586dd0c922db41b0839503322dcc4b282ed2c160d7a5b9d7b318b92db60f58c470a024e325b2c98b0dba0544aaf8b618a0248da56bcc55193a31fcaf197b293331e7c603401d95e6007463349818f6e04e42999700803b00746314977840a042200ec167045a0f0419e812b009226644c087bd043e0074a3c86350d16174460a8c2716d6057c05781392d990076325822d07820d843d28ad7182a2d8405d801d020e3fcc4bb8195040a0f4c2764b6198d21ef410f96f116d52b5e3de863b15ae5cd24bfc97f29a12b5e94d97a69303264c1b0822d274e065456b4977a53651e43de853f045a25dc2c481958176041408390d5032a075c01b965492ef1924323863b12ca534435f8977130226341d387410dd63a6257dc205020d263e1e983d10a32263a57cc6b31e692bd63cf847d205a14642e2841728912b5e3de8c7f2f665354bf14999a9ca059a4b2c99b0b1524c6bf384ea82cf059c5194905ac521afc7c344af843e5e64a678904861f0de451541678256059c4b28999095e5eac10f833d009218ec604864b1806031422c979911ae234c48e8899088a0c3c4988905058e3092187c12b061e2666bd689f292cb5f7c62b44af9466059c25783329263087cbcc88d70f7a25dc5fd94d110ba3e3c447489f989a569c61244af82560c3eb6a812b2f560cf4604864b18061164024830f038a12bc498836101e6260c44f94d12f5e208e31a8822926304ac19e8c090c96300c22c804903d624c4163894706c62ff2498c4af02560cf460480490f3e260ca68889f0fa65eba44fc12b067a30243258c0308b25ea2257c12b067a30243258c0308b2012444f84af06c207aa257c12b067a302432587bd043e1e7c31d979911ae234c45a891d1132227c49882c701863134625813f0d825fac44d8445189e101c1f3902d2a8611ac61f84ae92632ff41b18bfe913f087cbcc88d710a203cca008c4c83d7191c3cf81992c4a0d6c14182ed03d50c3e095833d1812192c3de8cd1038f0de462441c596d20b1c5b04167867a04ac02487a5038a059c6058c9b133229045808c970186191c325864929a2088c63a8459061e510c1df81f504520d845bc81c718ea0e9c0b6832505ba14441768c4503123c34645816110164f7c3c4886706890c3e19e8c9b0c9631d464b8b010256302c3cf863b065630d469b815f038e51e4a73929b193e0d8462287b70e820b7c5a8830f1916234c8308f271921071e5808c3502be34dc64b833d1936192c63a84590a7e088c323812b2f922de41888c45038e0d841c68931193d071e1e081f3038d0c461b680e2838f2de469b8b01192e5f2461a815f0f3e0d6c1ae88fb050602642908c910a4e5e320b3cc63038a059c0e38aeb038a059c0e38a2b038a059c0e3833d077e510c1088c1f0c9607d40f9804906223e0444f94cf2f310c46324864b0c8e0d843d2832505ba144418887bd0f3e18ec60b8f811822226cbcc840711a6148442f936f183524163de97f0913f1ef47c08c0f2b9a5dc2188c2ed12f9071e44f89f3067a2bfc3258af508b204ac57480c30c92191ca21822915ae0efc1b081f503e608443de853f00921e7c31d87a5113615740e3840711a62c0c1c68aef03120c4457683252bce14443a39778913f0efc1b09443045207cc10887bd067a01244b286470c922414506894b0272227cb804905867a510c10881f304520efc1b089650c92192c32381f50f7a01243cf863b0f4a071c4828cd1071a2db45b3845911365e64ac3840711a62d9442f832505ba14449b7852116e524165bd8c7708b224120e3c3610f7a1e7c31d875b2b1e2db422c889b0aaa101c0e3963492cb1ef451f8b77120a5bc40789773193a39eca9d8c8e913f149ca6f4167838a059c60a94e706c24a6ca3c87bd0a7e1e7c31d889f16062bbc195874115da2d443768af92d52418457d489fa9ce0d8494d94790f7a14fc095879f0c76227c35f832b184625943258b97145228b451783a72f1d2e5e10f80f708b230a40af86ed2e35259619e8a3f186603dc9e24167838a059c5cb8c1483d70084a6841678f7a14fc19e812b00921e7c57f89f315d2259456b864b0446030ca68832b15ea11640b3847f03d6234c8778c41160507ae1d3863b0f4a2264ab581eb07ce1f5c0ac84ec972f0cf45cb8b77141a192c1958b6d07d62d925cbc21f0f7a0cf409c96f1113e0cac6408b9706c24e9c3258a3319a3241422c8c5a9903087ca8288d711aa1ffca2d817f02fa07a40af81bf01d628b25cbc3c103e60cf40958527172e3344647953b2ee531063678c078c6a1dfa5cbc79f2b41227e19e8a43193a0cac3258c3718ee0fae22c9586838b0714a3c94e725360d841f597d916010fae0e282292886539c1b0929b28f20cf4095863b07d632546038afd1932307432583a706565e4a1f5c3eb13e62bdc5818aef044614bc3a08aeb0d8257b21f5c7bd06565e9a0e2c33d07d6510c1df821106c2227c64d8a411602320464b8b790c9614c409d8c7508b2155cbca88d5071a516c69b8c9f038a03acbc4489f87d62e5c57e8c7d16ea04ec0a8889e972f0fac1df8361288607cc6208aeb16c61ef41df83612886084460c853102764efca6b88d711aa07a43ff945b02f62e5c0e24c418f7a0cf43cf863b18822bfc4f98af715ae) (ReplayFast.packedGroup 6 0x744c78a392e4e273416786510caa195c3d28441116e01b4b1581611b45273616789cd294928e64c7854f054608b4b7a83c111ba513c036825d2eb25d52506d48903bd266e3d687ab00da0974b1581352a9d263e326801d131e50d24c8c03f0c51263e32b864d131e23742a796672e29263e32b864d0a9e599c00e82d111ba5e7c530498d931a0a5c1449290931b4a341469350930731448be45ff843e5e6446b891d0f8217fa4bfd4f903d225fa44fc8d51206235c48e8385113d25fe09d94d6913f1874aea475f843e1ef418c837710e221e238cca770272059c53b815f0d661afc56994792e3a0e34511976b02723d5a18cc15f0dda51d20f1c92311b615740f281e306310fa644c9416867314c4b80412b843e1edc297950511ae21441c2813f0d860c2a00ec01d067226444c18c630092007444f83390bde192432387a50256263c398412b95e604ac44f86490c96007419c8049131a0cbc4bf8c6d18921b343cf8c27182a317c38c887110f258a41b0935d18d10ce6024812b003a227c2f787a507d226443af873512fe548427c85ef06711d7e57985ef131a0cbc4bf833918ba54843af499386f257fa3afd62d18a630746188c87043a04fc3af817c867319243258c630f4a13ccbf4833887d30124095801d113e263462e8c490bde305434583e90c6a31a24bfc6490c8e25fa4c8c0490256007444f81c5131b17bc324864b0c8e5d8c4c6898f8d9a25fa4c6c331077e1e9439a9649045207d40f9976322e613e44bf87a50d961a8c1cd84ed292a2626a948400930713d4b2f497f9312162a4bec2df15dd25ae44e887492cb085c1bc83b49187088c22c855c87d314bcbdf401d95e6007463341c5afba312200ec01d2a8a071219ec13f02cd07ae2c285870cb1071600e81eb1186548419e812b07d207123e9c7130b221f4a1f4c12b00920fa4bee89831297208ca6843e9825601244bf97dd0f66084c324864b0f4a260c60994d102721afcb6783e9189d07160e28a0c918700740f5812b11860714a908a0c91870074a9081eb12960ccc109955f02a2007419e86490c8e04ac024898b18921efc4b2896b0d820de44618b6502ce47d429586a30726595c617496bafb62fe24b2c6df12fa1b045b2494b8426557c0a881eb12ca007419e812b00921eb43cf87ab0f4a54844a5898d0f7e2d8c8fa83b5072621c43ff817d02b20584192832712d60bb4a63498d8f4a00740f5896502a20124095833d2a42252c4c58983182653443608b650d4a0c940fa85609297084caaf833d0c92191c09580490f3e262c4c687bf16c60ed443888750ffe20340be817f03d205840e081bd0a5603ac51d894b1472122431a965707261e124c6c0491306304c51894d10d8226341c9856105da1e940fa8257065126363cf812b0c8e01244c194d1131e192c625854517fe2de490b828118721a8c8e98311054a05848e58c4f049e573a4b2c01d03d60cf43248647025601243cf89649317313460282c7146d25febd78a4292cb0e740a8955f0dba262c90b92092b820ccc5bc897d246a259219ec33d02563024a908a3e918708741bc881d076a07a443a880d2901203e09d821d070214d448b887110ea1ffc40688c28fa71bb40af83a70f66084c42987d711ca58dc83381872f7913160e0880f279d07aeadb801c82cf057c37697a4803b2bcc633801d02ce0cf402481eb0fa63254629898d16ea1314629898d12fe2dd24c6c99129a21efc60e8823043a0de41da8875101a04e463e881d0ae657fc0f4816100da32340de8c870912026c47e81568fa7059c0f587d3113e2634262c227017618d44cc843521aa13140eb498d82ce07ac3e9889f12ff02ec31a868b086a59bc082496b87a60f3c816898c913f0cf463247e189123d523e9c7bd03d600740b3833d00921e7c3f0889f1326266c4bf83610fa61924323896a92ff1ef4024887910e224744cc86b30d9e1c4c376897e93371ef410f879f2abe2bd41b0973702be1bb4bd286b30f05264e5bb8c1f182e30ca44fc7bd18aa260c5b494d11046227a3f0c01d0f7a07ac19e812b0092264c4cd87e116c22d8e5b68b6716c60d9c6084b6d86c21924323879f16f225ae4be94d106f225aa5b0c79f16c20e4cad04b6190f221c445c96d316c253441e883cd0c6a10aa5b0c79f0f4a1b3c17686b108d6120c23f963f190a149c5b847e182560cf43de801d009207ac4c9899b0c92191c0b3879f02a2557c57a836116da2de43f086df12fa1b045b04b6d96ce30645b194d918212d9e1bc836316cd2bd6aaf821f10f221c443a87ff10a220340be817f03d201b4082809b037a2dbca008b6293372ddc60f8379103a5b4c0b085270a6232246478af518fd264e3cf8c551306304c5b4864729a204e44c797010a62208c626498f86c20db45bc8c3883d7318c0b38b6d044e07ac00e899b18061e7c4c983952b82263a4c9c33d1326300c323822702561e7c0cc8c23131f5b4c292898f1815308e1b0960b06b9305e0af881c9817089c0ca499b93360652601c227130606524c9c227132606525b6c01d16d92e5e23588b92c7d2db6634821f16da5d3c5b54b7985da2dce1ac950d06b52db63de8c132de22da20f5c01d03d60ccc36e898b16f12d960a8955f24112b5e0d0828283d70cf400e8ad702ce04ac0248b6516da30845b9836103d6)))) (q (q (ReplayFast.packedGroup 6 0x1a3446b813305d208e22aac7bd042604e4b7897011356149ca68875f19f90cf667f8d07130232ba044c84f00aa0074024879f0c7602244d0833d1472192c2aa89a71a062e2c6718cbb29a21ecc94d94e70a8a1bb48538cc5195a0d84b548cf88aab192c2aa8a0d14b115563de821f0f3e15544a68a45141e291ca68838506324a6c85388631492365c52845558f7a14fc325863b159e4a6ca7383610aaa1bb44cf8ca71946230cb3688d2933f057c376821f0d7e561c07b971a8aab192c3cf899f196a3284a688459214e15542928cb8959f2dfc5c283eb16f928e667f8b8d1a0e32f429f821f0f7a4a6c1d286ed198e1d04b5d855b8632239a19ec9a1003a012419e8cd70ab62964ac78a448ab7192c2ad8a0d99d21164684455b8f7a192c109863b2b1e14cc650899d194e5414a688459018a235c7c7885d111e156a4d0c9a1159e2a7c02487a512da53441959443077e07d4a2e839a934326840d380490f4a0caca2183bf03ea0e6c19282ed1347432c11d49a1803a0cf667f8d072b1e5aea044c84f00aa007431d8a39141a2b4432580891342539c1b089a314a6340c65d8cad04361ecc35e833c93471ef44eb49a1941e2e445bf8b8b0446506a044ca4f19da26844d18cf3196e337c1d286ed02be11640448ca895a333fc6838cef2dce32f2506ca0d037e340c0c18cba9473015451c8ad10656510c1df822906c22e44bd98b8a95a32a7c5c34acf971a2a7e1148bea947301540d38a0d027601540a886dd06564824be186c1196128361098ced113f33cc3de96f1195106fe3de81be909f015442797110039213e02a801d058a336c02a884f2a42227c02a884f29ca51e4116801d058a28345c58b7d16fe5d64ac3806d08ae04240698b84941b00741628ca529ca0074162947106c20e345068cbb2f361ff2506d4e5003a0b149fc8cb2913f015400e82c5113e336a4e8c60d0501227e44f80552a42213a44fc65b00aa0074b38884f0f760074162889f1a06539465d8cad0dda057c35f87131232214c189979b253630b45c5489f803a0b14652884f29ca00744e8822d058a227c66089ab27f206545c8489f843e08b41e083610f760074162861d13021afc44f97992a0a19c422b85250e2a246c481876f0e82283494d892b198528365c2839b2a722e224e8c22d07820d843dd82c529ca27444ebc21f2f663304ba58cb093a333cc65b8ca913025d645c389cd80da5862427d75d003906fe10f853112fe04ec9df94f9052a23540f4945b037d106e45d887480ab0154a90841a826b05843758efe80ab04d402a864d1bd91106b668716826b0074167813500aa106ca908da48837007409a864d286904d6024813513a25bd209ac64d083604d45a1441b888204d61d880550c9a04d44278e4328fe08c41b089cd28f2548420d49cd8c9a015409a884f1c860f0ca3f82310cae385c2a2804917ea27344e8d48904c6077a4e6c36107622b4446e8d771a6e106c0af8139071a0c446cd484f909e548402a81351bdd213e00e82d1026a2a9a3fec13902be084c0be87fd0607213c18149219aae057cbbe4135ab6e04d215bc38d1b1104d602a864d026a37b20c1c7b3124104d602a8135056e04d40c188dd00aa4a6ca3c87bb0cae18eca90898f9b0e37c46b38dc707465e420c1c13500aa060c15bd5211a65060e15b8135030601544c7499b827204fc5d3498f845a0f041c683610f7601244c795210cae1e7c31d87a51b0e27446b38dc7294a598437685452d5212346f2498f8f7654844b4cd67178a1f3c6e94921842604ec45bc6bd02cd0ade15b952102691d7e2419656856f015469981830f7601546b38bc51be21bb40af821302721afcbd24183a9ca04d600e82d100aa195c31d813528f24a6c46e82b714c21eec168875f030629bc5548a9f2aa229f23afc2d114de1bb43dd8a9b15522a7445b8a7c826b015446e95b702690c1e0af875f1242285450e90670d8204fc42a884f060d24c61688a6e92431d7c16f8a14916f15147e78920856f539c1b094790f762abc53a8a69159e1514376861d056d1d7e109815f0dda04e477f817d14fe1fec16f97d4826b1eec00e82d114ea29a451082130272057c376817d02ce1fec35986bf10a62b3c189971d071a0b7c541405580aa19345a1813500aa5cac00e413580aa2d1402a864d026a2d0a246c48328e61ac209ac0550cae04d40f1c457167104d602480550ebe25a4a5288dd16561ef411683c106c25bd406887ad0f56283403b807904ba499409a820f03c605cc59e801f1f1e55c4b2388d7071a2b748778b4683c72cac3768b2112d2195c59c87bd0a7e0a8c3cf863b0f4a134424693e103c609ec38982f1165e1acc36096a90d622cec23e8b3e8ebf193402a8b4300aa110600e82d113fd015602a864d1be6015400e82cf088236a22ffc93109d9110602a88dd0f82193432b961b1ad6057c220806d2ae91106220804914191106a208055803a17fc02a84410c9a35a46d3875f1a691106326898f009256743d288b71336098c220499b809219342ff89d7294901562ff898f01a21ef410f864d0ca2195c3d687ab045a5bd41e0944f2a0601b44cd825d24ca04d4b458285041e591c1c68159211658c43ff88d72a0a14cc02a48b7849209ac03c823a8bff007451c9727059e263c06f82a3116e17fc6b048b78092) (q (ReplayFast.packedGroup 6 0x1404954828b291247020cec055109e022401080e30c8e192c32494e50255056602a884f01c6191c3258649025651c41b0801d00921e7c31d929b29ca2f2c19a87bd043e14fc1d397b302b22e745cd8b9312e225bc4b980cb0dda057c2c5868d033a541446b88d310ae247447287d72c6e5d1405787130e7a045c11f859110950676292819d173d0566bd987bd043e14fc1d386bf05de08e4376815f06321c4cb8d882b11ce24640368158847325d45d382390b150bbe35f87bd2c9908e62928ba9033b0694241851c82571ef410f853f003a0b0c024879f0c760674a3d832b0256289c4b18a6d151229ec2c5836b0dda057cb548eff1592429c55e412b8f7a087c29f82c3074e04ac5088a5d14b6298c4a987410dda057ca0d80cb0b1623a453281f1214e0644533412b8f7a087c29f82c3074e0e1409586bf047259343de821f0a7e149418186ed0632239c3a08a7f12ae0bbc540430392aa29c453982efa14e162a11cca1514261d04376855a833b1ef410f853f05860e9c31d929b144e28444a28a1b0b1604ac065816d143a284c376815f0632239c402873f030a50e450f40e38f7a087c29f801d0c76038c11683c106c2067494d94e50472356c4f68d790dda057c77f81951c5d08e6bd98239138206546a54239af66087c35f82ef1abe5fb411c42ef8d7e087c376815f139a5c6a11cc0491ade0cf46b8419d845a0f041b087bd043e14fc1d38bf717461afca728bab0dda057c18c87132e3620ac46b88e7123201b4a8281598ec2214c082963701360a9414f40e3803a0b0c1d3863b2d76288c56982292536510c542832b0e824fbc9ca8a768043069c3de801d01120e9c42780550092038c11696f507820e6c0df82ef0c8e192c11c832b004216240ac8d4d1a8a3454065815f032e1d7c6aa41978a4e062c9b041598f7a069c1cd801d06c2087c299950511ae23543ff885728b6240c1818159030a065c0ce94870dc6026c47e4159843e1e7c0ac83e906bd05663d687ab05060244066820f02020564036818087d30b7447d97452cae343a181c5330f7a39ec14c95f080431e7c325864729a20e9c0108023138626b44d9828305ea14cc0af80cb0f260d7a11cc1a7045a0f041cd83610f7a087c3cf81392de25c0429394e50606534411c875f1bd508e611c8e2486070f4cb2b89e885df069c11683c107360cd41b087bd043e14fc1d3863b05de26fc4de8d5b0a665394a8297011a26235c46981330dda057c42b891d11ca1c4cb1b90670e761cf435d97ba85df069c11683c107360d843de821f0f3e04e4b7897010bfa539472082398346069409ed6572aaa555a071c01d0586213c02a80e30c961ef410f853f003a0b0c024863b037e04f4536895314c6253c4a8853329a2032ca82868d11ae234c48e885f2c8a29740b68a5b0dda1f4c057416d8f4a0cac176944303ea0c9209ec7bd043e0e0c09c96f12e022af44b1852729a22b24a1c81f32d8e0f02071c7bd043e2b4cb7896ba81130224a3c884f00aa0074024813d19fe269c5c58cad0c8e192c324858b070604e4671854501c632ec0af816d14a651c41c6979b20ce0c0c42a416da8f22e2c6568139003a0e0c3cf80a3062233141c683c103e652ec1ae82ef05060244009814d22c9038e02a813d109e33fc3258089195a007402486490c8e1e9407194e514a5038e671854528f22e2c09c8383065605b4a2183bf03ea0e341928cc50a22038c0b08f0d19e904f60449479109e0154024821f0f7a04f45c6896d16fa191c324858b04722dfc376815f1dfe208c5c34239811251e402a813d109e2e343258b850092192432387bd0f3e18ec3d294e528f2283c461889b0656234c2039443077e217c0f981f506c20e341928b8105ba14449b78521171104f62aa86490c8e01544278089027a007402481bf07d251c41b08239133a32a4411858a847306fc3de879f02725c04293823912960faa3f1c2df0ff90fae3de821f196e059c31a8af887d3192432586470f7a0074024863b07d629144ce8ca719421164461858b018a217446b88d31f1e0fa21f5c1bf0c961ef43cf838302725c042938239129632dc52783eb19bd155602a884f011204f43de821f195e32f409c815f02ce05f435987fb2e3a214c1c6906705be331a09ed4e5027908e61e983d10a32269209ec13d0c92192c32387bd003a01243d2832b02da510c1df81f303ea0d841c683250a2208e45228ca71946116406283a303123c344058caa84731ef409c97010a4e055c5288ce108b25dea09ec01d14aa32bc19580a307065deca218e7b08b207ccbb4953b19c9022602a884f011208e42aa864b0c7604f46818b8b19c632b43d9929b0a8a33141d18741129a32ecbcd8824827b01544278089047208b41e0836101be0ec43de894d13ae0b6441f87e319aa227c09e8cdc913f08b444f413d845a037c35f813d107320e40ca413d8f7a087c5bf86ed02be059c389971b027a24640398853009e58da4a6d4e50111227e4ce819516f920e61e883cd017610b22aac22d07820d840248cff171a341c10f929b2f66331c6578cef0e821afcaf6852519f60cf60cd9573047508e6044822d07820d841d8884f00aa0cf4a7281a706c2037c4278055003a01241cd82d91072042c66b833504261ef40df889f0aaa32c44ce8ca10a6653440af95052e02) (ReplayFast.packedGroup 6 0xd8469b812b0e8209bc53c8b5102be0b7c56083432052219c563819127bd05b609a805502b2008400e816705862b5456687b7109e5ddc1c4853302da47cc55d416d803a0b0c566864b2c0e05b20cacd810ee505b600e838900920b0c5668f5112c2534487788d310be5914543875f1a6e2b1cbc38299132d059e02a884f026a0564010977714ae56dc02a864b009226a4a688ce71a021164095971282b300740ac82c305822a2a0acd7d7003904d609a801d00aa0564beb4135803a01540ac81671496012416182c1026a2a4c4ac94d102da551450b416d9046069c32487a50f5a1eac493864b0f3e18d42af8f350f0a158427e86a50d460e4c0f981f506be262427641358092007416082c314962564a688a5f032a285c0b6821f0f7a1b0409f8135151e1f8454885230ab2235c3ff88b5123a05f40bf84b10e2a05742c9938e832b06fc0b6c8231519059e0b38a57059a334a0b3c2c305822a5a0acc84f00aa007431d87a528f20084bbb864b2b6e3d4469b8159171e295c6738d0101460e0c09c95490a8a11640b39443077e07d41c68cc9074606240de880711321f5c222816102be0f9c67b8cbf288a4ff4276416794ae192c67384591a6e51e45c78139009226a4a68832b197e057c071882319e10566010801d05862a9a071c5312f190086adb8020811304e410987b30d7e059a010c01d0c7602241d380210eb651e4071864b02b251c41b0838d02da06545d08d41137626e468d82130a8a032ca72826f031234440af93df0fae219c3fd834702fa1e2409d819c832b05b402a802102b251c41c689d106c2038ca3c8089003a0124a728bc51b0e09bc09c823f0fc627244a5416d80420564a38838d01c651e400e808900920654a728b990c76192c68b826f0f7a087c29f875b074e1e7c3d281bf0312065c68586ed04720a9c4d98d3f29a251cc0b642af8d9e1ac2153c15f0f7a087c29f80cb27be20d41578233135e06720cbcd0d136a26dc1538d3a832b0154010815928e20e344e8836101c651e4044801d009253940ca8baf174a057c16f974510b62004b18806d1da106563de879f037e065409c97010a4e065c137823f104653441e983d10a32271a11fc1510a0247520cbc9c5129635720acc0e30c96191c010801d01120b0c02a8159155e15140658a6928f200741618a2104260e9c09c8383032e0e344e88a8304de062411f832b14ea057c16f81f110ce0d0211fc0492b2647420cbd47914420e0c09c83a70f3e0efc1e0832b03e629d40cb89d1150609bc16f91d32bde4a220cbca7502be084c1ae94bb0506026416e88fb0a425d14561885b031607c20acc0e30c960084a3c875b003a022416180550c7614fc10f87bd02b208fc0cb838d142206fc1814197a8f200741618a11047e1ef410f853f0c961d6c00e82c30c7606fc0cb8303929e25445318a5d14b609bc0c482a782be06720cbc3c103e6192c32383a70f3e0d74a5d8a6314b60a0c04c88fb0196057c290819714cd08fe3259479003a0b0c31d87a5047e0caca2183bf03ea0d84192832714c6284452e82dd047a032c1378189055e24d41a041598f7a038c0109479003a0224161804902b20a9c1b0838d0606284c4a2894b060d0c0e16181bf032a25544a58a70854f0154044802101c605643239479003a0b0c024879f078207cc15389d10606284c4a28a1505be5344137836b25121a943c1430385861e7c0df8383032a255453895b10f050a9e1ae829f964a0a0a0acc6490c8e51e400e82c300921eb43cf87ab0f4a05641b0832b288607cc0fa8325064e144414f8945298e1a944cc429f8f7a1eb43cf87ab0f4a06fc09c97010a4e14744ad8ab51046531a11fc38d02b30cac1df40e3804251e400e80890586213c02a804901c651c41b0838d02b22fbc6ab8d9529ca09bc0c48d7305be5d14b1e834082b351c41c694790eb60e9c3cf863b0f4a14fc10f87bd02b22e8c4df89c1137a34740df94e504de06246a58d130dda057c0ce8d431e9a1b3c11c848d1aa508e629f94b11ebd067637683a701964f7c41a892311d20abc05787130e861d1411f859128b105663de821f0a7e51c41c6836128f218eca7281591ad21bb418c8863032a2ecc13782df2d525d141a08be910b6061445d815708d611f4b1f8be4832b087c3de831911ae5414415815f0dda14fc1d38139032a05f435987fb1e6a214c30a9637054a0a9c40281af053d05b636784d882b31ef410f81590dda057c77f8bdd0fc636420accbab037e35ba071cacb0f7a51e45118213003a1e94b5d813907065c042938719158a0caca2183bf03e607d41c6815727fa0c92010c0e3011200840ac9471009253940b6929b1a6637c4325863b0f66263a0b6c39b1be234cc1b08bc50f3e084c09c819d02da0f4c1e892a313cd05b6a68816d0ebe37920cec73f0a5a062c262419582721c4c45e891a82db1ecc4b44159803a0b0c551412b865605b4a3d40e38042213c02a8acb045a53946b98d5701c624842a2892b1c21038e4278e450d7e1ecc5f782130272059a010c0210112213c02a80e30c8e192c324812b045a51c41b0815913a20e6c0ce8303047227740ca4239af9608e2181d7b3060634b44d88194860701544e8821f003a01243cf86bf05de149411c819507a6008c2c4904305f21b6c4e3928b139508e600e80490dba))) (q (ReplayFast.packedGroup 6 0x116c33d4a5f8dd61c5a52ec2d3129d296e325868894af0584b9f4a55aa36253a2aec7c10ab9293e3cb867c8abb088c22e855c94971b2c39744e389c6019c2014a478b321f7434a8b4e948b0104b44485d8d821af469c42c7858e217251cc607084128961fe848d144717243d84a1ba0d617c250bc699084215f430393e7086920deb3588368d3310c434c842c942b4b4c96b876725b1284eaed82bf0cae1232506cd3514c2116c6954a0b899e3bf42644a0984420eda41bcdab06c63632321c545074e190c41b82ac940f54cc07c4a018b463a5431c49cb939611324fdc6a3091d27e6977930d0952478a4fac9f913ea0b4c1668c7e93f327e4546436593f60d9460c836318790d961bb83651a3127ee62691a71a4527e655c82cf146d27d662696531b6927b6ae289e993ce34841bf8d3893cf0ddcae849dd8b0a07324cfc99f25ea4ca425691e893af12a497849d18af6160c31c49cd88b659a24e5c40300c6503a4e4cc4718223b2c61049c7a5ea4c5c25191e883c308541c480a303c127163028638868b21c4436885710be0d1418949c38f3e1a124e0c79f137e1a122f4d3d525bd178e2f485e328ad26fe2f285eb28ad16f62de96e0837706dc0dd91dc937b164ca4f49bb8b2e527a44cc21b113117fe3dd85fe903f1bec40f49b98b4e5ed24dbc74d2a8526d6382970293671d54b1049b1871e5812238c3c708e1212e11b884a935f37b46f38527178d26b627684fe9357187ca2983d68cb316f432c49a99b662edc2938db0934f52ac21649a583022686a8d83b292cf14dc465887e9297259c4a594c8933f267c8f784a723bd267e25584a925f526760688100931326244a74997afde3192071c2190276038a4c7c9892a69078e0f18b429313243c4a6497781165aca4bac1132a4525ce152926092e347dc90484a123fd25be99784ad23d925b64b684ad09464db24b6d35b094a4d524b4c6950d91259ea6484a5095a4bc24b1c6930d9125866ea8dc108ae374a4adc3cd02da04247b981cc92b31f04b584957806612b4a2f48398d5e20e21b8c955176a31241b88d7a91d3136c27c437391d20dca4aac95506fa0d9c61d495596d60d945d743738aaa0dca42ac7bf10aa0ee24a9d22d094248724a8c18b0a4e3cca4a2cda5128a369a4a7c7c3077125363e1867a929750bc8f2417b843a05ea4a2c4571b3d250e3e09576926b08943e2855d286654c2495c417089d249e3e186771243243ca9a491ba9a62b5ca5d48e98aaa087410b8ae29187140424084fe8a271cfc0c5852d0a2522f6833834583d20d1245dc6bd0a5e57b245ac4591b3d215675d8714848f468c075913e80af015c123467f8a6a19fa188c13902be0c423fbd70b2e890c4616f818906225d143ca87f710a906560ca9580913f3aecb1742c7999e0b1c6da4899843a084c50b488f911e49da163c2c719dd21765468ab90592293a42dc2250ab9213e22e8b428f271e4c012483f82425f9241cc12d092920ae8df870e8bfb1bb42fe4035806a01ea412c6bf0d822af2411c2130272456a403d58f1be90cf6340833c9003048c26347fd86de2eba3f1cf9f1f351f8633890888fa74da48fe83012691078e0f18b408f271eb43d581252e491e2611780d3020d1d86192825d06511d7e33793c68e8b1efc1da4239874608e23a1d3890cd24e1a38cc0d3089d0c0e1818d271b060db45dd45ff8f7a1efc6de45fd8f7e5c22157c79f0f4a121c15745c78b2e5c1a2c4c5972dbd156e24084e88aab089410c821f15b5144693882a5254d136629385311ba1131600f82f689631f04b80448d8b8a0ff2241c1f52dfd111600c8011049e05a4035444385f64ce21f5d35323ea0bfc998434186822ed21f4c16f02e206f21f3c7a509da17fc1e98f4c879b07d44bb4373966e084c5dc435d82c22072160cda5058237b21a1c7bf0f8637ca1a0cbc705922e0a19ec59b2b390c1e2cb938e86070c0c5d183671a390c0e1bc8363176506f63d6879f0f5606f2160c2c919ad0a9e352948a847f023c046820e839b018c20041bf812e083a0ded4bf04a906762de85c704d5065ebfa825482db07ccae341678992133c35186da8047008caac94d080430084024823b291201e40824159844e20e209ac0cd2c3a0f441e6842c825707d457d40558e820dcc5ae402180aa00740248021026a056416182c51412250c50394d1025627dc0cb947913e20e0c31a816713f6062454c8823140504ae0ac8021003a0b0c1628a070092250ca688a0900aa04d4505812b13e205b40cbd5b7140904ae50587b30c9628042a283a70c764a6ca7389fb06c227dc095874104de27e4376963a82db008400e815905862824ac789f682b30154010801d026a2c6c0ac95b7162d05660248967003a27d41688b1929a204d40ac9479160a2b641c1863502ce2c240c48a9910462c420b3c79f071a1e041e086a503e652ea0acc64b161e1ef42a2896729a218ec58e815915b24a6ca738b0906c22c140958741160e2d443768b132d5240a458a41598446192c5878459018a259ca68879f0c760e2405190ef039a234c46a889928b6110c7919487080e2c540c2852109062c140a08b10826b5ec416182cd1615008602a81592b6e012409a805502b2008400e81670586213cbbb896129a22b543258ab30c763d4456687b702da289494d94e7150e) (q (ReplayFast.packedGroup 6 0x420c3ef8f0e808300142a0853f21a62ce40208eef21c62d8426084b31e5242fc0db8a1708e52d860208eef1672434c2d680050a8a150c29f83e51d3a03b423088a1110e22b41fa847320de42fc5aec4db1b9d010659c90d30b5a00140208b5d112e22cc23990bf09664f9a5aec425211a10547c685450a8210342f98b518a8a150479b89ef0f1a11446e24b3d80824f9a59cc5ad093200149f390e3008a12ac7944b1d89563c7258dc6070b152c660768460962f228c22f4b1380622afca1f83da95c73b645718ec71cae161458944678fa2222c4528fa30a8a14fc33880f108cd10562a285410116180420a4b15aa7a3c22589d6831dbd2c462fc83f127e2187a0a7c3f1029e11d2587c5450a7e0fc422f8b0b9146224a568c5450a8614fca2a8e0691571be439745ad8b5a22ac56885a120952b464558ad100092c2624e84ab207a43e4784483f83a620fa583c8a308be19c47d14b0591121f448174ad18afe411456885a720a12b462a2853f0cce1a7422f903d1142229c44388cd0fa211d481784ab1e1243e482048ab800a163456885a7115600cc58384a707ae21ec58288ad08e52c1e2bf858d21c63c8455c88a111464324443887d0fa20f5c83284a121f242da455c5a70b1a22ac1ed8b0590f621f444388a30fa22ae485f906f21a62bee26d8af90856105c56c4ab98a8a14fc55c4af98a82150c6ed4ad98a8a150c6e140039116221c44a887b081e000c1ed4abf8a8a150455f4ad1800a2b442d08ad895eb1adc40b4ae39db23a9c76390f91dbd2b662c68e9721be129c3f880f71f912b46002858d15a2168401c8ad9093212b42508f25165242ea56cc5450a7e0f5c43e88a308be19bc7e44ad78a82374223ac5410a7e11d2455c4a111552b462d085a721d922ae1ee951108e715042a1869308e51fc62a2853f08c229e41eb478981e23e8a34ec5410a861a4c24e869d1c6e11ca34ec5410a7e1d9c24e853688f708bc03d44758ece14da1fcc4a720c90016002901480770234049940e800b001401d43f18a8a15042fc840c807711d43c490f0800b001412b8f5c800b11d487888a911e622ac3f280051e5a00ec750802b07e2415c02785b500e6398c07683f888eb0014796803b1d4200ac2a2853f04be3f647ae80f7009e118403987e5115500ee23a869d115223cc1f8905700760014796847b21ee199c2c785db0b6a09747ae47d18a8a150cb4d469d8f1211d613490f087e3001479680330a8a14fc86c83f10b1a0f6c43e88a308be11d4878859b0fe243da23ac53f0a8a0014796803321b20fc42c683db10fa228c34e43f1800a3cb423a90c3006615142a0853f21ce12a41ec887b110221f4443940b119a228c29c853708be06dc3ad865b1dea0fc4878866721ee109c31c90910be610321f8c5430a7e0fc483985c109b617c46ee84f51b9d0fc62a2854307e21f440288f5d04c23a8255fc083081d11d601984a307b2544423a4a179c6e14e23efc1b70a7111d62a08543022a11d223dc5450a8214fc2d2842927ce3bd4211849921ce42440db80830a72103c0a7d40b118d001650b90f7000a415c0a7909108f622842a2853f08c210a43ef8ef4942f001482b8a1721e2167c0a79091008a4f9c2a285410bf2103444b88b308f6231c02285430a7e126425d90e7218614e423a81a72ac12ae6333845e942f001482b814f212211ec45087898a8a14fc34ec45f0ce23f6223dc5450a82502c206840f0bf2020c1fcd0f708523bd20a7c47b0d3a151429f83f9082e053c6e346838a8a14fc6e3414fa1ee439c0029057008a157c7a190f10cce1514aa294f5029e047c28e81570f3e1a0c5ea8dff0a6a38621fccad70abe2b5c0029057084a11ec02283f92a8a2afc50b43f98d3a43dc00290571e8643c43338ad7084a15042a183f928aa38ca1fcc69d21ee001482b8f4321e2199c77a804515a23a8455c83f90f1201ea55cc54115712b5e34e90f7000a415c2a0853f21b23d0c87886670d1638ea23dc00520ae12ec23d965709822b4e2a0853f0abe3792568c5410a7e03b46f2952115412ae655c8de688f7001482b84bb2186126434e90f70a8a14fc2128ef508f61fc43ef84648fe319bc7ec47df81e23f6223dc8a1115a11ea34ec0050846415a23dc5410a8611d42398eed021a1a3417b8ff0800b15142a085430a7e010c3f88ef515a243c42c987df1d423f64338845f1142228c443940b115a21f41ed8003000a4ffc207907321220f3c02f8093004a048c09090c31fe21a7423d4ad184ce1f7c75047f18fbe3a8401885450a7e3f6407884611146099c43e87f121e11f7e01685450a7e2b443ef8073009e3d7423088a310fa42f412d90f08fbf151429f87df114a1182568c0f71fb10636a02808704ee06343e34acf8bf2104a566c02900e52b2e36586d11e992b1e1d686fb0f612b0e37287a5062a08f415f4aaf80d22aba560c6f90e612ae6325856103ee114a559d3d304a92abe2e6840095331c042754a9786a257d2548d7cb151a34b435f8dd6951f097ca0e4a8d8d7a5f12543c6ab0d4e1ec2541c6fd0f621aac2764a818c9a1a2413283c294ff52cc2e081cd00d2507253dc46914f3229443f469f8d421a7c3d8489f8f7e227c1dc497b8ea225ea53ac74f06bd29ce065951294e3401c802820e94d3166c2f84a678dee1bd42c54a638c7a) (ReplayFast.packedGroup 6 0x196c0108fad1fa2165458887671f81049e29e8561081e07dc23087d1024e503a3e8c5450a8237123a8c44d281e136c1fb81ff08f6148235ec6bd1b9511ee3a887550b150f9600184ef09e656dc6eb87990a8a079c3c78dc11676368438b83e5124a01b443b83b901ee554c54e44198a86151422084171b86110420b85ad000a151429e841908f61f4427784f308c238045468e1a8fa3151429f8441082e371a23dc4190882105c00185ad000a437c23d86fd0a8a13cc2078e008833110420b80030b5a00142a2841921be11ec2078dc088f7000c24c847d08f642ea37ec5450a7e103c6fe44198b5a0f4422084190a7e151420b86fd00821c24002853d0fa238543f88dfd0d8235023f8c74d08fa055c0fe820109da17042f889990f611f4629f84170a8a1e2635f8d408dfb110420b854509de370429e85ad0e12118400285450d7b1af46e644618ac21d340fc8c0714351106002854115f211841fc86fd08822d643608b228883000c2a08de92a8a2f0c09d879903ce07bc3c784408dfb13bc56b447b8006001434e847321da22cc21184271102412c774859927e9119e35f8d5088cb034c229446195f2117e2a0853f09e63792207d0df094e12ac82596731e491036ace85f10b82114a1fcc5410a7e37921f2c79903ce07bc3c79426824f192cace40638a8a150429f8e0909de37ea022ce150d863502020c5bf0dfa162a001c0450082000c33380050a8a14fc0318127093212cc85b8473162e22ba093c0410b5a3cc2031c0030cce00142d685450a7e117c45388cd1dca11d2020c00500060104822800500061d9c33385910a8a14fc22f88a3115223e44799356808b0014001804521921a748594045808a3b7c86480050006010482086670b221d9c588842520fd011602280050006010482086670b5a151429f80631d160f9424c90c908ea2324451888b08c9018e00280031632229c46690c9163a11d2022c0050006010482085ad008a12ec9f340418cce164455c8b0f1142228c443887d0fa250c41eb946f1226129c250802700622b8c84183d70942129c1fc90b701260f441eb84a7122650c47908e910246017c0124003800a0104001905100c6129c87140638b22414486983d710f6221c45687d108e641bc57d90be8007018c020840f000641142139035000a15142a0812708c217cc2c3840d16122c1444944618082103c0318003000a4114093849d207a12ac78481230932109c81a85ad0a8a14fc5a88f6d082a224c44488a30fa2118422f902f01be196c58484db0c721aac24889b7034657a2093c04100c6103c00184270b5a049c82290350a8a150429f8b511eda105444b8893119a228c29b845f0eb65a92093c427206a15142a0853f0be6103458388928007109c00285910b5a15142a0853f00060f5c3f8887b110221f406f8887115a233445187d108e6117c32d81272106417483d85390a6e136c0d3875b138a2be40d18405807e02fa093c5450a7e00142c8800307ae21f4451845f0cb62204466887b281616b42a0840d082a17cc5a886391f0a1d6c29b40038b22129c25684a121063c8485b80030fa2419487c85850b0e5a0c5a88e911f0a244ca1f8414800715142a0800280c70104216840f008200142c885450a7e018c20283d710f621f444388a30fa2117c3388fa90a8a14fc002859107ae21f4451845f0ce23adc2a2853f0b220f5c43e88a308be19c43f880ed1cd216441eb887b115a11cc7db8e4d024d10160028041081e018c2a285410a8614fc760904508ce40bc2028e771632228445388ad119a11cc29c903d036e136c78484b715ae105c6fc4405a08a393c2a0853f024e40f423988b1119614e40db8b14824f017c2a0853d0a8614fc26d968327ca161420b84491c62125c093801508f5018e4529045093a40f42558f0902463b0424c85450a8614fc3c484611142221c3e8902f09b643e42488585082e5a0c5568e07045e040c0318404914b16442a2853f094e12b47718f2100620f6c43d887d110e228c3e888a508c2419401b805f24b9103e02080051672103c50b9041094e4322207c4270b2215142a0904120fe43242538ad707ae1e3443d940b081e105403e81651efd2ce602080050b2215142a0853f09322ce421384cf007a410483f90c907ae1fc443d888101be502c466840f0a7201f40d380be9673126450bc041000a16448208edf0fe2222e0788fbc808316b400285410a7e0104214842311163b7c864907f157e225c44988b3119a228c58c8e8b07ca126429c8473036e42cc25d8f1c911716b4002888b09322ce4450940b16ba2afc77184ab142d2d7624c9083095659cc7874b398b5a222c24c83e5000a22942558a1716322ce250bd6731d4d22967718b191d21222e2d68005142e0f944458473115e22c44518895114a2c6455f8e80914b151429f8b631cad222e1f285450a8614fc5b08ed91cae2d7476387d1111622945b1c46101ee3ada5b0c3e50a862d8455f907b1d022c64450888707ea2d7482e4b6187ca225c44988cd11462c6474883e50a8214fc29c81b7167359cc72d4b198a8a14fc58c4a178a8214fc26084b3142e22c42398ed9216e41ec78b8abf036e225c4668538942f15142a085430a7e225450b8ecd081e105403e8eb12c1a0594228878d1c1213bc7024a17919622542a0853f157e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1b560bf86cd843a570a35ec79d06491a0e2f385ed0b1519fe2168a39086916b62cb85930b324f2a290c5830afa17c226ed037048912e617d81b517290da607580a885cb3fdc13284b91f42148416483ab075e0da41408587075a09fc00f82f91fc213748278f3d1d7e0a64a559033079217cc00482330f5a412434285b52d2a163c6198c4305ca23da290cfa109ba413c1b48f3d1d7e0a6410581f9075e0ea429086692c86412413481008a430ea47d084dd209e0da479e8ebf05321eb4b488c5489730ebc7d084dd209e0da479e8ebf05320eb45fd83ab0502161c13f801f05f23f842d68bfc86d313748278fa11ed612e4146836920320eb41d78bfb07562ff42908fe10b5b0b7c5fc45218f460eac1d48e9b2d2d0da61d783ab17fa0ea45ff87a306c20da419b8c0d1fc23a6c3c044dd9f420eac1d783a909ba3be47b584b905122ffc5fe836317f1139600f80130299137680c83ab03f208041d4953d1f960e4a25cc009054a3daa0ddc21d044228120dcc1bb22c206e48c4440b8b5a14840ed802b097201b426e800f16ae427c3d5820d03f615242a68fc30d12042433880f7156225744af8073158a1f6c3f287c7110a23d420590bd2926139484245ad9d26098c805453d846a02043e344f78e4e13da290c2652015147e2d095928913152c2a6848889d710a434344e9abae244a272d0470846439225cc54b0a9a013c02884b889bb04540898fe72dae42e2252c7ab0d1111e63dc891710e25f044374467822a1294225c69308f1107616f87410d7e10744268304883b214c42f88bc87f31574a198a5c87a707d4a2141ef8df213920f3c6d50d9a162a031c3af0caa1ec2002d4d10d11000e2a1878f03de079c2a085450f32000c359800507f2119c1e98e0500c613cc5a58e0d083a112c5e8441daa8a0fe21e9c545000a0fe4adb8d9f09d210741fc846709e613741e9441d87f2119c27484f309ba001400187990a8a079c3c7874d0ac207cc81186df0b461e1420e8dca89d30fe4adb80050a8a07bc3c785431b5a55145a48bcf103a34f226ec46707f200142a2854309de370a244c5c107f9119e2af83f8889704ecbd243f9800a1a0a1f2c22d077907b6abd83b6824f0f94229400583da0fe422581ed024e14fc20b800508fa374a22fc4172855112e0f684dc87a307dca2141ed83da157c27781270a823d2c6e841ed9e962be2093c1ed024e0f443848499088313f42af441d8d660d847c543d183da1c2424c80030dba049c00185410a7e150c718874d0932105ca5b86a300090f3e0d2875906b507b61e781270a8614fc5aa8127079e2cd42a0853f0a8638c400181ed17c6353c09f83d11c723d54b648e4b08390f463ad8543079e14fc0938003166a353c09f81ed17c61504718849907a21b84350957887a3000c2a1853f0b52168c2ce8ad11c6a0f448288f292d9242fc24d90e287a319bc3338fc883db150c29f8d4f0a8614fc1e88db9075204ec0d384990d661e540f681e70f1e054420e8e39070e110220ec5430a7e27942a08e310a7a1d34565841c87a304ec0d385430a7e27942a08e3109321e5429e81ed03ce1e3c1d883d11c721d3456581511c961076781871f0f610f463598441070e0e0469243cf9e962be4093c541024e07dc1e783d107f2158c2798de887a30f3c2a0853f1bca1c241e783d087a71b7400143cf87a6049c0ff953b041614f4001869f09320f3c2d586d8879f0f4c20b844d07ee0f3c093820b0a7a000c34f86f90f621d5420e842b0b46162a1e9c127040a07fc00186b30f2a07b40f3878f0a7e1e943cf844b09d60f4c2798b412af254ec5e28df108820e1c69943d38f4a049c102844b09da13ac7a59720824f0f4c9ee83d3024e24ac26d84470009110629a95eb0cfd10762d4858a87a315041e843d3824e150422f83d307a32cfc2a08de900061acc3cc81e703de1e3c1e844198ca60fdc22943d38932049c22f850087a35e9409d95451785049e0938ad285ab0f442d18b1a824f4f741e98003024e1a8c3d282d51e990f4e2d58002824f1e9420c84e9088e1102001c0030abe151429f8dc7024e000c2d6846707a613742448f4d0a3e0fdc23d858b083a50aa28fcf4d089a114c20e82051532162a26ec5430a7e3772233c127082e0014093444183fa08147a385208833139c27282050f4a114a093c3f90abe000e09385410a7e000c6f243e5840a13b2001c00308320114093844107ca12644744441800610640024045889a113c3cf95e4800b146428d879f1b15000e2a2853f024e00141f280030089103e0d295668007049c1f28419000616b4002874d0a32147c10084990a8614fc2a28e07091213743a689df0a7a1bf43bf900f0f610f9609384190a8a150c29f840f08820f947038dfd2ade38521f2c3e50882103c09384190b5a14fc35e84f108cd1af64f08e2b0ea21d347a684890a31119e2d6841908821af422081272e42106483b440f824e00142a0853f07ca103c70f84f108ce38f2207c12707ca00142a2853f081e37f427887891c25103e2d6841907ca103c35ec44d079e1d42207c41907ca1e7caa081270a7e374a1f2c5430a7e3774093c12715f210647a48ad9024f001427983e50b5a000c20c84ef024e103c3e885450d791f46a07846183ee1582207c0050b5a000c20c84ef09e60f94207959d067a) (ReplayFast.packedGroup 6 0x5c49e4b93802e51b25c8c01728ad05a600b8168971f005c9f046e3802e1b8a012c0170049162e00b858a971b5d846824b8b9cfe3abc285484b82261a5442549a5843a26925c4c79f0d1125e610c89788f130e043c443f9844a0fe22dec59d0b792e1e3df835c96ab11fc5aa455b89e2156a42dc7c510b50b9e32682e6840f16641034b85844a06ea52ec22114b9292e37a8a4a84eb193c13a400380063c4a5c0c0031f652dfe001903896fb000c7434b798006428a5bbc00321392dc60018f7896db000c7694b69800642a25b3c00320f12d96001909496c7000c8564b61800642625aec01729c12d661d292ac86230db4188497f8f7a25fa482c7b912092d562c28f0c96a30e94a604993842e264a5a5c7bf015d187e2cb861e96930644ab24b3fa5c2126c96d4b3981a6503a57dc7c115f52cd648495dc964f000c80d4a7594ea0e4a591c41109f92c7627a855e91170884445494d8c7a115c4a64b1ba8b621bc1d943d38e9a1e0a190c3d306411dbe3da861d0edd2c661ab81f307812c5e31e8b04962b1c743d84b0f8ada3a32584cdf1178a14b46f249818f4a1cba49cd4db130224e2583c52b0a6a14c471f41b983725372582c7c32a49295610e8a551edd2bee111845d29792ae63e28ab892f314c44bc4af98bde1cc2572c3a103163dda571c22729f52b663db9504939b0e2c8da48e1805a273239ec73d0e76238235dc6bb0d6a496a56bc6ed0e252b4e3ce878295a3087452e4ac588ba0b4433d49518272254255ccf0710b52ac610f952a955b0084342488d8b22223446846e184461b8254cc1611edd29e6111950a949f0344173488b8c7a222a50bc89d2a7d2816ad98a0893cb085c0c581c08ee31cfc3dc877093c30b340518ef293bf06641ab49cda79201d24dbc6bf264526663ce873280af16ec02b4981a46e128c9de4971845259222c0c22907220ef200bc581002e08ea0fec1fd03ea07624b6d3bb274a12849e04963ad3207724afd61126dd0cb619686fb064a07d4a2346ab8d56123a4aec74d1cfa1252497d5ab1fe60afa1bac5a3099106561ba8194922f29e423148f78b921be49f547758a662f5c1c0877510dd23d630186050f6123a61c389808c4f189c1e044c9a94a162c30482bc8357133c0d584c891975e0c5728141164d145e28b842c9193180c304882c917b28fc6398c94916315f4b6548af952e1ec22adc6f90ab522a63d2873484eb035c13a48a78d961b442c548a5914a19c491248a5a73219bc9d84743a7aa1d0a423c5f30505209e1eb85b5125d1b6e15f941d0d8f0124be9441f8c12107a313c1f7057d16e601983da85d31a5417445678b265022286c03105ab164c2da955a83571a8c16a4111835604440a34277866e3b5c13b441f82ca0a0404a82be84eb107ca0740a981e200c404080a90fce1fbca02888504ea159c1ed44dd806612a4a7844b981a20afa238c6091e6d104e111979888231c14bc54409881242f21f9c82720bd0e7e997919705264a1a1cbc5850afe17c219dc2a509b90b9e12482be8487057cb689744838706241ba81c28483523436d405380a63984172405384863c6c120809b07aa07e410096852042075402981b51fca3a6c7a990d70996536c1808b9c80a7014c86882410136090cb4290211df23df419b82431e36090404d83ab03f2080481081d50971090e029953d21a1090602990d12d323b72103c4a727e90516152906880a705140298b5b21ad051676e8031028a3df402990d70b2e081c0d38241204206d4acb8f1a84830a4c00483ab07520e5c3ad86271f7623dc15296f6840f0a4c004968f0fce50147d38fd2828b0ebc1d596bd1e7a18541ea843280a7014c25390c680a7165c1e283ab075a0ebc0298f7d2d7a41f42fc8f3d1dba00c4874808310f62214440940b0ff224042098411040e3c6c0a282ff06023f9481082f30b0e5e8a0a2c8ad0bf200241198e51073e09047f28f5321621a4c08a847712c6143423888170d8e05143758a570ec616e4b5c4241821608cc34a8113102e1f1c12182e6840f00241198e851fca1a5440b85b5219a081c10581f90402046e1328a7080a7014c120811b2161014e2fd85971ca200241cf8f1b067643a402988a51fc90cee78d85fb0b2e0f547288009073e0a1c7f2943100a70bfc089869500660f14119887b110a220408588170ff2014c48082e705d216e43ee81450d8e1b240c4833b04264cfa120cf531fca1a542fd8597078a002411983ab0752090476e95bd219a16d41f7857910f6211c1ee93f71d564082120ce49218d046e4528fe50d2a11ac08d83f3048243a4a448edc848317ec2cb83c5001208cc43d9405102e522476e80811fa6090401887c6914b17ec2cb83d5078a00241198e851ea60a1c78d90b10062020487481150d2621ec3e39405102e09047e943f3a1621a4c25083f30b4243321f9c597078a00242da83ef07e522862a5959e912712640a8899e91170b4c22d898e890b05c438282490651067e0cf84850a352226a0a81528fe349ec957833725890986130833d057d1f4611381d88f33168c11d47958f7621c4439891d1212293c38b478f874a057c40847898f72062c2968ef28eab03144e6441d8b265b721b7c36f083906fe13f8095037d1d46165863f0dfb1f042ae845d2d551b863e0855d08ba52e236cc96d12e1)) (q (ReplayFast.packedGroup 6 0x4162173c49d05cd0ed63d083450efe0b3c2a68427080e185431a820d0a8e07ec2a483b51c3e31ec6fd8e2108da041c55a43b580021e841a2877f0c6a0b3c203854d084e0ed4106854703f6149c6fe8c7d09a618a421f44d3841a151c0fd8ed5014610fe0838ab6876b1854106854703f615345ed8bcd17ba2dbc236810714390d1600083450bb25bca1a2c5470a922c1c1a285230a522fca1a2c5490a8e2c1c5f6852f17cd0b3e00085470a920b3c1a283b5087e2c1c29886351c7510fe2a48bc2876b148c294852b17e618d45f74345859e151c2a483450a5614c46f24345859e0d140008547076a115c5e243b58a8e15242a68bd30a462f421a2c3b5212e58cc85784ab06890ed624e90ae859f185400087a10a8e07ec2a4854d0bb25bcc3c1863506c215d41678bdb179a2f745b784570c7a2fd44d480bd288659241958b3b2ede2f7a167c7a100021764b79878306c218d430a85470a9615242a684d30a4e086463d8e1d1bf60ed471087c10c7a0b3c4d4838d1b1e0e8c0c48675087e202c5a646758f8254742a4854d1bf618f43e087ab0cea19ec5628e23058a2ad411e84b919d5176600085470a921764a518bda8bb3151c2a485330a5a387a2bac0012d323b3c2a3857517b606dc0a88f108aeb152426c8001178111b631e84570f82549ca068ac4817b00042a385491a92351c2938b9c80030004b6080bd212611b43d587a11ffe5b6c132877f211e003c7d786850ece19a471740bd840607ec5fb81d7017a1ebc247c57d0475000610181fb17ee075c5ad820303f62fdc0eb80bd0a9615243b2848f12be080c0fd8bf703ae02ec04d80010f561e842a4854d2db652243bf85a111fe15d42828dfb156a389411187b7108a1a147104575840607ec5fb81d7291216840078b570b1a1e84b6d877f214a257c1e486f30176000486290c1207e1d9c2fc943113c6353455e887d1106204c7dc93fb0d6e0b442ec448f92be101c10181fb17ee075c3d085470a92387c28296c1091e4314b6d85750efe1d9c715448f8a961524afb848e92bf080c0fd8bf703ae2d6c236c6f308da3baa43cc95f07652116062863d0c3a5192379c20303f62fdc0eb8b5b17ee211478c86f3040607ec0eb80bb0a8e15242a688791e22141470f8dfb156a116478a487997ee3cbc379820303f6075c05d87a10a8e109c795877f1e2a1d9c47f8e2a908b080c0fd8bf703ae02f42a585490ecb123c3a3c57f04751bce10181fb17ee075c05e854b0a921bcc78c89fb068b0d1478f46f383b6127424d8f2f1e3e5b8c785446d97ee0d14255849f095243143b29058868b3cbc24e84a71e321d9478542e7894e40fa000c00105ce1d1c29483450de60d843d587a10a8e07ec101854d03ae026c05e80bb147a31c464c846d0722314c3aa8c950c6a1dfcb1c8f19095242d481f96e30d1100061a282e70de6151c09881d32c6611b460e8edb0002400c2a38845192e1cb485a48458d8242d442290c48e8f0d142a38549191916de10e85b6868b0b9c291854918c10b9e17385491ba10b9e5648c830a8e1bcc63e8361041a152c0fd82030a9a0e3c1c88c19187a31ac63c8c4d0e8e08943e28345185621e40eb809b017628dc22c80c52cd251ac63f82e7180921e63798361072231342a38c7d0262152c63c887910e21ffc54c8af69593149426946f38a921bcc5648bfd17fe320c2928c7a97ff14bc2918c9297fb1bcc5fe8ac9203a2ffc297852303f615246aa8377078236ea5ffc1fb0de62ff4564901d17fe14946a68377078236da5ffc5491c4a0e146a34ac997fa2ffc2368ac9203911b62a3854b0a92321c646846d18f92b263798bff1592151c1c28c030a523522601c5470a9235425ffcbfd03f6080c0ec9633212d2ff637981fb04060764b19965b0a8e23fc5fe901f180e300c63e8bff1c55301e2a38549191a38fc1c28d509807151c2948df097fb1bcc101965b11fe151c5fe8dd297ff0e146a44bfd91fe2b242a385490a9a14a48264ac98a8e152c2a48e391c7e11b471548ff8a9a23fc29185251c06116455e48ff8a921534564845911fd2b2655a852f15911bce0fd820303b21e84acb8782876b15242a696f91bf50d1637982df068a0ed25fbd5930b423aa2558c16115612fd611282ce97d71b4ca664be98c5a18cc2c54be58c5e18dc533462988b2116c71341d183a218a2488c03307b109de34a85950ed217ec3648911280a042c13b4477822a128c23b440f8b32129c3b396fb07bd06960d2875928060d6c04c88fb081d2f8e3f3968e8bbb4fa49fd9055061a17722dbc1610b6d2f5e208833281f3088c07c45ddad0217725eac59b0c71019e0338fea83c314b40f0498f8f8254da167c2cf131d2e9e11380bb174e075a04cc0990c260a0a5e7c0db004922ee11188ba9767288c3424bab8e7e149447288d315b1288e3d287308bc313bc2b181f5294d177e09f81612e820eca2e2c5e10aca177a264c5c51445005e00b84c886eb005c1ba48a7802e229a4f5c01713d51a0e00b868283cf005c0f3447b802e11ea020c0170081001600b80049383005c4e04ba9802e518a5d3c0172b5926fe00b89be8bc7005c2f14a67802e299a565c01715951e4e00b8792888b005c2224ba5802e3d325d1c017201d2e8600b9654973f005c9b94b9b802e5292129c01704a52e5600b95c8927b) (q (ReplayFast.packedGroup 6 0xafc3cf80210caa229c3c14469978e0df46d343758f3e16f43c142d995520b446fa41af875e19ec1ba40a78b2600a40758671293e4e3c442887d0016013402587ef10824fec45180a705b2171423482170e8a5b4c43a81af03e113de2ed82d124c1019604884f7039e01942a549fba36a4cda166cda1059a2a724f8c3af0566170c4f849f78ce2159a4f8c5f113c7299c2524627877e0cc40108626935316cc4af4993acce51fc99b47db8636200a2b2c04f005a01cc3ed87e527d2221412285651225257e2c9955a8bb7013c2da802d0b26176a4a9c5932ab9176ea0385db058652d248ac22d020d23fe02785b51cbd151e34085e50b36151c2c548f582420092471c8e311ea27dc0a089f091eb04ec09f8a1091c7280c532813914392316ab48c1e915722ac51948b588f61462457c12502e522ae62d845918c522567a184b323fd224605986e2911317bc58e9666908b007c4f548439b3e116c6d3480ba8721082401c56905e9183e30784208fbb29bc22c8d628d2722d454545799552373422c8df0801b16542fc83c90a0a1a4c4718579112a22cc00647c99a6a34ac22b8d328f6314cc2928bc286d300a41b44511a2b24c849e192710a2249821acd0cf06b11ebe78392748f57089c2a64339827e1f141bc83388deb0cc42f78af92ec61bdc37a8be92cc5068613d81a12b0a0af2030c06500c2083a23bc69308ed050e01681428f4f0bfc93747a1895a1f74a4190808f33072410747658eca1e6491784a724311e6624d849d24411d964a9923883ab1d3c1c6878282f3085c0bc4067845206641c581d48003000403344c9800213223b0c00116291d5e00088f48de7000445746ef800222220dfc001037d018e00080628d53000454146a78002286a11fc001047d1a7e0008a868cf7000434f467580022892314c001156517660008ac682ab00040aa45a980023e4a2bac00120d515c600088908ad30004354454d8002589a2a5c001173d15260008b948a8f0004acd452b8002521227bc0012799135e00094be89a7000442144a580022e4a244c001285911be000875688db0004a0c444b8002505221fc0010f61083e000820e8877085c1bc8b1b1325102e00087770c5e52fc2c543b589e622aa19dc6a70ec10b3e2b886c8841b11bc37784d684134fec7ba42038b32080a0fdc3c90466022c19d41db93de15f4a44418f8d260fba08dd77f15fd02f60c78b5080af471402b400f8b460b3a000c40b03f63aa4000854b0a9202f400784cf0876282a007c001093207ec0ed800f023602f47fc946910fa4fec2a3854b09fe1c2408d80bd1ff207ec0078b57081239c4b3f8208817b07ec08d80010a8e152c3d380bd097e5afa104d6fd1ff9080e17f94e883f707ec05e8001041213041da8423087e3c441068f1483f7080c05e8001041213040fd83b50852075c211843f0912046c7fe8fff1d7a40040db88c4876b046c809843f023602f40008209097e405c349844b0a8e152c27f870909320ed428589150fda11b421f8693017a151c00082090a96099c27f870909323a0cb7784251cca2e2c72c446d82363ffcb7784251ece3af43e49000889702f40008209097e046c8098767202d10fe05e80010412046c2599002876b02f40008209097e1e8430a877f0a9214146f5420d8a0a08240fd8429041a151c2a4854d020e4132104c51f087e046c00083b5099a3c14b6b811b202e3f7c2cc8208887f046c7fc43b5817a1c9c70540bd823602f21a2c0bb2e650826000849907ae220448088850ff20bfc34a87dd0d92069c3ad82088237095c08d42cf8c121df431c42098a8e15245848f010a4e14945e5414381da13a2006cacf001a112a08dc001093208340fd826504c6003c0a18ea903b608cc08d8345076a013c1048101059e41647ed8ef70b2603acb6e42cf801e076c7548001099a5b5c10181fb03ae0b3c21f8803036e11b47d28fe301d60bfc508446d8b22000424c96dd121603ac7cb443fa0a63bc44858fec859f2d5c00084990f4218543bf82cf28d221f49fd94931fb63e5c4858eb8841309940ed8263028608cc08d8ea9068a0ed40158208881f0bfc5234209ad321eac344820d03f604242a3854d08565bbc3d785f32cce42bc81d8fb521563dec3b38208876b3aa400084cd2dae003c5ab81db09321eac7518e791cda16441e2803328d20bfc34a887b1102103c40b89011d3e17cc36485a715c10d1600784a5068a08342a381fb0a9a0424b338e88868b1e84106854703f615341a2842902121dfcb3390af1f6a42ac3b386691be90d16106854703f6080c2a681d70202599c76a8fb5036e03ac50c411b84ca098c000820d0a8e07ec2a68b5b02020d1425f84a502350d165ad85490a9a19fc21a80130f310b3e2a385491f4a3b0c0db80eb144e287c2928a2084130a344a0411bacce426a05ec209041a07ec1018a70800300041048ae703f60834101811a8003076c57383b5059e00043d5868921360d1405e43b5859e000456f43458a8e153409c978317b6115c5e642e78c5237f2167c2cf0a8e152c173849f068a0ed427b85a92ce63c7a1dac2e7093e076a1a2c56905cf0b3cb1c800105ce40fc25481511e310b9e16796390b520b9cb398f1885cf0b3cb1c8ead1dc10b3e1a287a10a9615242a6877f059e28e4211801f09220ed417390c50936) (ReplayFast.packedGroup 6 0x4dea27bc4e12e31139e7308a9914da0ebc00b82570662008425c899109ce19eca45838d0fc1139e54c8017075e0cc40108257057e03543798a970972264449b95ab04c6398446e8a6d0546139c14c8983052e13dc0219593108a15ec2bf838d0e0e1384268888e89ef2acc562911309ee487a273ca99002e0ebc198802104ae0afc06a86f30972264449b82631cc2237453684e7052e2a6c55944e7802e008415f80d5152e08144c895ab075e010ca4d959302a2048c422857b0afe0e34383898309ce13bcb3384e123792aae5558457156d29f688a9223244229f491e4ac5a2d60a6491d4ab5896a3b12422c23b0afa01244228284953743ec8b384f722d52a66a1a801701a2009c54c8a9b071e4a5c3edc7db29112a6e0688027153600fc0824ab3a2be0a648e64a9b953229b411d85ab153513e656084f89537005c1c983510efd2a660688a99004f00e412c802704752a660688017150f56241ce4a83a33e46a488091a114fb16b41044a71a2c60a649034a6d802e263450e8a1f15060f461e882bc943b169c5928a1c943f095c198802105752876513838d02c90a2e8b4828b23ad27ee8d6828b252527de25684ab274927a6947828b2349264e8b1828b23a1263638193369307132420047038b4e5224add81048dff1c0c37f858a852f0a5c4988139178e0b4450c488f911e4eda498c9ff05a22d0a270c4e1052e1afc16c48c9871651e4412c4e10aca0a5c16c836f1b120b4453e420980a224a4b6e887d05a2082217cc58705f11f86a5584328fb715f479b46278f761ef46f645db8e3e10fa2dece2d17ba389c73d8e20883f107c15d45718c12162a2b2c9311ad1151e09f817e869f005c1b082d10f7629bc54d8aa1069e29f2270caa705a237ca1a7c63d2f3906ce1a781b315760b4471641b389c20b440d98d4a89c32094532434f951a0d3c56a82d11c8d0d3e3608a8d1ab60b445364097869e025c0b2442f869e083a14bcd3505a2298214ac7e12e850a2647182d1035f5e0c4658b3a814f1dec21f40738e4a10fa013c049057d005e00b8289004e260c04c8e61085d009e01382650b4e08ec01c8017051201ca013c0170b4e08ec009960d00720a247308027159e29c456484f709c2095c039c3bf020a5f82013c0170b4e08ec009960d00720a2473087db04ae287200bc289004e005c1328a1e802f009c1448a1f004e005c15182891cc2095c1318073150d009e2d3823b0026009c12d8297014d009e1448027143a0a242d3823b002600e4013826b049a029c326865b002e0ebc730860902ca162c3a9919d1142576c9a3934f227a4d140758ac4814f009c1df85a7047600e41448105266d009e2d3823b0072009c00b82a3051239841328257014d005e14481af143e169c11d8013002e096c14a8297a83e5074304816503fe151a14ac01704b606bc1df933701a223242de4017802e06bc1df863513d1005e0d785a7047600e4135824d2a7a0a247308016835f0a24730826504ae098c2ed8257075e169c11d8015052a1934a0f941d083e07fc0fb83c113d206bc2b842959cc20a2414b829504ca095c13185650c4e4cda2b2c2a301be12e406886510b7a46dc8e1917724c24422144d4892d3215f42b289ef131a52242be856513de1684b4c8e6104ae098c1448ab513ee2a6427b8ab28acb522402485a12d321a1457094890092219401f80bf2d3216342d0856513f60a8c12b82632b56264c9c3926322921d0ca034565a91201242d096990d0a0a5c57094890092219401f80bf13f6522457082a30b421634b4c8e6104ae098cad58993277245549368565280d2b86a4480490b4212e412b825904922b84bcb948907ca1684b4c8743289656d469a8da71ad22d0c6f68bc70f8a305a570d4890afa01244168f370972095c1f28b5b2d32416c4f44adf8212082c4ad4acfa35e0a2c94a4ac9a3660a2c94c4147969e051a563c4ff223e4a9492184f7253d2b1601685932e5126b646189ac89b3374c26c8bc0957b299c398456585a215944524ab5a5320a349c9428985120a5c92292ab224213dc9504ab3a29a0a3488e49f7a52a0a349c246c9857e27ac10280952a9a0a12039cab300e61b244fb4ab3a29a0a64881407380e6159401491ae93ef46cc27b91ae8fb70a2414a916f230243f427b917e835f1f6ca5d40a7814e27dc0d78072947328e48d84073809e15940398daf270527de8a5914713ee4522053cb271e8244648ba926324ce029c92f45db852e0a5488491c322ee46dc27bc4f7058a176a54cd241051a49a2543d175053249a2420c5b5108106be51c81ae89c34904145917482e702fc00f823f09c205ca541c655140529c688e828b2205291e37d8730947303c40759148944f169c2844a258d0a012401089a30d96288a364c29901d645320d7c0f72361005e14a8a030b4e28748d49101233e458c15885090b26244c00b81af0eb6220434691ad120212b418086c8943f287c14b8295235528864f18638943b2874144829522f5287e8ce829926a128768ce828b2519286e02494889423165c48b8912941707fc0fb81d8915f1e74398425394160dfc1be8be0816f03441d780b7033226c42a6825300c22e3c4574a0b9b6e0e245db406581220194af44a038f4a012401086032fa6229c39848418066257a36dc0910c26421ca5545bd8db6)))) (q (q (ReplayFast.packedGroup 6 0x5cc145428989663ce20b9c0270776009c1328172837f1bfc1944173804205cc013825b057e07dca2181bf0307138499b4173804e099c0c181bf09c25ccc0b980270bda0cc44b895930cd9060e2178173804e09940df84e10cc62e34b998027002e168412d95930ce651e41c58173053209fc14486bf06de21140c182a7064119ce270866d847229c2331c02704ca009c12d851083bf19ec0ef464789c25f822f5c2670209172e47d81bc8b7b166c18f45658f761c5a2a9c59d0ef21a9a288d0632911139e2f59488899719ec34f84ca89c7166c53489d10ef61a9a270c02704ce11bc082448f8f4a1cca237d5bd004d115679a84a4885f009c1ddc5ed29110d661d5843f08de260a1a7ca1b114106fe01385ef00421a1a0cbc75306bd012621781be804f065c024802704c600e48c18bb315590cb63be85a3063f1d5c31c42558b961cc437d8254863702c45d440278636009cbae831e864b230c5d0431f804e19b218dc31b04c6012218dd6f5063d06f63ac970e832f56ec024411f8b4622c431c40cf8c6e18bc37f4049804e047c06781970092289434283250041012608f8197019e009c00b831b0d0a012419289a30c8e1e7c51186a5047609ac0088013037a0a0c1968358864b0cc4bf0431b823e065c55642efa88a576a0cbc11f05de009c31980050d12161401083310dea065c352832c85df009c06797e085b3087c17742d19b56348435f8da8858b361c6b384e71a650b0e18d8802819f041405d811f0d16041408f8635023e0b0c013960f002e0e6c1169797016602e434481090046033c01242c3802e154c08f428daf2e3b42144c289150a0b0c663428985a20b14524427f84fe0a04009848e83075d7c1a74173ab220b441628a58823f0c7c08f8a9f05120c7c00b888f023f009c1448173063e0ea408f823903060cac135944304a207d4146829714e10a66bba96ba852f564cb4e81510d7a54ba146c0170c6e18bc3bd8a030699060e0b981830517398421a4239851a138a0c1c31f023e005c01383a90ef6060c13584d7032d060e18f80170776158400b831f0512047c3be86370c5e0a640b98e6109c210b408f8637063e005c013828907521dec3be862f05320084a9e843f0dca0e341408173082e060c14b8239135e0a2a14cc3311579047e1448027063e0b641958455002e0e6c0b982990086564cb4e814d0afa007c08e811f05060c941af44e3ad765b1409c976685b30a24013831f09c645cc5c68ab705b2159456080891261138e0138289156e144416c8ac111d224c2270c0272cce060a22ac31f065605cc36385a72a7a289c31c89c50bb2009c5c688b113260a34ac896bb0d7e27ea1a7ca77058632f2146c2d1058a2a520cbc26b0b4e065a11cc2d1058a19cc3318a0f1492294c11c8a50851305cc0824183956e2b0428881831be659045a14183858a2c3465993f919b505ce18f8173065652840c181b3880a5a6404990a50855060e18f94e502e7429418f83a9004e005c01f8b5b051a060c1c6947929125a64202857b00920064049808d266a0954135833107762e3411f817308aa159456086ed069e19b20b9c01722a6026c1d4836102e6138c79d84cf12720a248dd85bc8307009c146831f291215ec0c1833112e2256c1354183802e0a3418f8183071620920c1c027002e52242bd828d22a65a645ad803f063e0ea4202801904aa09ac1dd823f0306138c0b984cb03660a2491b4183804e2e342b28ab712620b642708297030629f24add69f08090a3614694890afa5a645ad80b3266a0c7c11683a9079a05b47b984210855144666b82c51bd90a360138017291215f44f7857b063e592c05d839b2d3208b401f83a9079a05b4084895b0c522e8455b828d0a222b0665282c51a6914462888df51ad237cc0448b428a23009c162915d02722c32146c0df002e20fc091835f21c21e742768ac709fe0a342884ab797060b145e3431f804e59c218dc31f063609aa288c51127512ace31586310ef60d3637f843e864b1e741a6832486b30e54176835895372fac73e448d89b6123254cc64d075e299c21f4a8389521d92536c765095a4eba50fc1f703fe409a50dc60513071d4c2c548c99be223246fb493791421c042c548c99a722d1cac38d6c8903120453048bb80364fca383c587050913e627c8500804f53f401344f7844622ec3c890a089cf0dbc6f74487965e0dbc595448194322aa447489fe87a3087c4fe41df8d3e1332097c3af04f60d44012843f025e12042438706804f005c01383d103be139c27b88dd111f25c44644845a5260a349bf44f7804e0f440ef943509cf0f44068882d14364a5a1e8c03904b20aec024823a83bf009c00b81df143e09ac12683d12c9207cc0fb82bd0092288c5cd84e7292a0e6a1e8c02107a1077e0138017073a077c135824d09ce20b4a1a44e780421944104c8a71445077e00b839d07261d3c0138a6d04ae0aec01086550ca2229c3bf4027802e2a64013838b03be00e412c884483bf2a6400b802707161f6c0ef897128f22374412402789ce0824135802701a203649f942099532139c53696f513220824acb829884132a6427396f5132229b41048299852e29c2104ca9909ce0964b7a89911cc229b400b959302a216342be84992936007c142838d09ee2b04aed8a8305324d7c9ac91450412) (ReplayFast.packedGroup 6 0x179457b84e70d02153c04b865b17d200ec1238a33002e3e6433d8b0a807717942738be915ee55142f783c30b361a042e88097080a109c01d8991011e1584190821103ea07e400b86bd0ad2065c613837118ce17f46244b0b848e4b1c96692d9230e166421c4687803a1a1a273c4e7086926fe4df877e95ef2bdc1354b09a81e29fc06d8402960f4de49bf876b26ed2bde2f78af695f3005c57c47ed8fda02aa01dc40524e600ec2004ac995920f7a57cd1ed239e0a4c8b04af784d656f412380971466005c96892c7224a49248c38501005a013c24c83d9110a1f94566428fa30e49ec14792c48de709843794ae78aee5222349c6931b492b96a2983da95c31d3c1c94ad785fa0c048f84ad5829207240008024959f0f6c587895e9593514c30f4ac78b2e3a34a3746d78d9e1b5c2c54ac5953a374c22c8dc09583167cb394ab78c3a37621fecaaf07f90a3600b828c848f527412392cc8dff15d42c545c98dfe0c9a1fec9b507fa40c42e48326955b005c97c92db0536462a0f0c61d0f6a078254fc21d129d2a662da8408952b005c1bb94c4951f025c53049438c7e250a542c01725a12a0e09282f69503595c47d83ce94ff2e942264a7d9b6e14cc5db4a7ba43648ac24d9230928f161c4a34837acd620dc69c4a778a4614bc6f5425384a6320c626838116dd29d63bb834c94e31d4c96a4a5994b234b2537c7c31bd929b633393268ecb199c8f641298af653ba092c12502511d4e33392d68deb1bd43b284ab0ea529663e1857294a7168c3ab87770c7129460678777003a10fa524d1df0936479251bd1eb265a0bfc95f4a25a3b64b6417f92ae835b06b493d4a1d8efa0efa50dcb3b1a5a04e45e041eb83d619ea49bc937141f00cc0189160940b04e48f44a038da212924d2c9a5146d0d361d6834c93f7005c63249e98a6214bc5e543998f1a0e624f0d1e309564c4a4d5c79d0e5d269663e845d18fd24565d089148c431e943cf86b1174903be31080ee9327126c9de4983a5b2476c25692c692bb422c5e2495ba6464bcc253931c928f15fc31c4939974a114a49bd18b005e477a498c4d70b1522de3df97c686434b3492492c924f60c849654065ad420192205c637081509de17e82769143085c450488f8f6622da3d0c749111d18c600b8f4484c3098431846af80661e8219dc6af0675245e3df8ad6922312a4488440f895a103a0d6c0310359232e00b9694853b005c14e42db802e0b6a16bc01705ad086610c9436834303540d0455b88b6549a0b5c16b0ab513161a4857f0afa131414244d7847a135a461c215140913a601684e891431504572488f8f3a2572121c3a50485063611a818c908b005c7fd482586fa27823bac2190ee9202e24c88ca87e70a4c1f9401d802e00723f1d3a5275612ac90d47b1a7164e0425692108f572ccc09c8bb48ea7127c54193a28e2f13fc5aa85008e0313fc461902c825304a410742c5858a37c237dc47d0a351bd69d78a6d27421d92379cb991a420e0469c44af895e309a372d5bb04d5198e62486630b9508e611e800904711b6649b843e8c6318c49198c588d93087423cc37b08f11b1e5798c67184e318cac38c148d7b0eb43168be90dfe15a419446a998c62ae4624469f9016162a339c39d0f560e52336c39d2589198e5b583791829191e33d96868c871e7c3c2463186f60de45bd461194ea0e722efd657092606f226bc00909ad172e624894718c516a610e85de804706f40118490845f2c243d88bcb0a4e37aa081c22f0205032e065864289c314cc5e041358176089ca30848311fa040c2d4813489ab057c4d244cb8e02173a240d18d25de4c4c8f192b912164c32237d2ff261649449408321260910e653d949e885f1cc4b3b87348777245ca37439f8872118c585897686b3172cb2b43218c020c821a7c597094e1d9c4d54321811610e480684d4859b1844140428da30e4b5c14d92c48473094411c427d851e4a0a130c37707060e145de42398c5618c45c8834c812f08e414684e7012d08e604b82671e9d025e08295bb012d060e0ac839c812f025c08241738b26163c97c409784ce1a2a020c017073d009e00b927b25ae0a4c8c340178306009c12d8265002e0ae40fb9443012d005e0c18173002e54f4013826500821384b9983a909c625c423782391325060e00b84e102e6010450e9336812f01040c140958c0e503a020c02704ca009c0b9859b002e025c1d483c32942025431686810bde13fc2f2858b11421dec02083590735025604a846f13d102560b980270d02025c270859b0c12005c1d4826104fa2a3c04a8a970de601040b2838d15320e2c540846f04d213fc3f1829884c3025c13e9443004e05cc0fb941d0b8607d42cd86090b16009ca0e85c3047a025c54083a908de05cc34084e10ba217bc46e8261059a1aa427f87e313fe2a9c5379089154509f60b9960d02e6009c009859b047504be0af8f572c6d025e0b9953d0c8e009c04b825b283d025e00b802702e6191c13e8681075e166c2f286090b1615a404b85ef04ca096c0238f39083e5074364820501b204ba166c3af0d02166c53f80dd0d720d3c509427d804e17942f78647075e05cc340859b04ca096c20f941d283e09f41ac81f70b16010433d869f0db253cc32383af02e6009c34084e109960b32153c09908590a662408aa282e7)) (q (ReplayFast.packedGroup 6 0x53f23e8cc651466117463144db9b82116c54e44cb89b6132a3d8cbc714322efc4458bb48f1337546d08dc111162a722f4c637150511be4b792f888db0124a9e8341820a02ccb25804901762e143c386f304ca1c2404b85e904ae2fc44fd8b4c8167099405941bdae0a370a0a6c6f317860dc2059c0492a7a04141a0822d078202ec0248341007a08b423680d10166053428381ff040a438411d857d13de15ec5f8825701a60cac5af839b15be304c00b835f037a1e7430789ad08dd0d0605d8049007a025c06f9521079a141c0a883330932095c5f8823b06521e743d2952f09720e743798bff0bd2005cb3c834118420b044748c9c80930994024416982d20cca3afc67114d91d0e3bd8bde8bbf369c5e38de70f1237d2245c66711fd0c9627788388307005c04b8c2718ce318c579829518c901260829699009251c40c1423f8ce21d7a0c1c18309320124082825701be05b4730823f17fe1f443c386f2847f00fc11d857d02da025c00e84b913de08fc0ac8017118a1bcc1a094af06da0de461c423f802e025c3a18c6483070124a388049020a00fc12b816d0f0e1f44730823b0afa025c3798183047e1ec44f793d50972202c00e91dc847f025c06f81830f624f544058b5123b9060e06f82c917fd0126082803f214a2cdc02484cf099a060c11696492b6e0c940844049879a05b459b8105291215f4852803f2c0208b4a27810900923dcc5d080bb047e0e6c21584210bbe122cb2b4c23982a31a4613836f18750b2604b82c89827025c4cb86c6966f0414852816d079a2cdc5afc22d047e3dcc609842a966f02ec59b49ab86b61e744d58b5e9843005c04b972c836b06d48db47cb878e01443e54c17805200bc8854c058b2a163c99642c9802e00746268c7f09720b246024c13a66a183c3bf40f395fe32540798c548bd31d0c2f44c0d8992100a605c01718b93026a67856497fb17ec5fe4c0795224baa601c37918311d1e17882f3002a1d1a034c06900492b863bf8ae10f0d13b656484ec8b5b16b460193b30b2a4ec2601c58f0b224ed25ffd1272496013c96d9127083a4b9a5fec5951ca929be3e28a6e838f2fd40e38b6a97ef1b4c3c34bf586ee0e0c5da450992361422529c5992df5201e6f98bc7100e37b21b5c79d14a50d9e1b5836697e75bd41c942f986920be4bd14bef9962356c1648d28970b0e7459bc3930e9e1dfa1e8cb8507a12a4e5c28b3704362a4a5f6d2f9265e4b0435791ec966f2e141e88b3697d74a8404091b697cf251c773492d9832005c4964be1849256aa509ca13148124b6691892d1a912f7e31786d897bb0074b9983af087d25f64be8aec9427005cab18c9a87a3088c1e848039426200a5edd259238e0bfc923498b802e262a24dc4a709364c6a5ebc62f0dad2f4e89480ed23152b6e7ac8ada97a3455c8de80eb26252eae4538a6700c5054e01e8152961b4b8c8f382fb25752ac698b84a12651253e3e08ab0887b10f4a4f48c19182253c6ac85291aa109de148827695570e2cacc460d8ca62c3215ac38d20b502de30682b4816302c405b46bb8a822eaa24ec3c50d75008e2498022801b127400642a1802e0a82425c2ff1095264e016895e9183264c6a442e791820b9c5554bad97a22c0a51ac78d0e9a068c0b248bd917a28d451e845b18e12556b8e97d2851f005c14742e788ba0b9a1b5c38312aa0dac5d64bd1993e30dcac38c988297052c0a48024979f181c5ea4bb9802e5b0c60f4b7596ea0e0c1bc8c5296eb2dd41bb8bb8979b007420f97329237182448d957e9787534c304891a856b0ad4be6443d806210f25ded2c525b20bf49574bb7a58a4b6418091da976711842274b0b961634d24f0c9e126192ea658a8ba5281d2e7e88d917901da49fa591cb2306652e562c98eb494270eac178493d87520ebcb9940e581ca5a8a400c4c71002125a072d51501c9036650980d901ba0ffa072c93d155e15ec0724b9389de4af256ac0f701e244122b4c1cf15a9139e2b484e68253166c09485f0971f1ddc35348019002133a15ccb5d05712e3626784c71717048ca4d4b83a5e24bec24e92f496f719c455249d7938e127c4eb4b6fa62a126c9794b57801613a228dc51b1bb12d5669a8d2105a629821b3cd171a420d9c5cc4b51a3a6482c909910f12e6472a4eecd231afa0db45db493daa2a2abc49e89dd05712a66977930f225e2a649274b4f97ae13ea5a6d2e7224e4b6c54c924a8fb31f6482a4b35a21644a489186af22712cbe45881bf837e0cca595ca9126452c9e57b815302d2048419447fdacca2c9c3fe8bca964f0e1c1b68d8c9637369c6fa8381178d2c5606b8bce961f2e94586c3f709952c2e530845d1a652bde009968c90b32cd442c4a8397221e0a356d5ef1afe1ab4b124355841e0d5454146ab8e9a1aaa3cac795153d2b965548df508b637324b6cdd9178214b46e8441b8836295a35ec6bd12d9264e6a685251a8d1af64c984a70d79264e4c993aa929f148c2978d54921f243c4a7451b8a4a37420cdc19b0a35243e487867895931e743d287a90db128e622e8dd28d7b12749cf462395ca188a2fec9b32052162a2f2c7bd2bfa1ef43874569947203c407b9102838b005c0e244e7a3124b7c0769126864314c40b14247802a36fa024d7cd0091065e679826f1b2500ee01d826a811f129c3b38ac88077) (q (ReplayFast.packedGroup 6 0x4fcc13541cfab561734b0a41c984d2072491f91ef040248f40e781de83935a640e4911523de005c8b680eb020a28ca107c593041d073e9048265039e09a60e49114839f47bc0e780f72451073e91e826922da10a491f8669002e2a040e78aa484d348f404d80eb00da073c914810516f5083e5ab938e8403099490441df841648820e7d1ef002e072488a80972d6a48a20e4d1ef003a005c13381c918ca56ec34241c9a3de099c91e86692b7648fa0c7c03b0d1505be02896ad07e9054e0769706829308f4004877b03be24c208ecf39007503763cb85e48193130ca338065aa8a0542030c79f2086182a02cc5ef0bce2a0c3404001ab2e00f473096990a3e564c2be8061132227bc032805904c656ac00087070db610aa000c1cf03a6072479b809100a600f40008121023a4a6c4d5400196ba00944f59647000226044d6405980c2564c2be89ef1322073c0e981c91e6e02442bf851f2d323984acb8053007a0164064854916ba054c012820f098e15a4222816f092e35fc1e740c98f0e0484091814908960d6c1e786bd01ba158c8da89c313ea0b9c5de86fe80b3564c2be8061132227bc03281d303923cdc28f959700a60324090814906b622bc02c9062819301844c880912b2615f44f78065039e072428f80530a9209aa030c4a503a601840e783c0811b308c63340618402565cb4c84a503a61e1cac9858d0a3e398401e806104ae1c1c04681210292277c41b80c9003a0aec44f9545169d032624d818e811b564c28f9797040201840a9803d094a126412b82b90e0e565cb4c81d30f0e564c2c6851f1cc25ccc4f6818e80c3565c73096990a3e564c2bf84a503a60b1c83180c900a607240e7806103a600f44ef844d2c4a23d418e808d06a903265838787019209dc00b89c904d10b1e25280b52d32147c029803d094a07240e7852b04c6074cacb88f513be1a2c3c38b0704ee005cb8b8c9c8403564c2bb825709d6129405a95972d32074c3c395930afe147c730803d066e2ca41d586bd29ce2ca4ac9858d0a3e3984acb820106ca1e94b2e818f05760b1a275c4a5016a565cb4c81d30f0e073c0e495930afe3984029803d29ee052c19b806105720f0441b81c525c51296123949a8757398438489810e6e095c13183310576227c41b8b4c866f074c029803d13be500c22695bf100215a4838428790f6177443e4277977a1fc468f418fa5ce4ba4975927d25b64b8492583d70b6a063a134d34f268a4d4489e820b805a264a0c7c18f10f508061998257164d07e6ad286430949014e0fc85610136014c14382e509d6565c1d783a91e7a080410597330f461e0c1d583af1fae3e547df8f611f3a129c3b5833704ee36645448d9d15f6332a105c2011e7a026c029828709d6565c06f820b2b7a1e8c3c183ab04d23f5c7ca8f611f3a0bf43b5969284d30b9400482691fd23f747b2897304c639aa100c09b00a60a1c100426985ca1e8c3c184f904d21dac3b6953d21e913e60048f69204a3fd44b982631ce509a61d783a904d23e4417e8bee84d300241d583af054a0cdc665420b80a60b94ade80091f7e3cf47c182a501be43749308e8f04c64022029cb8f0416014c2608500841713e427595970f5a082c0fc87a9177e1cbc134842502122b04a078889127a3ec25dfc4c11e7113e627c8b8f83f2158227ccb8f177e59bcacb84f900a52efe2608052971f002411e826b1e86014a275c7ad0d121eb4275803a84033cf410083a903a61842583cb0726a64d343b393509177504c82a47998b460f2c5c7405b897e291202cc8bb006a14049e8805b00b208ac3cc46818b3627445df85f08b7b1eb43d286810b792f0e8f384a926391ab695991df05fe4bea226c1990d5a0d5a06cc0d92c2902de22680b7089d2efe39085bc836b06d490f4bb59cc200ea5c1cd8518ba2a7466a826f002e2e7a183c04f01be0c1a5afc5c116a31674b704b378efa047a4e2c5a3138a5f4c2ed811e95bf01445664ad195a24ce2245c0ed09152b5e1a9960c95a32b44961826322765a648cd80eb002e3fbc5368a3295a32b5c9a182652682098c89d802d15a12b5e730933c95a3264c96146238b2e188a4c9c6690b1e005c4c9856d0c452ac600b95ae9503025c6324a6d84c611b2510c0170fa1280e21f87612b1527ee021870688872b5c22192088077099401d49ad888a0cca47fc77f11fe25be3a587490d05126e5c1849b156106b696b9187035a4b1a496c1d30f0d23fe457877e91831cacb0146ff918224b21e5c59d0eee18ac340867b0dfd063e1e5818e918b1e1c54b877e913f0074b319732908708f40048a028a874b4c8ed9187258e4abc48592d88a1f210c545433f847a56aa0a3c6950226051a0c9c33f28f9060610e889e82331eec375863f0186086c1d381610a862b449b5887110ea21b43ff88b903e223940c0963f010e143c08c833f00de01c40c941639bda058c6d34573812e25140f196e912ba1f242ff85728e0f12dc59440b38752592c36e80b2803f0bc4179801f0e0d0c8e19186a50b15222e00e8a2090730e2c54045e18b36278c53442b188fa17842b1879d2ea500ee12d826700750196158806490170bfcac643538b4e099413182572d32202c730823b002600540b2883906a62e6c352895486a70ebc1a94839ab560f3c33f435386a60b0c21f480b84ca) (ReplayFast.packedGroup 6 0x453c039938505ca564cacb857f137229b400091b701d628ac17e933b1afe0cbc52086bf0f0e290a039c2e500e6069c05291b7026e098c8a792f9002e03ac0a2921f2b26565c2be89b914da2e14515833109ca290414286bf2f41051605291b700e606dc9d64137826e098c8a74137826e095c9354137814a46dc13292f92762013c01492a101d639d40a240a580e6069c172826527622d6c01f825704c629b405f92f924d6453c000899101265a2c00b804f0b6a487c950939700560a940fd813717f101ce9d48263229e095c93592f9002e09949d88073276a2d6c39591b701d6126c5b5918300261fb44109069054609fc141838f116101ce97c801704c6453c12b926b05ca09949d886b314da01cc8db8001003a487c05292a105760a9451482e181ee4e6a052d48903b61f6c26282a3066a4cec834881b101501ce17286b314da4be400b8263229e095c9358265276203ac24d801d14562dac4a480a500fa020c54b939700e652ac520838f0d7e290a052c0290b6a013c11980a50fce4fa43e390692bf20434151830d05c20be499d449b805203ac04d801725422fac0a287eb014902ae80880aa818f03ac0638b5315bd123625685991f55012e25683c50d2a00ac08982370d5e080ca188957088a05dc43d87b30216012c3d3880b03121232042c5950d2a00ac222943112ae1d8c3ae887b010a21f21a3c033095a1112154c56d0bad031e02885bb2d4d02be2688476810b1abc10182130216202c0c487a70d2a044c11b84ad00660f1405783470bf6205c025848d0b622d62025c04b010a1f1a057c6ed074a057c089823700660f14431886710c2215c48e81f111d63acc05780c70b6219742fa82a90c8906560c4877310120654499853d009607c20a3c02b028d125e5e880ed01ee465a167c2cf158d1246017802b00664412246c78f124a02ba242c2171d49115e3f189f709524f02226c6010939112e3798b190ff91116529908087ff164c41343fda65a1a5495f42ad812e28ca0d4d1dd0522473a0a1c45724e9043e31f82ac809b02042cb8143078a17ec0d881a900522504311891309d21ed443d80e1280a3f4c31f867d121a07c4087804d0a790fd61d68a508163089c05843d18b2e18921e7c5931ee9014e029854a876b0ec40e241498a5e05221d5c38d2b450ac627782b086eb2a4c2a783d086b73b2459743258b1e2b3a18dcba516110b0e3d282c28573089c18d42b38f6e1aea157c1f72ae62c5214fc4070a290a06369877e838b071404b973084f72ed434442159a6634ac3e48459151d052610f8ad880331eec3da8df6801f052400c8ef90c1218dc5648777087e157c27784f306b61b7c00786a5053e246c159826a829318dc2af860902921e7c19b8b9b00322eac36784fc829318dc2af8ef90c120524b07957f01321d3c21f8a6709fa006425f842c829300641ad86371df218240078777175629d433d947f06660ae2035c3252af900961098215042e27f200cc35b0c6e55142af8ef90e06182430a95b700321e0c1b08025157a299c27a83b500e62f741d5816506922e6c32b86b1079e108c031c8930f1100962af835b003215840fb86372a8a1c0c30480250f4a2b24035809900c501ae27e87830c6e3984ac9806b0999018e4c8806280d713f430484b3096e052415f40258abe0d6c00c87830ac207dc0fa95b70c6e3be4381843f004a13f41d5834902ca2e6c32b82b3090a1ac4246806b0666077a0b2c6092c1e0a0c04c8374804b56dc2af835b00321e0c2b081f703ea07ccaa284ef0726009419b40639cc210b2012c78306923be421f86370c1209ec0318b9b0cae0acc34f86b1055e19d403584b3004a00fc21640198c6e18243ce879f0e9e2e4414094ab02ca0eac228801909de0ffc12685ce86b718dc2af8ef906b613cc27786a70e9e0eaa1adc6372a8a157c77c87030c120d6c3be877b09c615d4390888b09ea1cb42b883ab0692054435883cf0846109c2a143cf946a124400a82470d310eae23894ab02ca0dd6009869886b715840fb86371df218241ba85e10b0a17042e1857512721d3c20f8ef90c1255fc32c874f0aea17821aac471134d0d4e9eb858b04a20bd219bc6090506004cadc431d9592299c27f42e7ae3a12e2163c07923050a7e00785a30c120d4c14f42b9881609aa0f1cbab157906f609c85b6813f027c3e3417984c6398404b81e304ce01b40bc87092dea251415c8997002e4b5496381bd2592164c438967f0ffe23cc0bf88830b710ae603b82e682f305e403682b907fa41c4380850102b201e416385728573025cb748e6104ce01b4b7a89450bfe0c7412c82b8863b025c54289968573025c0f1821d0a02265c24c8159002e25741dc92d5258e49241be88730b26209c26a89090cce0ae2173c4010af60fb215cc2b91acd0b1e4488914857325346b14179812e05e44ae82c70f9105e604b82b9128a01b40bc8996837b2a7ca088dec82f3078c0de8161002e05e43e442b9812e0ae43e442c7844e025c05d810703c601b40de82b902c22514537956d06c24f6215cd64b012e5ba40f1806d037a189c15c947902b225845488547284a58ba15cc0972c965ba40de81e30c4e01b44ae821328522ac413182b882f308741bc89a102f10ae627f92d084ef2d0442789fe84d3369422e8da6840329840518b9883bf))))) (q (q (q (ReplayFast.packedGroup 6 0x406080837d180504065b58377173902ce10483ce807b02cc66a4037875a00dc01e81008167368427180b304c65bd2059c0b32de9138eb7a9471071a034411682630202095cbc244d9803a0af4b9944d588c224e2269ca611a4234d43aa8d2a899336846e888791b0902ae5328d4b1a461d5469d4009801202aa263c0092ea1130e0048680868300241a041f9801207e2259c0090f3101660048058894b0024501449d801229b21e5c0090795126e004874280930024024446d801211b2244c00918191156004845488c70024559445b8012191a092c00902490c7e004831e8573002415c436b80120daa0f5c00903d50cb6004832c814f0024053443f80121b62205c0090aa50b0e00482c287fb002427143d18012176a1e7c00913c50f3600484c8877b00243b043af80121d5a1d6c0090ddd0ea6004867a873f00243144155801205521ccc0090ae90d5e004852a85fb002426942f980121222175c009087d0b96169845d12690a16254828485230a4463242e19876028c5d7416582ca2a7214ec017180228cc1658c64852f3cdc3f0429181462f1a141c009081506d637681b5284a15920dac2132e75066e27886f9294d05160b087c510390476004857509ae09aa06dcc19183a14c42918b6b1eaa306a01dc0db226e00ec0a240db823a317431a8dd9012e2a7489980db178225b40518533071243fc6e99127084e56dc1cc40dba266025c89795451ba62b14292864b226237449ee84172a86066c02280db2cfa2e2208ed12f1baa047487f8105153a11746e9954502cb2f040518c5c823b10a48949133023a502c43d891107ae442c2c69592823b1c0c213912d1baa44bc54e84db036a11444bb8165223500ee08e8dd9226e0a0c3458a45007505160828a9d0c2a44bc0a28dd3158a1174a108dd4828b0514aa28bc0828b44cc0a290fe85070a0c6ea411da25e04745e0954501760a4208ed12f02da15841188da11676047452c8dd482db00240d3809b1ba60a4404b816d079a258462e953b1ee6374426c822d031618c46d042919ba62a74562845d1baa18d4a104145836e051488542838c3a3172102cabb1c5a117471441fb8d462ad205bc0090b361c6c2f38757114e0c7a04cd615013202da034d5db02d601a203dc07b1cc2482a03dc291221e09648ee8291221e472c14b921303f6483401c805f050601ea0fdc5b5040a4854334801703f60f3c15182a511e2474ca2883d1241e184c4f7895322c90a5e1488267221d0a46102921523ba0a441059212852309948fa4285894e0722141d211012e081490a91dd04df005c3378c64840b477400e827b23ba0814a3f898c8153005c0544205a3ba005c10287d1242108168ee921104de099c102426fa422477400b8105084e007459c8996840b2ac490941fbae1a0f3a0e3c1c7182a34841be8b98823b0474aca41b588b63752096c009138904862da88ba8117002407e8b5b08da00245ad808b007e2e8400380d103ee07fc04b95bd214a52240da857b0c52048409694432e5d04860038c14811709bc0fd826f000e022c01f8ba1024203440ff81db06ae304410287f084df565c00480fd08d9022e00480fd0116565c236408b811608160fb81fb077a03440e241fb81a2076c01f8ba1024207fc0e9826e8117022cacb81b48117034401f8ba1024208140fb81ff2b2e0024a44857b0c52510c0458bbc800f03440ff8017007e2e840fd825704b60a0c5ad8285000e42940ed812d03a620fc137d6f50c2104b61378a25025a40b452392d1099a13f2137c0d329c6511417580bb17e5001e06981fb155e03440fd8283050a095c10281f72886001c045c1d3052e0e72003c0df01a2034c07e8017007e2e840fd8283050a095c11e825b04de0c345ad8361000e022c89a85b32255022e06f808b265a47ac98092bf00561e9c0288848811716cc964400784b6095c04585f3052208dc2b592b5257e4ae4003912285230a741489137225e44ac89c9123180a39bc1e396d885230a44966429da6564cb41fe91eb26024afc60287a7078e2052148c291180a16449974291a592001e96b86671cc65ca4476802b0216072400391d8811727bc045426f86c2005c04d82eb194a34ac68b8a7304de20c4414829c811704340454285801207dc0ff86290af65222045c08b226e44d4897912b2272448c88d8c050bf60f1c73782372db1022e9668b8101160a4414291df23da16248f04291a65e4c0c2c492fa850b4b1c95784ad010a4b5a025d32d23d64a0c95f804b25ed022e2128285260e47ac9809283011600ac11a87ca850b1d4c93d92c9073e4b2a141c1fb002e0a0c12b92c4850707ec12b80d103b6005c96b829124f507ee01f9183036b03f4a4485a1001229b413541378d9a3dba075c3c9010621a2012c02511322b6a004ce61026e3e641318137001203ac2da82e5075a0ea47339681081103ae1d783a9038a03aa0a2c1a702a103ae0758fc6826f0ebc1d481c481d709947cc40ab8aea1cd2052c0df0872118c2a7843702f101ce13293b104ae098c935914f009e16d4052802b01d601cc1518e75048901ce09b92a101d6098c8a780a5005604c412b926b009e4be400b8073270a076c8db81b5015504de0758263229e09949d8825724d616d402792f9054a229442240eb84c6453c17092f8814b487c97c801704c6) (ReplayFast.packedGroup 6 0x4b32053c0f3014e063c4e0877e831f03cc31a80a681e7012caf08249299a2b4c1c7841e814f012c03c94792a8a06fc1c781c1014e03cc290818f2cce4cdc966418faa2a56ac14b859f13e103ce1b086b92cce4d9c9b292cd0cd2005c07940a7837e012c03c9545014e18dc317831d031d07060df804b11fe2f9405341bf8f0e012c03c94792a8a06fc00b8b550fa24ccc34b87d2837f4b34585953d176d063e9b18a2125a105a6326827a81ab26fc342404b809602d67308635031d012e73082570096052c03c94792a8a03543c394cd1e6a0d841c7842b086a52ac01f82bb016a0d144cf837506660ca416e93fd1eaa133426441478cce00b419240b5816a05a2083c5b5050d035603c804b28f23984adc80130b4e5a6412b8263029618bc0ee902b143e0e3cab89075179a267c5c184cd27fa06fa025c14b00f255143ad81a70e120cbc0258e6104c65a6413282572b72005406a863503ba0e3c178899f09022c2c59a8a3703b21ab206ac07928f2007440189b10c6a2f32025c1071cc207041978709029601e4a3c875b034e098c12b87470efe035444f82cd0006267c2d68b35028e076451b804a828f477c97d92b30d5a051a0eccb95005a15bc2da94eb24b1035679a82bb057e035446241c18e9e5f3a0a5d53d125a2fc421a41078bda179c3918454819b275c52489c680f3089c05d90d503ae089c05d8107019a041403c90d506ae3984069814b16523d5433f417faa8a14020bec7e308ae0a1491840e38f7a27cc10f815f0dda038c0bf88d70382290ca3c8b6b145604e40be97a50ff61acc42981d52be65d120e0c559061a08642928b6b147628ac41c836f145d05fe3de821f0381038e518817f14861ef410f81c110e2235ca08885b01c618d434341c1863228aa0bfc6ed120a28aa071c54f147e5ccc45e833f0529012600b80490412084c09d817f147a038c298855703d22354a2d81c106560c3c518417f80920cac04b82090276084c024801d002e093452782c10a62155c19c88d711aa31540ec87ff28b612c404d817f00da23f40d3836128e2126400e80170de6093419c8979187252ec3a7870305da17642a88340849b025c00e8a4f2cf10826024801713e60cac00e8a4f1841012600b824d042604ec02480e30a6207a40af8557145a2354a2d81c106c2303c19c94711849012600b8a3d1862005c04b8c95027612640d3801d02a230741048c9706622dd403d8263073a0e4c024874f07a1093600b8afd002e2bb4298801713e6025c57f87c1131e235c46f891d10ee2bac4b28af106622c04376973883b3076462983310656325c6188c1d04131eec3e741d98f8224ec07141a1803a09ea0ccc8ab012e265a091c1231be22f1429a8dd2824727a42708dd881cb0bbc072400380062d6c09141439746167453481430b15055625a8f70825312cc094414f8b4618bc1e6858a800705540a7800282ab2db40aa80310a8214fc5bb84a9036e14e4466958282db0dacbe983bd1401053eacb81228287181417c412396c6050c5b4859502da2db45bb8199029e2dfc34e847516ca231c466940b11020fc41ee943116ce00b4001809316fa000409186e2829f05b45b68b770332050c5b48b63084a053c5b3419982862da45b187670b2a05b45b684a709562dfc5b080031e862de42128b67162219a45c0416d96c6050c5b48b770ece06640aace6116fd050e0d08b7f02aa2d8c2cc8b1302da050ca9e8ea682ab05b40aa953d1e1d05b65b1814302aa06845b68b6716fe1664256816c834305540a18b630b4a2db45b38b770a8214fc55f8897116623340d0800309561f7a0d0d673097612642398b6482ab050c5b18b6d02aa108c5bf415596ee150429f8207094e22044668539036e05520ccc5410a7e081c253896682db2afca1f93f482872d8c0a1842708522dc45b38b7f082a502c43d943102ab54f400141439702005cb0785450a82109c2288c6f0f1a11c2092c2a3076904060cc838b03b103fe52e896b1e7d02c61108a068043008413d4007800e042201ec03d19aa02c460582c70d6603441d880971baa2cec62e8a9f10e221bc42b890301fe35940af8ac302020ccc394872b1a5a0ddc092823d049a0c543c8876f1bb2292c3688b9b1085049606880df097219543288b5b1cc2229c241867317fd040616380ff1aca025c6ea8b3b153e21c448e88570f861acc0808dd72c6e572c388410181a2025c6ea8b3b153e21c442b82c701fe35940af8ac318ba050c32a86510202229c09292c48287025c6ea84b90e06093496b8843156d040662e8dd50caa194419688a7156e4b5a07fc0971baa2cec54f887511b62f841248dc109721e9432a865101fe0cbc831832281ff2cec04b8dd51bae54840a18dd281633354a9080b11816041407f95ab02f2127496640ff84b20412058c03d19aa03fc60580b115c654842368101012e2584966410187620dcc06f870308a2109421b809b07664b3489292d7258e21d4508880d1782374c62e951902da18747918dea81ff00f466a952115c603441d8807700f203fc0aa82592b5612e4164892f2f0a5a2c0bc8793066a1b8c927931325724bf48f1810d05fe0ba440d88ce81630d8405882e7024902c61d8836502020d840d080b1024b04941bb837f1a990496641837b183102c611380d1016226c494b81250dc5)) (q (ReplayFast.packedGroup 6 0x478c0778207261502f649488850fca21ec45693e9005a0f1416e8257061e493c9848233015a013c834811508ce11dc20e87c700ea030c10d80bc81df4c3435991e325de4ae4240869505fe00fc0778346861f23ec12b830d20aa493a103d31303f72d6c187802e815b1f64494402f815a04c44f0930d262646340178e6125de242c2cc820710f64fa421a861504ae098c132924f153244bc98782d52cb25c1c82a90690e1a05d442c9066815b4634017872b015a398421a92ef04ae2cdc132924f0cb60b5498740ad83f64c248c6930d093e16ac09892df03ba0c8c25f843504ca4bbc96f8263225e16ac017930f217a22143f780ad164a2b5c93f432391822e7417d92b8863b128c18acf3925dd0c3e09880a72619053613292cc81df1d9cadc931080f31df402587770c6e18bc21b80992c2a0c3cb9980790b160a0c49c8a7f073207fc2118427295e0dc496d92dd23124b9c92580ef137901e6b0a830f2e6602643be804b0d961b3c3519491029a2ecc022850100f20d9c971414d8d4a1a8c36797330efa012c2118427029a4b948c48b3f02c90c3e3be804b0c6e56dc1e081f708a6113c49c801d1596109c36786a502a214040dc8b0d17310bde1d4828285e31ddc175412382462a746e98da122a23752177caa914322a8c5308a8b154e1afc3ba40918b360242174c7c12a0a545c33b42e782a20034142c28514350b6e379866c855b05443c5800c81ef1b7454681c8815302a48a0857707d902a65738a8526c6469407680f701524dc207bd2d126c603dc00b82ad15610b5e0db953d00190b4e014858f09150b36373873b0d6a1ecc06a939c854b1a441f7429791c62c7c16981ae841f13cca8040a7814e4632105c5830afa02420d1c15100f504f63df87b91c8d049647e851c8213177c078c75f2649031e0458108814b0dac1d4814e81232ed42f8405b87365b1c3ac81a3027900368fe809123ee02948b1800d084a47ea006c09123ee031c2cf80a522c62cf404891f7001a031c44a9200801b02948b1809123ee031c00681c900b64802006d2030a0a11ac203809123ee031c2cf80a522c61acc21492070ece003445a8bb50be223fc6f5400d818e02948b1809123ee16bc2e1800d04664722063d1db01220b348fb40a5812247dc05282cd23b5029605282672219029604891f7018e108c0529205013617ac8ed80ed240e19bc14b8aa4818f47ec8ed801701060da43f487cd014a4814076825b2392013c56640a5812247dc2e8812523b5024604880a5240a19c48ed40a5814a481cb4c82d7014a481cadd910d22c603b4054c5eb14650296048866f23b50246054910d014a481c1ea826704b2024490240a9814a481c8ed80f70416171c1749204814b0294b4c9162814b03c488680ed014a4814018809b23b6041406391f90152474410792070776171c21b883d239102a605482a505d1083e00b82e70c6a28fa063c0f1221a029490291db0136041400b80ed00a2083c90382db0b32072406391d105ce0f2c51f40c781e244348ed80a5240a031c174c25b23910b9e5da8a2685b703b49c7420f81360f5430a843481e3026c1ea95bb0869029607895bb014a481a078d10d01da476c00b820e814b0294886820b23b502964de861510fa228c2c985d1014a476c34580f0812347dc33391c90b6a02444a99162812347242da91f70cce476ca49856711e20a8c152945123a2232c0488846801b1094901800d23f50b5e00b91da859b0494886920523fa19c416682d70d160b6c21280f122c50b6e903858f23fa19c400b91fb103223e49fd94ed04b24722078c0f115490b5e90291fd0ce2005c214916301e20ab455242cda40a025c55891fc824b48148fe81250d162ac2092d20523fa03dc33880170852108c8b191fb01060da43f4883b05ae049416d42c9976a2d42080c22902010b1e36181c88583005c57942878d2a0bfc4ab4285850a0a1c56e42bf895a4bda15dc38b2c490a5e5da868a852b198406a428b892626d447d40b38c6e18bc0594287827605045904285827604fc5cc403782a2089c01b41ef83de1a8cba6425580021332126cbc325e5038e0718a2c84872a446b28d2d1b0a0b7c5684127824e13fa11ccaf318ce309cba18c6284131df421a408f8efa023a0fecb5b0869029e0db91e2810b4f8c2ae404b8096029c3be959712c5000e0018084832b000c0ca404d800601320f8c0030fe907a6001824283b3000c3c741c18006239a0dfc0031009063e00181f08297000c3eb40f38006204206dc0030f35035600188e4815f1de417540a78096023e5ad828a80f34c749718c3f01b5012e0a580a7009601e4a3c875b034e023c05787871e6a39841c780d50e8e5ccc96392d923b6103c95740af9cc2029c0a580f3011e012c05796990e8e150a057c0a700f251e431a9732811f052c053804b00f251e404785a71cc203cc0579733003a08e4315846303fa1722079d5a9071e583c0ee40af8296023c2d380a700965a64adc902b002200542a182f70b0e172412d82550096551496392d325b2461c8ed8543040e4ff443d84cd259e4b4445680af09f5023e0a580a7009601e4a3c87871e6a39841c780d504fe5ccc07995bd258e49ec96992d923b64b5c96a85fb0066023c33392cc81e7267c0d381ac814f029c025801d0cae193403c95452cce) (q (ReplayFast.packedGroup 6 0x18dc31785610ef60e4c2c581f305da1ac41af833b001d0d162cd83cf072e135219fd33705fa0cbc11483170bd2301a18bc58504a20cfa17ec229065e1102121d53d099d08a658e82290b4e18e43039489085908a61148263001d08a6121877b007a0ccc0678bdd0c6e18bc1a6830d2a8a0e4c73083fd06c212642a7875b0c2a15840f98611062e0bb45d287b12d32098ca9e8229126e140c17e83d925ea462c0db91de85fb21ec44093e9119a14dc992925320aa44ca121c3d30f061d247308637045354f411d8015068d00f601e86372b6e18d4198830f014a0f0419c84ff03ee038c20c8a82807b18dcadb86351cc20c3c1958331071a0e44052803d09fe14040718345174a11fc26695ef0c41017e02f8488840b1f746b341ab86e21d3c37940f78eb603da080c74b0e921a0c45740ef970e0462068c4f30abd019e1f58331014a2ed41f58633000a16140d0802f0c6a398405c84272a7a0344195806703560934120874704850346052863507d60c3c79d82632d323e7c14c40b99cc25a6421640a59cc202941f5830f01a218dca4440a59e760fac18780d1009600f4071842d00d2075435c835512b6098c5c6835680d301e422380a4807b005c0348c6516d60cacbad803d08ba02e2068d53d1e760fac73082fd025a03bc08084cf02fa08a4213847101a2005c01791e7263e4a0499192f3260a08144e78dd51bb2174c2264229825a133c0be8101128e08a40eb81dd06960cac12140ef87d604b479d83eb01a2005c017830f04ee005c14c8b0b01de26dc1ee40d1861e03421f5ce61288607dcb7a8f3b082a5bd41df85a71e760fac0d092d087d718e43be9593099e05f41f544158c0e180c316940f08290bf65da8bd50b7a181417e820a882b599c9b143eba5a2005c4d29362863f16745da83eb03f61c6c18f43f1838a4b121f5cbb5016e12ca02ac6c300a90f8610e841b1d490ed61da90f287bb0f841ee8aa887c337c41f58dab07f237d41f88dab07c21eba1f5c3eb1bea105405443eb9be20fac20e832b0151107638488c8882b37c4384845d065623221f8cdf1012e2aa41f5c4591b9a0f8e325827a87c3005c63443dd861e02a2196c57d0b0e181c53f427d8c7a1f0444d412982521c7c394832d04f904a60948b3704fb168c973959704762d6c00981dd0372464c56b827d16d5095612a842c879f170404843cb89fe02a21e3c44307d50eee2d3831e876b22fc28a43b3923e574c15542bfa65a0afc8f543ad81760002172cdab155237c41728df48733089423c438f976a3d3a1bed5b715c10d9601683dc850f5514143405386ca014a103c36d040d0dde01682d480131bdc0044369802e2daa09ec7c302790d9e10e874486cb00dc61041eb83d6162a1abc105170501662cd8058868f2e4c267416f878e05ba1a2c63709350d0656a8bd2867f15ec587405d84c6547c025939100ba1b945da84c2867301a414e419facce105c022819f0af60f8421683390f3e55e428c92732bb10ce620b93dd139607fc37d419f882e067c4bd8ba51752117c1f1847b13a210aa092c47d0249001e003810486470e540258392859b2dbc98e4287963a0542071d667005d02e61438bb9002e02e4071975a850f005c50940e3802e038c1658ae92b0e2fea11fcbe505d503c611f80f084bf11940bc424b82c22952101d2cb12ee49ea0d8c2cd102d000e17f8002832b1a5401883c505fe242c089834728621abc143820310f606c43d98175021606544054183861e5bd208dc16900d300dc00b80690662034619587d10d8d02e664a8c9b0236307a034c037266d014e00b93ed15fd00f600b8a4113e628ac51f8a3d27f228b201bc01d149e12e411e80372a42060a01bc703064600dca9080532c96005c0258b6b012e0a8c5798c651892318c0af87c329f200f4034866280a7592c04b801700da099c1318af318ca312463193db0f865d1a024c6d311fd00de01b801d097208f452781830092512a01bc01715e65484024801d0972092c41680d104be2674029803f174e00dc02480b884bf00dc0248227017301a4b2580170de6172a034c01d0972005c0828865012e265c23280b900d1012613182670e06005cb8b8a80806f034401b82a3007a007425c8703002e0ce4ada8b6b0276097ca25801716d604ecb258049067d097e12f800c8093037c913804900190cfe04b8c9518aa5d3c64e4339812e005c133826306535c5c6324323802e00745278c2683db1ee40f68770863b2d6c24e431585be07a2187c263093a0a265ad8104840f06246ba41fb872e53fa0a6c017005d03be6fb8def179246e46f940bd8ea2336a017c02f2615029e0258638805f029c01780ef13f202f2017c9fb005d029e144802f829a126407780bd029a130496690a5261a478c053802e829b07ec989930901de3ce497784a1017b02f40a6930e83f74c240fd9597063a478a0fdd2cd062a03bc1ea80bd04ca4c3a077c263259902f689780bd23c603bc95c92cd00864bbc494859304ae493c056804f020e0c3420e95ef01be141c0008aaa81df02f48f1912f259a07ec077931283f7478c97789290b264c2ca9e93110d2a010c440890110f622b43839309261a59ec28584d10e1213fcadb8257020e493a077c0c9261502f609880bd01de4b3205ed12f259a4bbc05e81fb261502f605e931281df) (ReplayFast.packedGroup 6 0x56e4008817d03d6135c01081de82fb078c27e8501087e15845cd81f50d4613b2094c3e528460a14094415d804202a20aac479073206ea018c38f176a3984010815d006e196c8c392c7006205520b8c77709ad05ae01b802e82bb2ed41f18021155e1b920aad2c925aa26a4963401b803605ac201411b891e08fa044c15b02ba1f5201bc0370342022499b408d9bea012c5e34089834205c4160811b002e05540cc808d02fa51fc1c6838b18ce309c5b5808918d102360aa819902e20b0400b8c3b011a0da400b8a3318ce0c44613408d802e012c0464199823645cc0be41718236237419583c302e105f600b8c6282ab005c60a411b82fa05542a79667002e0a745798c6702362374257417d802e30544b881550a9e599c00b829d18ca2bcc5b588dd0f8226546134155802e0a7460a8c6515e656ac5f08c272b6e1f4463181550f8225c44ca8b6a82e35d6c6f6416985f612320b3c9210cf1059637c81ee82ab08f400b829d049208e20a7c0210dc905367308b8c825b0dc49624037806e060c0e24129838e01ea093d60f054d037609f82c6817b161c35086a516e50296049840481330c7c5da8e61086a10ac04987270416026421080a5081650ea04ccbb501321c9c1cb8b5f0b3a1352052c727176a07ea04cc5d10e4e02645da82c9014a037405e81271bda371c55182cb039e335a093c0171466005c63286b32e46157205ecdcb1be62a9c6f781cf017903760528bb516be1c9c04c820b1cc20c7c35985d1086e10d4215840701261084bdb80dd1be62a9c13e8dee81bb10dcb3380170c4e04a4093822301ba226a094c6271bda2a8c094882b0ab504a63768c30824f005c094812718c904a63768a2c824f1ef438785e51246079450b40a7886e038a052c02f059216fc0aa8bb516be1c9c04c859d2b3a049cb33409984ce0a22034c139001901962f182f880c72b2c057406192e205445e08d2d167604e4198800c80a3123c3998999047e533201ec7ff117224741f0954700a200f202dc14d18c9015e0a881af001900f63dc83a114be295c0c086eb0b223dd42d986b511da4fec44388170e7a234432080da80470ed4289850521d50086730806300420184011803d00ae18cc03280690096025c21683ad02ce09040be805a80d30084011833300c200f402b95450c66012c5da809709fe14040348be9134657ec12884cb04a901a619984ff02e2140438b847f049e0d6c12a4021804600f402b95450c66012c04b8bb506564a6c13d8067000a0084162863b0c9600bc27f8579040a581c10a9029090e0e94376904d043e0aca030c023007a015caa286330c5a2ed4031806100ce001427f8b2520521082030c065038a00f402b954500c6025c0178693042a008cb04804b0c2a0dd423c8578804700f45da809900ae18cc316804b2d320cbc198827b14b6001432480b908462c944f6842100c201a42fe85172872008c1914099866e01960b4803c80c70f8c01e405b93162caa02bc03d0c6a00f45da80970cb61854730806300ca016c1ce86f300d20cbc0d092db25ce462401882ef05aa015a034cbb50cb609ec0b4801d25b64b9c8c4803112be0b542d9924b2d464b7202dc03d00ca018c5da809706620cac13d94fd004218ec325802f042a0a64b0485790332081435f83850f660e94376836f0e26246406a873f209a016c0d282e1231101961c7803c80c700f41c7803d04f600747308bb50cb600bc2a795b70de60e7496d92e7231200c42c982d50872015e925825d09cd00f67308057061e00f499b806301c65a6409680690859018e01e830f266e09942d38e6104ae098ca9e9489005e018c8e3910b23d645848ef859302a5018e1878057007a4cdc017825701c656ac2d3823b002658343e88b0b00c65224730953d126e0994131836100ca02941a08b9f01320f1411a8271226a44e488b8593286212b42da887b15ea2e52052c61515162a8c55287c1044a2a5415081b7085a286430380a6813300bc1a0849701da16641ed9193020e45c2032cccd149a33641fc8cd680c739841318265061e015c01e9337005e2c2c3e8806325d64b6c97391270b3242f408382572495018e5fa804b13cd00f6a9e809900c61df401e4063861e015c03296670662018c27f80a501930cb472940a589be0eea04cc30f00ae0194b33833100c6140427f80a501320fdc0648a26814b015c187833106560194b3380630a0213fc13182650b4e095c11d96990c1a00540ee80a501932f5c01e40a5928e0a6417a844b09cd019602b830f067200ba031c3310149015ea9080651cc256dc03195450b46157c39580c900ae230412b8b2280af1df41b584990d9e0ccc141814f061a0fd409481c7249601ec96e805725b5019609680639cc256dc114861500c60bb4aa282630ac207dc0078065062e0bf469687891e962f046e881651aca2cec0c5950e862f13644cf42fd86c206ac3c142ed8abe018c19987250775018e114832f05fa05c403182ed062e4cdc60342ed80c60bb42af82fd02e208a430a95450c6e2a0c1e9878302a20944b2881ab00d61bd43c4406385da0bf438282290c2a0d8419d95450ef62f74031433b85fa05c419d43178de620dc11594ad0a9a0eb450542ed85fa0cbc1a2831705da17a44f6833e85db05c4176833b872a0e741158a1f0a990bb60b887052a8a)))) (q (q (ReplayFast.packedGroup 6 0x34d2011c4f521b600f46f38f3b1686369c0228df500b6008c6e4404589ea1b4c0288021050225bc54d403d817e01146fa80cb163600f2022c09b017e01141588ddf2b6e1d34730935d038e034204dc0450562377c1b0809b1bea56dc3a68e6101a20a0427a86d30042046a068cb4302c2369c01b8df3068606041b381370d6621c40988b970999026e1b0803d8136032c02282b11bbe2c7401e40cbab6e011205fd545008900f66f987b31686086c4e989d5006e369c504887110ee00f2022c09b008a05aa055c0211439011606f80452ccd026e55281831b4e02ac6fa9521013502ae5528b4302d601dc09a80be8137060c6d3809b02b234d41bc8bc68137060c6d38ded02b234d45e38b43043e1f1401b83b710ea203443887ff0e9a01dc4118145013604946ef40a183120ada022c0df12f6105c0cf804520da1d341e6847d02f9016e5e382130a5a062c01b87b9017e0e04879805b10ea2a943f980c5118651340ba88a0804702fc02d8aa5043a1ee401b875b07622c6c1db88750fe62f1c43588db21de37b406580fb00de02ac050880d13a610dc7a58de70a2a008c29689e5026603aa065c0c50186372466c8f4b08a20a7c6f340ab806e02fc3dc875b07622c6c02d8aa5295202ac0628dc8817f08743dc80370eb60ec458d83b710ea203443887ff178e02fc4118d34817f08743dc80370eb60ec458d83b710ea21ac5e3809b017e379c28a8023080e185421840bf817e026c10e87b9006e1d6c1d88b1b076e21c43ff8bc701962a9407680fd1be62c740688dd51bbe04ec0b0817a81fb2f1c3ad83b11636203c45b8dd50562377a065c07708c2040a05fc21d0f7200dc3ad83b116360edc43a88db178e08646f640ab843a1ee401b875b07622c6c1db8875101a2f1c2ef8f4b1bda14cc0e195391b11029e09881750309029604581b280fb00dc730808b00022d6c4cf95bd006e5a645ad80fd0006032c19580a70eb600dc12b8263291215fcb4c95bd16b639842d6808b000200fc05581a7017e091c052839b00fa0bd419a8107021601cc8ef924d25da4a7495985b50792212a085c3c507ae21eca02810b281604340a386951016471c8e785b507dd051e89192b724f2491cb838377291e07847ad410da3da202c960410783924bec89c928724b22b440199469078a013c11a89748157000c065832b006e095c13196992b7a2d6c73085ad01160004083810d046616d40e492fb22721024a3483ff015621ea086c257291215fc73096990002041c11985b5028e0f141eb83ff172a220c35f86b51026185c8f6932717da137408682f4828f051c03940cb806e000c12b82632d3256f45ad8e610b5a022c000899f01fa041c065807325f6051e3b392f4820f495c92c876724a503f6995932d0ece4c92065c23307ae220c43d83c50b6a0ffc5ca80ab0d6a204c30b8107226d02ae1e2932f1faa197407e40a7806e000c12b808b071e076c0d08b5b1cc200dc0458001007e267c001825703b656ac4c881a7038a52242be919904c65a64ade85ad071e026c1b080a7015628dc3568bdb0b6a032c8f39469020e2cd2065cb230e122e52053c08b13222d6c7308037000200fc4cf800304ae076cad581a7038a0744a44857d2332098cade838f01360d84a618333061a2cd42698a370d5a02b45ed4003ab7a5a641c78003002e0ca2001c08b00020034a44857f0afa3984b4c838f007e2d6c96b8983258e00cc00183c32332032c05283df10f6502c0538202819749ec963898325b24b5c00681a700960e2c50a840f255e2ff49fe82f3099a577c0cb40039cc24b1c1e2808b00022d6c4c192d92d324b5cade92d5001a16b401f8361028e44941b2800310f6220443e92af120223349fd81c524f617ec06581a700962854969893f069e14ec2e9866715720fbc35b8d2881975a6496b803f011600045ad8e61130656f41918335028e4b1c1b0800d25b2449400192af038a49ec2fd85ad06ca21f49fd8881120221eca0594050a2208f401983c525aa0e7405f80a50eb601f41018325127e09e4332870b0ba60a940654147811600040068e61258e00ccb4c92d72b7a4b5412c9249017702ec017408b812e01dc0b5870301161d6c082831d03c63984095c0d3018e4b5496b81472249031e9ac826f258d022e03b81050e06022c0638077150d034e00b93db18c9031e3818077045a031c069410982be1bc406a869b062503f630b81b081a7041403bc26300ed02ee33382d480ef00dc017952102f202ec03b8267012e034c3d28a231596193c329842f03ce03f2069c4bd01a503f65f3843481a7548403b825f11ee099c39840bb80ee099c05d88f716b61cc205dd521006e00bc0bc8267017603f404d80772c96025c22987191256288c5658427045e042203bd52100ee5bd4730803704ce025c12c802f00964b5437292d701a6199c6328df3168637b45e3846912fd01deb7a807681a74b1c96a924925ae199c1ff407780ee05ac0bc80370796034c86a812b098e0b6a069c0d3006e0ae416d41e38b4252242f5405b812e016a0efca770a35077650c845d178d075e0408597009a10f20e7c03725cd0716262823a837712b400141a5806218e20c2c09b01c2075c0c2818e834356ac0714199976a00c4345417daa5e0c6a094c15d0c5e0c7c3be8777009600c4010812900f2) (q (ReplayFast.packedGroup 6 0x12c0e3800900421df49a540098062047c18f85a300425264454801b2a0200241d485711dce383c03c86f307e101e615e81f72985019e01083af26fa0d4c193405980420f0a028c45d14f2157200ec0310b4605b200dc031003a27444a3809509862f542cd8bcf028601640718e6100a2019c03c82750036256c059401b83fe3984048801b055e10b407d84ce80cf0074018809517aa182402c80e32a2a39842618067128e27440a185d112b602e408680311baa374c66a80b70c7e26cc0ef8958817300747308031128e274404a81430986090a05bc0310c2a37546e98cd504a6155431f816714fa2562059c0231472037a04ac051012a00c400e89d1039a112405c409580a200740108185155e169c03cc0310c725f4c04a4051806e007401880c901c50076025803100b2038c028801d067a0f3c22980d7020a02442e18021027618bcbe683fd051e04145b5851f037101660188017025605aa00ec0370062038c02c9615004206143178637003a1dec26b807908a60d340ff81f7073d01e6010818500b200c407196150c6e0144010807907d20f2a03cc3e70795007601880e300b258540108185003a18bc31b804b12aa0efc22981ff2f9a52bc09640598062038c01081850c5e18dcaed8f6315920bac22380b8803b18dc01880210efa0a0c17b86a5003a038c32b80790a120392028c02100a2061431b862f016605c455e4051804200c405b8101047e0074071865700a201641b0863b0ba2012c30a802301ba59240ea821103e654ec0ce88d905d2055422e8527018d067605f8cd71bca361c5a48c6281bb03741b9892681bb312466680dd0dc236920cbc26901b9061601c826a82f745740bd91ea8307199c017417fa91210cc0ce944882fb000421a417b8eca00ba0bcc6f30089058e58f89dd00f505661b88044800f001c2874155800e07720a4c00704ed051e0038154828b001c506413b800e068209ac0072c2504ce00382e480bb001c02e40e3800e038a091c007024504c6003829680f3001c03c412b800e1f42012c007004900060038000824b001c100411b800e136a086c00706e9042e0038b0a820f001c5724105800e1012081c007132100d6003803481fb001cb3340fb800e57a207bc0072c4503ae0038a6081bf001c54e40dd800e2a2a069c0071551034600389fe8197001c51940c7800e2a8205fc0071545025e0038a6a8117001c50c40778e7e1bac14a8a5e800f01dc082831d1cc21c0c0b58097000e096c063803700ee492496b83072249001e04580bf012e31941f2816b01a601dc0958007258a0e241bf8227177502fe0b5809701a629c201cc2670072028401b802f04c64b5433395b925ad02ae4c181ac81430664011409b8cce008a046c037224d016e1e295091375015e01b912480ab086c599404582a20a1403d403d806e2ae2011c0232a8a0112011cded007a008c5a1805b00ae00f40118dd50b02273469a80551be9016e0118dd51bda00dc6d38163064214bc046405598ca01546c44045807a008c02b403d80b62f1c01b80451bda00f46d3941110ea236c0118dd51686052404d405b806e01146f6803d004637542988162807b00f45e3805b1a6900f61878aa5007a01146f68361004637540258df5066213dc6f9405b808a37b401e8361004637540d38141066237cca6b80a1100d011602d803d06c2008c6ea80370662369c0228b431a6a16a41078dde808b2f1c01e805b0662369c01080231baa00dc69a80450739016e01e80231baa00dc6f98d350d82016c6fa86dd01562f1c0a0830f01ee2a948a98291232d02ae632802300b61b746fa8df31baa34d4360803d004200dc5a180dd0396074c57b80ab1e764ca4020852913f62a5c28e8de68157008c5a18df31baa34d436089d313aa00dc6d3821d120a215436486e90dce163c30d86c480b755145e38d35007a00840118dd5006e56dc6d380458876379c0479334807b011401e8bc70046016c395817e80b7016c6d3803d178e02ac69a4045807a2f1c69a804500b6369c055c0bf015637d205fc0210f0d02ae0118dd5006e0decb0f95451bd9016e0118dd51a6a2d0c09f803d178e012c6fa8331061e2a9410d80231baa37cc447832b1ad101160118dd51a6a00f45e38037009637d436e89711b4e0decb0f95011bd900f669a80210046375401b81a7028200f41bc838706da369c6fa8d89056a51fca33815123cd00f60118dd51a6a05040d381a2804734d402d8bc7008a032c01183871bea0eac05581d4804702fc01e802300b626bc01b92e4819702fc01e802300b626bc5e380371b120db497240bf819602fc01e805b178e008c5a189af006e34d48a98a04819702fc552803d00b6008c4d780370522464205fc1830089016e02d809b809637d202dcc651a6a01140118ded168600f46f38525070a0b644b88df2808b016c02580231bda369c3e28045154a00f46f38bc7031626bc4128c6480b7008c6f6803d1bce37d42928da7006e31941bf94c4808b369c0118ded007a00dc0ac89af18ca11a4a624023aa422a942af80231be600dcaa28bc72b6e369c022848510e2247445c87ff10da2d0c10b803d1bce062c1a183a1093213bc6ef816103022e1c1f09547041a297c0a5806f018a2232022d5b71b4e55145e38217004637cc01e8de7006e14b41c081ed0d7e) (ReplayFast.packedGroup 6 0x8a03ad1170a1a43fa039d1352326054c92a406b833204ea034c1991ba901960cc8c6480c7066409e4059833206ba02bc199025501560cc840c80a70664085405183320c0a026c199012d01060cc809a804f4cb43b481ce803b0664083400980520d840198bb70602095c8b08265238e47ac01c800905a600ba008c199003a012c0138e612b6e2b840ae800709de158406c81f3024e5cc4308969d0021009e730801b003a012c0528434803b00743c3801b02ba02440358e612a7a133200ec74d0f06012c01393350042006c0ae83c3096e00740cc801700a62dac5c58068804f1d34b2b851d064607cca21802126690076730933500230074010801b0b4e001c5db8a250786007cadc83232a2a0fb4008801500c6053a00ec5d104ce01041328bb70006007c12d8051004e00a400d815d003a13d4018401d8006099c2e8801d0061009e30a95070746009c026401d8332375403080df003a368402a83a1001a4b1c8c3927b293a243c14981d680a31264145894a809b015c00692c7230e49ec02680aa8083099451240339cc24bec028932d039200cc0208bb70042095c01480bb24b10106028805900ca01040148021003656e42d380072b760f0c0088015029e5454191806385860ebc1a9404180ca0b7402c83611cc24bec028932d0b26072401980410006098c12b913924b2267c18296eb015a1fdcb2c4041a50e17ec30a92fb0066465c020806301022504311843d0e8206dc8838d81292d019656881c925b2098c89c8021005201649438e6125f601449968593078a095c92c85b5133e16e4056887b05c60fba031d2fb0066465ca1e814107e501660e4801f15a2044c96c826d1cc24bec028932d0b26072401983c50042098c014913904ae4964119804f0b720b54b75970711c221ec32e8665043604fc9f487c7015a41a4060831910660aaa028c26525b1011e0cc80e28057166cac94029805200e489b402980564b5c9908bbf04ae011c92b802b0002465499592f902e600a4b83402ba5ae00ac132932a8057018c730817300724be41e292d723da44dc01585b910f64fa4039846f00b2095c92b8233009e5bac82a90690052596418682a3018646540bb805103b607a43e3808725090166730817300724be48f685b9226e01cc997846f110224047e6806500b20bfc4b4919500fa4ba2039c6b31cc205cc01c92f923da16e444287e510f64fa403183c5226e00ac7e6807324ae08cc02796eb06ee4154834802900ea1eec18686ed0546030c8ca817502ee014438981db0f8e248c9428087031d01ce12b92d680c74b5c12b806280cb01640ca40639cc205cc01c92f9226e5c1c92b4051822a044c96088fb2631011e13292d6805316d407080e901da00a402782331f9a05cc97c83c52996244c16a88e10f7621ec9f49055048a057caee8907121a215c0c79745022e01fa00fc349003e09fc46e8322802718fc06183a704465cf402886e112861d4400988d311be01bc038882f28fa247c2fd808100c606340238be280c707640a5905501122082023c0c30312061c1d940438dfa5cf43cb8c08804b0094002802100961e043a7833117ee0562012c00502021e0a004d1390602442a002c6d30da2009400280990012023c3c281f90e9a170401b81650d563ce416640058da208ec01286d3009600540238043000a1be438e96e500e500160218047004a019436586d100ee02bc5cd80630efa011c00280390e5605fa03bc043008e005436586d100ee1c7403c82f1174a001a03cc0470086009400a86d30d961e143a68495006e033203bc0250da6012c00487850f4201ce1428a7a80cb00dc12640258da6009403283d100960b9a032c6d10d962e940038025011e1e12002c6cb0da2268c0328004804b1b4c696807310be21b43a787790da6018402580b502a200940428dd500ee1f0c03d8131076d01ce3a6874f0ef21ce4369806100960544042807700f601e403980b5012a054403d8131065e4b1204ac99b165902160a8816280f32cc409c8bb080ef0d8c1bc8bb080e7081c6cb8bd880cf06ec02cc03302d100c601883fc80ab088402a4045804201ca01dc599059d008e0148e5c803b00dc01d401388ba021407c400f82d6008403c800702ba00c4009800f008a008c69684f50039008e01286f30062008c0ae80591b56368459987ab0f6a13bc27a8da31b520b44b6740598062008c0ae80210c2a1f0c02c84791bb22f2c5a384ef170e378a02cc059167613d45a2405985ce13bc27a8de1037a2f22022c6f30062008c0ae86150216065c09181330f86051c09a84f10292011422e8bc506ba3772022c08b11d202fa00ec023003203ac69c8d2d1a4234dc52e8f4b09de0e84438886d1a6234bc48e8076802700dc00380310c2a004c0758d39021634841108f4b1a6214a44f690ea802712640078261073a0112007d5450035001e018816b002603dc0a280fd001e185402c8107000e1b2423c822101a1004e0b5803101fa003c0ae84f52a8a0a1c5f38145050a008c08381c90d86046a007c01b0ac207d40f98637003a56dcaa28e6100625a64adc83ed0022004c00a800f0cfe0f4c0ab83930c2223ec0678066803b1ddc0ae85a3004256e41f6811d002210045eb801c81230084a9e83c680f30f0c00d401d8b4604a400e40098012016400d40098012))) (q (ReplayFast.packedGroup 6 0x1acc014802f0ac256dc1088d210f7e2154011866700da016436a4033802e00a40258069173a56dc1be82131a421acc0028d3703062152015c009002e014c017401d803a012c00b918f16b6053200ec0090096049200ac01d000a12cc00a402780ba00ac016401d8012005c0258e61112634b40ae8007003613d42b081f7003318dc02a8015807200b2004c04b002a00441428008802b39845ad8209097a005c00a831f004d005600484bd1cc22d6c00b80290032095c55683c50b2e124400a83db10f60074958808d2312492c11b81130b8e013c04f401d802e0bec14d918480332d6c14640158b5608ec00a95a32dd90026025801d001a012c3ad8017004200f401480190022002400b80a5020606a2004c017004200a401985950012458457c807b04c60994730801f221628dc8ef91d9217a08dc34a888110fa21fc48093fb28a200fc034861f0d820aa201fc01723be00a42ca861900b6174c4cf893e8033005c0108029007a1d6c3598265007e47ac00c91610526098c730830b2216305c8ef8257109a0c948e3882f0b8e51f4aa54019807a008401f801900f500fe00b802905362d6c8b0403d80960076acb801c807702a4006804b2846007600881508033012c0524001968e006401c8d39007a37c40698037007e2f2c09c8c692216028c00090fe803300f46f880d3003a030c01d8dab1a7201046f580191b1a06441e180d304360cac1988d6d062a37da00cc0411bd6007401d8dab1a72034c06180a10c7e0e9c10d804306560cc46b68df700321bb40af8319106607040df947d0e72062c13682bb1795010e0208deb003a00ec6d58d39007a37c406980c3074e086c05489cd17960b9c09c818b09de07c40b08de28083007401d8dab1a7201046c68043015227345e582e70272003425b9656808734e4069821b01420cac1988d6d1bee006418c883328fa09b41ac4041803a00ec6d58d3901a6030c050863f074e086c020832b066235b46fb80190dda0b7c18c81e91066064c0e04041807a0f0c6f8403b806e028400e863f01a62974436882f123e21c442b936b0f860e9c10d89db13b2010458289890b1e16d42fd803b0e12048408496b6808334e406980a114ba21d440688710ffe00f46f880ed00820d84411806280830ec401e8df10076551458e8178807734e4050801d01a600f46f889db13b237dc0778de3007613bc2af403b9a72034c10d80a10f8629744388df7063235b401b801d0c7e21b4417891f047a276c4ec80ef1bc6104416e88511bb22a4409f8308803b034c10d80a119ba01046d587c314ba21c4021801d1a7200ec6fb831917c235b2021c0411b5633740218df71a7200ee05087c3007a37c401b803b1ada057c09b881d027e2f2c86d8dd8807700f46f880a1006e0cbc40f80a91bc613d401d8dd8808702840208dab007a37c401b87950086018e01f8bca8087069c06980a1008236ac52e8875101a21c43ff87c319ba01c410d89d91a721bcc40e882306322e1c0ad809d1ada05bc07f8be11b99010666e80d300de086c01e8df113b62764050803704622374b248d6d288600fc6fb8019074a1bb40af8021179634e40148139036a0c64bd2812f0ba6175432e81c10d6e09cc7c4403d9a72010c01e8331168e034c050845d0a9e59244b881f517960b9c03181391bd6066c0204045aa2a011a01ec0a101a6117401e8daa808701146b68df70142034c22e854f006e010c66e806b047a5d0c5a340439bee028431f86ed074a1f04069845d0446276c4ec80370826010c370894311ae234c2e985d5123a035438985f70d2223ba022c0d3014211746fb841311be21dc469882f044600dca0880431b56174419588dd19ba030c022810e80c70284069852718d254b41c18d388083378c6f8894f014100fe025803f008237da026c5d1008b08f40c24041ab6e012c6d58037005e012c069804b009a028401f8063006e08741dc8871123a215c0d380411ada057c8338b4b122e295420786671cc20114963404180960134050950113b2276c020803f00c600dc10e83b910da20bc438891d034e2f8466e81190186043c6f1823d09de26d46ec802110ba00a433387148083012c01f8063009a00dc11580a101a6007410e83b910e6242443a889d0fe621c445c83a113b627646e680c5289a03fc58b855b14c602c4038806f0baa174c2fc80a7010601040b7815b14a901360258b46808305840c0963f28ee295201fc04b168e56dc6d590db1bb2028401b8d390076083c6f1403b827e092a005c263001500b601b80278016169c013802f1cc210b430381a500964b4ca4e918705ae022a013d699004702840058a71005d002e0178021005201040058e6125ed002e0108029005e165c00591350046095c0394023805e00840148597122622044668901110a1fe40168fc507aa2d6c0008257265a0afc8f5925500ce5c1cb2c92bf01ea039c0ba80230cbe19ac22e8027039e029403e81a70a7603c2013c30102221da422280f30d221a3c06d4023800247ac1ea82bf265a00840148023039e009c180803a804700fc03e81c5158e17ec941400b805e0084014866704ae002c5ad80010046445c420910a804700b41bb832524b201f43b4924a801700bc333859700ea42f40168377110a21f419291710fde4fec07685c5271e10e4026800b2b1e) (q (ReplayFast.packedGroup 4 0xefc5b580030a66450c00383bf0eb60e6c00383bf0032011c0118027003e0d441de8a24801b001c0008afd001a04e4a508b6a8017028400082cb0015004e0038c99004216045b5400b80ca015c6318985130e004c5794007806e001c132800b000f000400e80072a8a0b6a011c045004500a646e8022804f195c011402580ae1b1a00ac45d0aba236c00a402182720082011c0011801008605480190019007602b86a88033009c5df817c802f0e340124015859618fc41a890d123e013433e400f80023052004c0052669001eaa295b7000e2b8473081fd000f5514003802105cd001e00380090efa18dc010856103ee157c730875b093213d42778031001e1354227868d006e109c963802700224b645078444801f1dec02f802c801315840fb80250012006400340098abe00242b081f71cc210ac21a943b0f0a190c3c380930c1e114c3a580990dae0fec01a803700450026012855f2b6e55140a8800f00f6002432187872b46116c0bd80508013009431b82fd06e206ac00480bd0dbd003eaa282848013168c0038657094900060008009001d000600b80290012000430e80a08013002459080150012012c015802f003a13d42778d37002e56dc1be8d210d660604697402f9cc2002400a802b0066012c0a88017112609340028d370132) (ReplayFast.packedGroup 3 0x215840008231000d000600080cb000e0004001832b000a0092001c0a1000e00040028003001e00243e0845d0aba005446b802910a22eb402583bf071a0ab401d8b6b06c2004409c86b312fa0c12004c00100262bf2002c0a1000e0004002845d0f820cc44b88b6b0006003c00d80150aba00a446a945b00122c0c024801700c225e45774009800e0efc1b080a100021f0400d899512a230dc0048c2e800b0004003833112e2000c0078c99000a00441564003800e000400580a90002001c001800b86560cc401240038002001c0058029004a001c000800f0032002c006803912e2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37262 : (runProg 6 (evenMask 217) (s37262,get4 s37262 0) p37262).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1.H1 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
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
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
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
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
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
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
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
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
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
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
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
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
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
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1238 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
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
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1295 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1307 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1466 := (m.upC 28 0 [24, 12, 60] (by decide))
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
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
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
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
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
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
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
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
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
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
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
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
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
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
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
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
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
  have Z2468 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2470 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2513 := (m.upC 48 0 [49, 16] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2520 := (m.upC 48 0 [52, 16] (by decide))
  have Z2521 := (m.upC 48 0 [56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [56, 16] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [49, 50] (by decide))
  have Z2526 := (m.upC 48 1 [49, 52] (by decide))
  have Z2527 := (m.upC 48 1 [49, 56] (by decide))
  have Z2528 := (m.upC 48 1 [49, 32] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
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
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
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
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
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
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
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
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2929 := (m.upC 56 0 [60, 48, 40] (by decide))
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
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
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
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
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
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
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
  have Z3177 := (m.sepC 61 (by decide))
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3191 := (m.upC 61 0 [63, 53, 45] (by decide))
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
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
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
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3985 := (m.poolC true [7, 21] [16] 0 0 (by decide))
  have Z3987 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3993 := (m.poolC true [7, 25] [16] 0 0 (by decide))
  have Z3995 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4037 := (m.poolC true [7, 55] [16] 0 0 (by decide))
  have Z4039 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4133 := (m.poolC true [13, 25] [16] 0 0 (by decide))
  have Z4135 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4257 := (m.poolC true [21, 25] [16] 0 0 (by decide))
  have Z4259 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4260 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4273 := (m.poolC true [21, 35] [16] 0 0 (by decide))
  have Z4275 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4305 := (m.poolC true [21, 59] [16] 0 0 (by decide))
  have Z4307 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4316 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4341 := (m.poolC true [22, 41] [16] 0 0 (by decide))
  have Z4343 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4383 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4393 := (m.poolC true [25, 41] [16] 0 0 (by decide))
  have Z4395 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4405 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4407 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4409 := (m.poolC true [25, 55] [16] 0 0 (by decide))
  have Z4411 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4412 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4561 := (m.poolC true [35, 41] [16] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4577 := (m.poolC true [35, 55] [16] 0 0 (by decide))
  have Z4579 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4585 := (m.poolC true [35, 61] [16] 0 0 (by decide))
  have Z4587 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4669 := (m.poolC true [41, 61] [16] 0 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4731 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 26, 44] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 22, 44] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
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
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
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
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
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
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5882 := (m.poolC false [9] [30, 46] 0 1 (by decide))
  have Z5883 := (m.poolC false [9] [30, 46] 1 0 (by decide))
  have Z5899 := (m.poolC false [23] [30, 46] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5935 := (m.poolC false [43] [30, 46] 1 0 (by decide))
  have Z5942 := (m.poolC false [51] [30, 46] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5975 := (m.poolC false [3, 23] [46] 0 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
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
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6044 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6047 := (m.poolC false [5, 23] [46] 0 0 (by decide))
  have Z6048 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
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
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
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
  have Z6116 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6123 := (m.poolC false [9, 27] [46] 0 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6240 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6249 := (m.poolC false [18, 29] [30] 0 0 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6291 := (m.poolC false [18, 57] [46] 0 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6296 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6322 := (m.poolC false [20, 39] [30] 1 0 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6324 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6331 := (m.poolC false [20, 43] [46] 0 0 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6335 := (m.poolC false [20, 45] [46] 0 0 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6343 := (m.poolC false [20, 53] [46] 0 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6352 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6356 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6360 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [23, 34] [30] 1 0 (by decide))
  have Z6367 := (m.poolC false [23, 34] [46] 0 0 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6371 := (m.poolC false [23, 36] [46] 0 0 (by decide))
  have Z6372 := (m.poolC false [23, 36] [46] 0 1 (by decide))
  have Z6374 := (m.poolC false [23, 39] [30] 1 0 (by decide))
  have Z6375 := (m.poolC false [23, 39] [46] 0 0 (by decide))
  have Z6376 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6379 := (m.poolC false [23, 40] [46] 0 0 (by decide))
  have Z6380 := (m.poolC false [23, 40] [46] 0 1 (by decide))
  have Z6382 := (m.poolC false [23, 43] [30] 1 0 (by decide))
  have Z6383 := (m.poolC false [23, 43] [46] 0 0 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6387 := (m.poolC false [23, 45] [46] 0 0 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6389 := (m.poolC false [23, 51] [30] 0 0 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6391 := (m.poolC false [23, 51] [46] 0 0 (by decide))
  have Z6392 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6393 := (m.poolC false [23, 53] [30] 0 0 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6395 := (m.poolC false [23, 53] [46] 0 0 (by decide))
  have Z6396 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6397 := (m.poolC false [23, 57] [30] 0 0 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6400 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6447 := (m.poolC false [24, 57] [46] 0 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6468 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [27, 45] [30] 1 0 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6491 := (m.poolC false [27, 57] [46] 0 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6508 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 39] [30] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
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
  have Z6574 := (m.poolC false [34, 39] [30] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 39] [30] 1 0 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6610 := (m.poolC false [36, 43] [30] 1 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6635 := (m.poolC false [39, 43] [46] 0 0 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6642 := (m.poolC false [39, 51] [30] 1 0 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6646 := (m.poolC false [39, 53] [30] 1 0 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [30] 1 0 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6678 := (m.poolC false [43, 51] [30] 1 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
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
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [18, 20, 43] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [18, 29, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [20, 43, 57] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [23, 24, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [23, 24, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [23, 24, 43] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [23, 24, 45] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [23, 27, 40] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [23, 29, 40] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [23, 40, 43] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [23, 40, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h28 h36 h44 h76 h82 h84 h86 h88 h90 h100 h102 h104 h110 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u18 := (R u82 Z864 82)
  have u20 := (R u84 Z970 84)
  have u38 := (R u102 Z1924 102)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u81 := (R u113 (R u82 (R u65 Z847 65) 82) 113)
  have good : Claims4 f s37262 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3437,(R (R Z6468 u28 28) u104 104),(R u1 Z3 1)⟩,⟨(R u79 Z749 79),(R Z4743 u76 76),(R (R Z7113 u28 28) u44 44),(R u79 Z749 79)⟩,⟨(R Z1814 u100 100),(R (R (R Z5317 u36 36) u86 86) u100 100),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u49 Z2719 49),Z5821,(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨(R u1 Z200 1),Z3637,(R Z6612 u44 44),(R u1 Z200 1)⟩,⟨(R (R Z1071 u81 81) u86 86),Z4844,(R (R Z7406 u44 44) u88 88),(R (R Z1071 u81 81) u86 86)⟩,⟨Z2113,(R Z5401 u86 86),Z2113,Z2113⟩,⟨Z2886,Z5999,Z2886,Z2886⟩⟩,⟨⟨(R Z400 u88 88),Z3820,(R Z6719 u28 28),(R Z400 u88 88)⟩,⟨Z1307,(R (R Z4950 u76 76) u86 86),(R Z7536 u88 88),Z1307⟩,⟨(R (R Z2294 u76 76) u100 100),Z5504,(R (R Z2294 u76 76) u100 100),(R (R Z2294 u76 76) u100 100)⟩,⟨(R u127 Z3061 127),Z6120,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R (R Z590 u28 28) u44 44),(R Z4268 u86 86),Z6943,(R (R Z590 u28 28) u44 44)⟩,⟨Z1516,Z5090,(R Z7690 u104 104),Z1516⟩,⟨(R u113 Z2528 113),Z5659,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R Z3225 u128 128),(R Z6332 u44 44),(R Z3225 u128 128),(R Z3225 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3505,(R Z6514 u44 44),(R u65 Z30 65)⟩,⟨(R u15 Z766 15),Z4764,Z7136,(R u15 Z766 15)⟩,⟨Z1923,(R (R Z5339 u86 86) u90 90),Z1923,Z1923⟩,⟨Z2775,Z5844,Z2775,Z2775⟩⟩,⟨⟨Z258,Z3689,(R Z6642 u104 104),Z258⟩,⟨(R Z1102 u18 18),(R (R Z4863 u36 36) u100 100),Z7451,(R Z1102 u18 18)⟩,⟨Z2144,(R Z5418 u90 90),Z2144,Z2144⟩,⟨(R u113 Z2943 113),Z6027,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u65 Z440 65),Z3862,Z6791,(R u65 Z440 65)⟩,⟨Z1388,(R (R (R (R Z4969 u36 36) u76 76) u90 90) u100 100),(R (R Z7559 u44 44) u88 88),Z1388⟩,⟨Z2347,(R (R (R Z5532 u36 36) u90 90) u100 100),Z2347,Z2347⟩,⟨Z3105,(R Z6155 u110 110),Z3105,Z3105⟩⟩,⟨⟨(R u79 Z658 79),Z4341,(R Z6973 u28 28),(R u79 Z658 79)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z5111 u90 90),(R Z7755 u110 110),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 (R u82 Z2571 82) 113),(R (R Z5710 u36 36) u100 100),(R u113 (R u82 Z2571 82) 113),(R u113 (R u82 Z2571 82) 113)⟩,⟨(R u127 Z3255 127),(R Z6362 u88 88),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3551,(R Z6551 u44 44),(R u65 Z68 65)⟩,⟨Z936,(R Z4797 u86 86),Z7296,Z936⟩,⟨Z1998,(R Z5359 u86 86),Z1998,Z1998⟩,⟨(R u63 Z2820 63),Z5867,(R u63 Z2820 63),(R u63 Z2820 63)⟩⟩,⟨⟨(R u15 Z302 15),Z3737,Z6668,(R u15 Z302 15)⟩,⟨Z1184,Z4892,(R Z7499 u88 88),Z1184⟩,⟨Z2177,Z5442,Z2177,Z2177⟩,⟨Z2981,Z6063,Z2981,Z2981⟩⟩,⟨⟨Z478,Z3886,(R (R Z6824 u28 28) u44 44),Z478⟩,⟨Z1468,(R (R (R Z5017 u36 36) u76 76) u100 100),Z7631,Z1468⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z5562 u90 90),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u63 Z3128 63),Z6249,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z694,(R Z4412 u90 90),(R Z7030 u44 44),Z694⟩,⟨(R (R Z1656 u88 88) u128 128),(R (R Z5150 u36 36) u100 100),(R (R Z7845 u44 44) u110 110),(R (R Z1656 u88 88) u128 128)⟩,⟨(R u113 Z2623 113),(R (R Z5761 u36 36) u100 100),(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨(R u63 Z3272 63),(R (R Z6387 u88 88) u110 110),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3591,Z6580,(R u65 Z126 65)⟩,⟨(R u84 Z1006 84),(R (R (R Z4816 u36 36) u90 90) u100 100),Z7344,(R u84 Z1006 84)⟩,⟨(R (R Z2052 u36 36) u38 38),(R (R (R Z5377 u36 36) u86 86) u100 100),(R (R Z2052 u36 36) u38 38),(R (R Z2052 u36 36) u38 38)⟩,⟨Z2865,Z5968,Z2865,Z2865⟩⟩,⟨⟨Z354,Z3765,(R Z6692 u110 110),Z354⟩,⟨Z1238,(R Z4916 u76 76),(R Z7516 u88 88),Z1238⟩,⟨Z2224,Z5483,Z2224,Z2224⟩,⟨(R Z3016 u90 90),(R Z6084 u44 44),(R Z3016 u90 90),(R Z3016 u90 90)⟩⟩,⟨⟨(R u15 Z519 15),Z4044,(R Z6887 u88 88),(R u15 Z519 15)⟩,⟨Z1500,(R Z5073 u86 86),(R (R Z7662 u28 28) u44 44),Z1500⟩,⟨(R (R (R Z2504 u104 104) u110 110) u128 128),(R (R Z5598 u36 36) u100 100),(R (R (R Z2504 u104 104) u110 110) u128 128),(R (R (R Z2504 u104 104) u110 110) u128 128)⟩,⟨Z3185,(R Z6294 u88 88),Z3185,Z3185⟩⟩,⟨⟨(R u15 Z726 15),Z4660,(R Z7086 u88 88),(R u15 Z726 15)⟩,⟨(R u102 Z1755 102),Z5177,(R u102 Z1755 102),(R u102 Z1755 102)⟩,⟨(R (R Z2673 u20 20) u36 36),(R (R Z5777 u36 36) u100 100),(R (R Z2673 u20 20) u36 36),(R (R Z2673 u20 20) u36 36)⟩,⟨Z3355,Z6410,Z3355,Z3355⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3452,(R (R Z6478 u28 28) u110 110),(R u1 Z7 1)⟩,⟨(R u79 Z753 79),(R Z4749 u76 76),(R Z7117 u28 28),(R u79 Z753 79)⟩,⟨Z1885,(R Z5324 u86 86),Z1885,Z1885⟩,⟨(R u113 Z2733 113),Z5828,(R u113 Z2733 113),(R u113 Z2733 113)⟩⟩,⟨⟨(R u1 Z212 1),Z3644,Z6620,(R u1 Z212 1)⟩,⟨Z1078,Z4848,Z7412,Z1078⟩,⟨Z2121,(R Z5405 u86 86),Z2121,Z2121⟩,⟨(R (R (R Z2910 u88 88) u104 104) u128 128),(R Z6004 u104 104),(R (R (R Z2910 u88 88) u104 104) u128 128),(R (R (R Z2910 u88 88) u104 104) u128 128)⟩⟩,⟨⟨(R (R Z404 u88 88) u104 104),Z3829,Z6729,(R (R Z404 u88 88) u104 104)⟩,⟨(R (R Z1312 u18 18) u28 28),(R Z4954 u76 76),(R (R Z7546 u88 88) u104 104),(R (R Z1312 u18 18) u28 28)⟩,⟨Z2302,Z5508,Z2302,Z2302⟩,⟨Z3071,Z6131,Z3071,Z3071⟩⟩,⟨⟨(R u15 Z621 15),(R (R (R Z4276 u36 36) u86 86) u100 100),(R Z6948 u88 88),(R u15 Z621 15)⟩,⟨Z1520,Z5097,(R Z7716 u104 104),Z1520⟩,⟨(R u113 Z2537 113),(R (R Z5669 u36 36) u100 100),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨(R u63 Z3232 63),Z6340,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3528,Z6528,(R u1 Z36 1)⟩,⟨(R u79 Z787 79),(R Z4784 u86 86),(R Z7157 u104 104),(R u79 Z787 79)⟩,⟨(R u102 Z1969 102),(R Z5344 u86 86),(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨(R Z2779 u38 38),Z5848,(R Z2779 u38 38),(R Z2779 u38 38)⟩⟩,⟨⟨(R Z270 u38 38),Z3694,(R Z6647 u104 104),(R Z270 u38 38)⟩,⟨Z1148,(R (R Z4867 u36 36) u100 100),(R Z7482 u44 44),Z1148⟩,⟨Z2154,(R Z5424 u90 90),Z2154,Z2154⟩,⟨(R u113 Z2953 113),Z6032,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u65 Z449 65),Z3868,(R Z6796 u88 88),(R u65 Z449 65)⟩,⟨Z1393,(R (R Z4978 u76 76) u90 90),(R (R Z7563 u88 88) u110 110),Z1393⟩,⟨Z2354,(R Z5541 u90 90),Z2354,Z2354⟩,⟨Z3112,Z6163,Z3112,Z3112⟩⟩,⟨⟨Z676,Z4364,(R Z6979 u28 28),Z676⟩,⟨(R u127 (R u79 Z1589 79) 127),Z5122,(R Z7761 u44 44),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u113 Z2575 113),(R (R Z5715 u36 36) u100 100),(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨(R u127 Z3259 127),(R Z6367 u88 88),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩⟩,⟨⟨⟨Z88,Z3560,Z6558,Z88⟩,⟨(R u84 Z948 84),Z4801,(R (R Z7308 u28 28) u88 88),(R u84 Z948 84)⟩,⟨Z2016,(R (R (R Z5363 u36 36) u86 86) u100 100),Z2016,Z2016⟩,⟨(R u127 Z2837 127),Z5882,(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R u15 Z318 15),Z3743,(R (R Z6675 u44 44) u110 110),(R u15 Z318 15)⟩,⟨Z1191,Z4897,(R (R Z7503 u28 28) u88 88),Z1191⟩,⟨(R Z2184 u110 110),Z5452,(R Z2184 u110 110),(R Z2184 u110 110)⟩,⟨Z2990,Z6068,Z2990,Z2990⟩⟩,⟨⟨Z492,(R Z3987 u86 86),(R Z6832 u104 104),Z492⟩,⟨Z1478,(R Z5030 u76 76),(R (R Z7636 u28 28) u104 104),Z1478⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z5568 u90 90),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u127 Z3151 127),Z6264,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨Z702,Z4456,(R Z7056 u28 28),Z702⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5155 u36 36) u100 100),(R Z7850 u110 110),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2634 113),(R (R Z5765 u36 36) u100 100),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3318,(R Z6391 u88 88),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3596,Z6590,(R u65 Z130 65)⟩,⟨(R u84 Z1016 84),(R Z4822 u90 90),Z7351,(R u84 Z1016 84)⟩,⟨(R (R Z2056 u36 36) u38 38),(R (R (R Z5381 u36 36) u86 86) u100 100),(R (R Z2056 u36 36) u38 38),(R (R Z2056 u36 36) u38 38)⟩,⟨Z2872,(R Z5975 u88 88),Z2872,Z2872⟩⟩,⟨⟨Z364,Z3773,(R Z6700 u110 110),Z364⟩,⟨Z1260,(R (R Z4937 u76 76) u86 86),(R Z7520 u88 88),Z1260⟩,⟨Z2238,Z5487,Z2238,Z2238⟩,⟨(R u63 Z3023 63),Z6091,(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨(R u79 Z550 79),(R (R (R Z4084 u36 36) u76 76) u100 100),(R Z6897 u110 110),(R u79 Z550 79)⟩,⟨Z1504,(R Z5077 u86 86),(R (R Z7672 u28 28) u104 104),Z1504⟩,⟨(R u49 Z2511 49),(R (R Z5614 u36 36) u100 100),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3195,Z6306,Z3195,Z3195⟩⟩,⟨⟨(R u15 Z731 15),Z4708,(R (R Z7091 u88 88) u110 110),(R u15 Z731 15)⟩,⟨Z1782,Z5184,Z1782,Z1782⟩,⟨Z2684,(R (R Z5781 u36 36) u100 100),Z2684,Z2684⟩,⟨Z3373,Z6438,Z3373,Z3373⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3460,(R Z6486 u28 28),(R u65 Z19 65)⟩,⟨Z758,(R Z4754 u90 90),(R Z7121 u104 104),Z758⟩,⟨(R Z1894 u38 38),(R (R Z5328 u86 86) u90 90),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u113 Z2744 113),Z5832,(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R u65 Z226 65),Z3661,Z6627,(R u65 Z226 65)⟩,⟨Z1085,Z4854,(R Z7432 u28 28),Z1085⟩,⟨Z2131,(R Z5410 u86 86),Z2131,Z2131⟩,⟨(R u49 Z2917 49),(R Z6015 u110 110),(R u49 Z2917 49),(R u49 Z2917 49)⟩⟩,⟨⟨(R u1 Z411 1),Z3842,(R Z6743 u44 44),(R u1 Z411 1)⟩,⟨(R Z1363 u28 28),(R Z4959 u76 76),(R (R Z7550 u88 88) u104 104),(R Z1363 u28 28)⟩,⟨Z2315,(R Z5517 u90 90),Z2315,Z2315⟩,⟨(R Z3093 u28 28),Z6140,(R Z3093 u28 28),(R Z3093 u28 28)⟩⟩,⟨⟨(R u15 Z634 15),(R Z4300 u86 86),(R (R Z6955 u88 88) u110 110),(R u15 Z634 15)⟩,⟨Z1542,Z5101,(R Z7729 u110 110),Z1542⟩,⟨(R u49 Z2543 49),Z5690,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨(R u63 Z3237 63),Z6346,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3538,Z6536,(R u1 Z42 1)⟩,⟨(R u79 Z794 79),(R Z4788 u86 86),(R (R Z7163 u44 44) u110 110),(R u79 Z794 79)⟩,⟨(R (R (R u102 Z1974 102) u104 104) u110 110),(R Z5348 u86 86),(R (R (R u102 Z1974 102) u104 104) u110 110),(R (R (R u102 Z1974 102) u104 104) u110 110)⟩,⟨Z2790,Z5853,Z2790,Z2790⟩⟩,⟨⟨Z275,Z3701,(R Z6654 u44 44),Z275⟩,⟨Z1167,Z4880,(R Z7490 u88 88),Z1167⟩,⟨(R Z2162 u44 44),(R Z5430 u90 90),(R Z2162 u44 44),(R Z2162 u44 44)⟩,⟨Z2961,Z6043,Z2961,Z2961⟩⟩,⟨⟨Z459,Z3876,(R (R Z6801 u44 44) u88 88),Z459⟩,⟨(R u84 Z1438 84),(R Z4995 u76 76),(R Z7567 u28 28),(R u84 Z1438 84)⟩,⟨Z2361,(R (R (R Z5546 u36 36) u90 90) u100 100),Z2361,Z2361⟩,⟨(R Z3119 u128 128),Z6234,(R Z3119 u128 128),(R Z3119 u128 128)⟩⟩,⟨⟨Z682,(R (R (R Z4384 u36 36) u90 90) u100 100),(R Z6985 u104 104),Z682⟩,⟨Z1606,Z5131,Z7766,Z1606⟩,⟨(R u49 Z2595 49),Z5733,(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨(R (R u127 Z3263 127) u128 128),(R (R Z6374 u88 88) u104 104),(R (R u127 Z3263 127) u128 128),(R (R u127 Z3263 127) u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3566,Z6563,(R u1 Z92 1)⟩,⟨(R u84 Z952 84),Z4808,(R (R Z7315 u44 44) u88 88),(R u84 Z952 84)⟩,⟨(R Z2027 u104 104),(R Z5368 u86 86),(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R u127 Z2847 127),(R Z5935 u44 44),(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u79 Z334 79),Z3756,(R Z6682 u44 44),(R u79 Z334 79)⟩,⟨Z1198,Z4901,(R (R (R Z7507 u28 28) u44 44) u88 88),Z1198⟩,⟨Z2189,Z5461,Z2189,Z2189⟩,⟨Z3002,(R Z6074 u104 104),Z3002,Z3002⟩⟩,⟨⟨(R (R Z508 u76 76) u90 90),(R Z3995 u90 90),(R (R Z6864 u44 44) u104 104),(R (R Z508 u76 76) u90 90)⟩,⟨Z1482,(R Z5040 u76 76),(R Z7641 u28 28),Z1482⟩,⟨Z2468,(R Z5577 u90 90),Z2468,Z2468⟩,⟨(R u127 Z3162 127),(R Z6280 u110 110),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z711,(R (R Z4576 u36 36) u100 100),(R Z7070 u28 28),Z711⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5167,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2647,(R (R Z5769 u36 36) u100 100),Z2647,Z2647⟩,⟨Z3322,(R Z6395 u88 88),Z3322,Z3322⟩⟩⟩,⟨⟨⟨Z152,Z3616,Z6596,Z152⟩,⟨Z1027,Z4831,(R Z7390 u44 44),Z1027⟩,⟨Z2096,(R Z5393 u86 86),Z2096,Z2096⟩,⟨Z2878,(R Z5984 u28 28),Z2878,Z2878⟩⟩,⟨⟨Z369,Z3795,Z6707,Z369⟩,⟨(R (R Z1282 u81 81) u90 90),(R (R Z4941 u76 76) u86 86),(R Z7525 u88 88),(R (R Z1282 u81 81) u90 90)⟩,⟨Z2271,Z5492,Z2271,Z2271⟩,⟨(R u63 Z3031 63),Z6096,(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨(R u79 Z557 79),(R Z4135 u90 90),(R Z6918 u88 88),(R u79 Z557 79)⟩,⟨Z1508,(R Z5082 u86 86),(R (R Z7679 u28 28) u44 44),Z1508⟩,⟨(R u49 Z2518 49),Z5644,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3200,Z6314,Z3200,Z3200⟩⟩,⟨⟨(R u15 Z741 15),(R Z4733 u76 76),(R Z7095 u28 28),(R u15 Z741 15)⟩,⟨(R Z1787 u36 36),Z5188,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R Z2694 u100 100),(R (R Z5785 u36 36) u100 100),(R Z2694 u100 100),(R Z2694 u100 100)⟩,⟨Z3395,Z6447,Z3395,Z3395⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3498,Z6494,(R u65 Z24 65)⟩,⟨(R u15 Z762 15),(R (R Z4758 u36 36) u100 100),Z7131,(R u15 Z762 15)⟩,⟨(R u102 Z1905 102),(R (R Z5333 u86 86) u90 90),(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨Z2757,Z5836,Z2757,Z2757⟩⟩,⟨⟨(R u65 Z239 65),Z3680,(R (R Z6635 u44 44) u104 104),(R u65 Z239 65)⟩,⟨Z1092,Z4858,Z7441,Z1092⟩,⟨Z2136,(R Z5414 u86 86),Z2136,Z2136⟩,⟨(R u49 Z2929 49),Z6020,(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨(R u1 Z424 1),Z3858,Z6768,(R u1 Z424 1)⟩,⟨Z1370,(R Z4963 u76 76),(R Z7555 u88 88),Z1370⟩,⟨(R Z2342 u110 110),(R Z5525 u90 90),(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨(R (R Z3097 u28 28) u44 44),Z6148,(R (R Z3097 u28 28) u44 44),(R (R Z3097 u28 28) u44 44)⟩⟩,⟨⟨(R u79 Z647 79),(R Z4308 u86 86),Z6968,(R u79 Z647 79)⟩,⟨(R Z1550 u86 86),(R (R (R Z5105 u36 36) u90 90) u100 100),(R Z7751 u104 104),(R Z1550 u86 86)⟩,⟨(R u49 Z2549 49),Z5704,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨(R u63 Z3242 63),(R (R Z6354 u28 28) u88 88),(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z64 65) 82),Z3545,(R Z6543 u104 104),(R u82 (R u65 Z64 65) 82)⟩,⟨(R u84 (R u82 Z906 82) 84),(R Z4793 u86 86),(R Z7169 u110 110),(R u84 (R u82 Z906 82) 84)⟩,⟨Z1978,(R Z5352 u86 86),Z1978,Z1978⟩,⟨(R Z2801 u86 86),Z5859,(R Z2801 u86 86),(R Z2801 u86 86)⟩⟩,⟨⟨(R u102 Z286 102),Z3719,(R Z6660 u110 110),(R u102 Z286 102)⟩,⟨(R Z1176 u88 88),Z4886,(R (R Z7494 u88 88) u104 104),(R Z1176 u88 88)⟩,⟨Z2170,Z5438,Z2170,Z2170⟩,⟨Z2972,(R Z6048 u88 88),Z2972,Z2972⟩⟩,⟨⟨Z471,Z3881,(R Z6805 u88 88),Z471⟩,⟨Z1454,(R (R (R Z5013 u36 36) u76 76) u100 100),(R Z7577 u28 28),Z1454⟩,⟨(R Z2370 u38 38),(R (R (R Z5550 u36 36) u90 90) u100 100),(R Z2370 u38 38),(R Z2370 u38 38)⟩,⟨Z3124,Z6242,Z3124,Z3124⟩⟩,⟨⟨Z690,(R Z4405 u90 90),(R (R Z7017 u44 44) u104 104),Z690⟩,⟨(R Z1631 u28 28),Z5144,(R Z7830 u104 104),(R Z1631 u28 28)⟩,⟨(R u49 Z2607 49),Z5739,(R u49 Z2607 49),(R u49 Z2607 49)⟩,⟨(R u63 Z3268 63),(R Z6380 u88 88),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3577,Z6568,(R u65 Z115 65)⟩,⟨(R u84 (R u82 Z999 82) 84),Z4812,(R Z7319 u88 88),(R u84 (R u82 Z999 82) 84)⟩,⟨Z2039,(R Z5372 u86 86),Z2039,Z2039⟩,⟨Z2855,Z5956,Z2855,Z2855⟩⟩,⟨⟨(R u79 Z343 79),Z3761,(R Z6687 u44 44),(R u79 Z343 79)⟩,⟨(R Z1207 u20 20),(R Z4906 u76 76),(R (R Z7511 u28 28) u88 88),(R Z1207 u20 20)⟩,⟨(R Z2214 u44 44),(R (R Z5470 u36 36) u100 100),(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨Z3012,Z6079,Z3012,Z3012⟩⟩,⟨⟨Z512,Z4008,(R Z6876 u44 44),Z512⟩,⟨Z1495,(R Z5049 u76 76),(R Z7650 u28 28),Z1495⟩,⟨(R Z2477 u44 44),(R Z5583 u90 90),(R Z2477 u44 44),(R Z2477 u44 44)⟩,⟨(R u127 Z3166 127),Z6288,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R Z720 u110 110),(R (R Z4585 u36 36) u100 100),(R Z7082 u88 88),(R Z720 u110 110)⟩,⟨(R (R Z1734 u36 36) u38 38),Z5173,(R (R Z1734 u36 36) u38 38),(R (R Z1734 u36 36) u38 38)⟩,⟨(R Z2669 u20 20),(R (R Z5773 u36 36) u100 100),(R Z2669 u20 20),(R Z2669 u20 20)⟩,⟨Z3328,(R Z6399 u88 88),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u84 Z179 84),Z3620,(R Z6603 u104 104),(R u84 Z179 84)⟩,⟨Z1049,Z4836,(R Z7398 u88 88),Z1049⟩,⟨Z2108,(R Z5397 u86 86),Z2108,Z2108⟩,⟨Z2882,Z5992,Z2882,Z2882⟩⟩,⟨⟨Z377,Z3811,Z6712,Z377⟩,⟨(R Z1287 u81 81),(R (R Z4946 u76 76) u86 86),(R Z7529 u88 88),(R Z1287 u81 81)⟩,⟨(R (R Z2290 u76 76) u100 100),Z5499,(R (R Z2290 u76 76) u100 100),(R (R Z2290 u76 76) u100 100)⟩,⟨(R u127 Z3050 127),Z6106,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R Z586 u28 28),(R (R Z4257 u86 86) u90 90),(R Z6932 u88 88),(R Z586 u28 28)⟩,⟨Z1512,(R Z5086 u86 86),(R (R Z7684 u28 28) u110 110),Z1512⟩,⟨(R u49 Z2524 49),Z5651,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3210,(R Z6323 u104 104),Z3210,Z3210⟩⟩,⟨⟨(R u79 Z745 79),(R Z4738 u76 76),(R Z7109 u28 28),(R u79 Z745 79)⟩,⟨Z1809,(R (R Z5313 u86 86) u90 90),Z1809,Z1809⟩,⟨(R u49 Z2706 49),Z5817,(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3420,(R Z6456 u28 28),Z3420,Z3420⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3439,(R Z6472 u28 28),(R u1 Z4 1)⟩,⟨(R u79 Z750 79),(R Z4744 u76 76),(R (R Z7114 u28 28) u110 110),(R u79 Z750 79)⟩,⟨(R Z1815 u100 100),(R Z5319 u86 86),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u113 Z2727 113),Z5822,(R u113 Z2727 113),(R u113 Z2727 113)⟩⟩,⟨⟨(R u1 Z201 1),Z3639,(R Z6615 u110 110),(R u1 Z201 1)⟩,⟨(R (R Z1072 u81 81) u86 86),Z4845,(R Z7408 u88 88),(R (R Z1072 u81 81) u86 86)⟩,⟨Z2115,(R Z5402 u86 86),Z2115,Z2115⟩,⟨(R (R Z2906 u104 104) u128 128),Z6000,(R (R Z2906 u104 104) u128 128),(R (R Z2906 u104 104) u128 128)⟩⟩,⟨⟨(R Z401 u104 104),Z3823,Z6720,(R Z401 u104 104)⟩,⟨(R (R Z1309 u18 18) u28 28),(R (R Z4951 u76 76) u86 86),(R Z7538 u88 88),(R (R Z1309 u18 18) u28 28)⟩,⟨Z2295,Z5505,Z2295,Z2295⟩,⟨(R u127 Z3062 127),(R Z6123 u28 28),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R (R Z591 u28 28) u44 44),(R Z4272 u86 86),Z6944,(R (R Z591 u28 28) u44 44)⟩,⟨Z1517,(R (R Z5092 u36 36) u100 100),Z7694,Z1517⟩,⟨(R u113 Z2530 113),Z5660,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R (R Z3226 u110 110) u128 128),(R Z6334 u110 110),(R (R Z3226 u110 110) u128 128),(R (R Z3226 u110 110) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3506,(R Z6520 u110 110),(R u65 Z32 65)⟩,⟨(R u15 Z767 15),Z4765,Z7144,(R u15 Z767 15)⟩,⟨(R u102 Z1956 102),(R Z5340 u86 86),(R u102 Z1956 102),(R u102 Z1956 102)⟩,⟨(R Z2776 u38 38),Z5845,(R Z2776 u38 38),(R Z2776 u38 38)⟩⟩,⟨⟨Z261,Z3690,(R Z6643 u104 104),Z261⟩,⟨Z1129,(R (R Z4864 u36 36) u100 100),(R Z7472 u104 104),Z1129⟩,⟨Z2145,(R Z5419 u90 90),Z2145,Z2145⟩,⟨(R u113 Z2946 113),Z6028,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u65 Z441 65),Z3863,(R Z6793 u88 88),(R u65 Z441 65)⟩,⟨Z1389,(R (R Z4974 u76 76) u90 90),(R (R Z7560 u44 44) u88 88),Z1389⟩,⟨Z2349,(R Z5535 u90 90),Z2349,Z2349⟩,⟨Z3106,(R Z6156 u110 110),Z3106,Z3106⟩⟩,⟨⟨(R u79 Z659 79),Z4343,(R (R Z6975 u28 28) u104 104),(R u79 Z659 79)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5112 u90 90),Z7758,(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2572 113),(R (R Z5711 u36 36) u100 100),(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨(R u127 Z3256 127),(R Z6363 u88 88),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z69 65) 82),Z3553,(R Z6552 u44 44),(R u82 (R u65 Z69 65) 82)⟩,⟨Z937,(R Z4798 u86 86),(R Z7302 u44 44),Z937⟩,⟨Z2001,(R Z5360 u86 86),Z2001,Z2001⟩,⟨(R u63 Z2826 63),Z5869,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u15 Z308 15),Z3739,Z6671,(R u15 Z308 15)⟩,⟨Z1185,Z4894,(R Z7500 u88 88),Z1185⟩,⟨Z2178,Z5446,Z2178,Z2178⟩,⟨Z2984,Z6064,Z2984,Z2984⟩⟩,⟨⟨Z481,(R Z3976 u76 76),(R (R Z6825 u28 28) u110 110),Z481⟩,⟨Z1469,(R (R (R Z5018 u36 36) u76 76) u100 100),Z7632,Z1469⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z5563 u90 90),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u63 Z3137 63),Z6250,(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨Z695,(R Z4420 u90 90),Z7034,Z695⟩,⟨(R (R Z1657 u88 88) u128 128),(R (R Z5152 u36 36) u100 100),(R Z7846 u44 44),(R (R Z1657 u88 88) u128 128)⟩,⟨(R u113 Z2624 113),(R (R Z5762 u36 36) u100 100),(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨(R u63 Z3273 63),(R (R Z6388 u88 88) u110 110),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3593,(R Z6584 u44 44),(R u65 Z127 65)⟩,⟨(R u84 (R u82 Z1010 82) 84),(R Z4818 u90 90),(R Z7346 u104 104),(R u84 (R u82 Z1010 82) 84)⟩,⟨(R (R Z2053 u36 36) u38 38),(R (R (R Z5378 u36 36) u86 86) u100 100),(R (R Z2053 u36 36) u38 38),(R (R Z2053 u36 36) u38 38)⟩,⟨Z2869,Z5970,Z2869,Z2869⟩⟩,⟨⟨Z356,Z3767,(R Z6695 u110 110),Z356⟩,⟨Z1239,(R Z4917 u76 76),(R (R Z7517 u44 44) u88 88),Z1239⟩,⟨Z2230,Z5484,Z2230,Z2230⟩,⟨(R Z3017 u90 90),(R Z6087 u110 110),(R Z3017 u90 90),(R Z3017 u90 90)⟩⟩,⟨⟨(R u15 Z524 15),Z4048,(R Z6889 u28 28),(R u15 Z524 15)⟩,⟨Z1501,(R (R Z5074 u86 86) u90 90),(R (R (R Z7668 u28 28) u44 44) u104 104),Z1501⟩,⟨(R (R Z2505 u104 104) u128 128),(R (R Z5609 u36 36) u100 100),(R (R Z2505 u104 104) u128 128),(R (R Z2505 u104 104) u128 128)⟩,⟨Z3188,(R Z6296 u88 88),Z3188,Z3188⟩⟩,⟨⟨(R u15 Z727 15),Z4669,(R (R Z7088 u88 88) u104 104),(R u15 Z727 15)⟩,⟨(R u102 Z1756 102),Z5179,(R u102 Z1756 102),(R u102 Z1756 102)⟩,⟨Z2678,(R (R Z5778 u36 36) u100 100),Z2678,Z2678⟩,⟨Z3357,Z6412,Z3357,Z3357⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3454,(R (R Z6480 u28 28) u110 110),(R u1 Z8 1)⟩,⟨(R u79 Z754 79),(R Z4750 u76 76),Z7118,(R u79 Z754 79)⟩,⟨Z1886,(R Z5325 u86 86),Z1886,Z1886⟩,⟨(R u113 Z2738 113),Z5829,(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R u1 Z213 1),Z3645,Z6622,(R u1 Z213 1)⟩,⟨Z1079,(R (R Z4849 u36 36) u100 100),Z7422,Z1079⟩,⟨Z2122,(R Z5406 u86 86),Z2122,Z2122⟩,⟨(R (R (R Z2911 u88 88) u104 104) u128 128),(R Z6011 u44 44),(R (R (R Z2911 u88 88) u104 104) u128 128),(R (R (R Z2911 u88 88) u104 104) u128 128)⟩⟩,⟨⟨(R (R Z405 u88 88) u104 104),Z3830,(R Z6734 u88 88),(R (R Z405 u88 88) u104 104)⟩,⟨(R (R Z1314 u18 18) u28 28),(R Z4955 u76 76),(R (R (R Z7547 u44 44) u88 88) u104 104),(R (R Z1314 u18 18) u28 28)⟩,⟨Z2303,(R (R (R Z5511 u36 36) u90 90) u100 100),Z2303,Z2303⟩,⟨Z3073,Z6132,Z3073,Z3073⟩⟩,⟨⟨(R u15 Z622 15),(R Z4288 u86 86),(R Z6949 u88 88),(R u15 Z622 15)⟩,⟨Z1529,Z5098,(R Z7717 u104 104),Z1529⟩,⟨(R u113 (R Z2540 u81 81) 113),(R (R Z5670 u36 36) u100 100),(R u113 (R Z2540 u81 81) 113),(R u113 (R Z2540 u81 81) 113)⟩,⟨(R u63 Z3233 63),Z6342,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3530,Z6532,(R u1 Z37 1)⟩,⟨(R u79 Z788 79),(R (R Z4785 u86 86) u90 90),(R Z7158 u44 44),(R u79 Z788 79)⟩,⟨(R (R (R u102 Z1971 102) u104 104) u110 110),(R Z5345 u86 86),(R (R (R u102 Z1971 102) u104 104) u110 110),(R (R (R u102 Z1971 102) u104 104) u110 110)⟩,⟨Z2781,Z5849,Z2781,Z2781⟩⟩,⟨⟨(R Z271 u38 38),Z3696,(R Z6648 u104 104),(R Z271 u38 38)⟩,⟨Z1153,Z4876,Z7486,Z1153⟩,⟨Z2155,(R Z5425 u90 90),Z2155,Z2155⟩,⟨(R u113 Z2955 113),Z6038,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u65 Z450 65),Z3873,(R Z6797 u88 88),(R u65 Z450 65)⟩,⟨(R u84 Z1425 84),(R (R (R Z4981 u36 36) u76 76) u100 100),(R Z7564 u88 88),(R u84 Z1425 84)⟩,⟨Z2355,(R (R (R Z5543 u36 36) u90 90) u100 100),Z2355,Z2355⟩,⟨Z3113,Z6164,Z3113,Z3113⟩⟩,⟨⟨Z677,Z4368,(R Z6980 u28 28),Z677⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5124,(R Z7762 u44 44),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 (R u82 Z2576 82) 113),(R (R Z5716 u36 36) u100 100),(R u113 (R u82 Z2576 82) 113),(R u113 (R u82 Z2576 82) 113)⟩,⟨(R u127 Z3260 127),(R Z6370 u88 88),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3561,Z6559,(R u1 Z89 1)⟩,⟨(R u84 Z949 84),Z4802,(R Z7309 u88 88),(R u84 Z949 84)⟩,⟨Z2022,(R Z5365 u86 86),Z2022,Z2022⟩,⟨(R u127 Z2840 127),Z5883,(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u15 Z320 15),Z3745,(R (R Z6676 u44 44) u110 110),(R u15 Z320 15)⟩,⟨Z1192,Z4898,(R (R Z7504 u28 28) u88 88),Z1192⟩,⟨Z2186,Z5453,Z2186,Z2186⟩,⟨Z2992,Z6070,Z2992,Z2992⟩⟩,⟨⟨Z503,(R Z3988 u86 86),Z6836,Z503⟩,⟨Z1479,(R Z5031 u76 76),(R (R Z7638 u28 28) u44 44),Z1479⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z5569 u90 90),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u127 Z3152 127),(R Z6268 u104 104),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨Z703,Z4496,Z7057,Z703⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5156 u36 36) u100 100),Z7852,(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2635 113),(R (R Z5766 u36 36) u100 100),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3319,(R Z6392 u88 88),Z3319,Z3319⟩⟩⟩,⟨⟨⟨Z139,Z3613,Z6592,Z139⟩,⟨(R (R u84 Z1021 84) u88 88),(R Z4823 u90 90),Z7360,(R (R u84 Z1021 84) u88 88)⟩,⟨Z2083,(R Z5390 u86 86),Z2083,Z2083⟩,⟨Z2873,Z5978,Z2873,Z2873⟩⟩,⟨⟨Z365,Z3774,Z6702,Z365⟩,⟨Z1273,(R (R (R Z4938 u76 76) u86 86) u90 90),(R Z7521 u88 88),Z1273⟩,⟨Z2240,Z5489,Z2240,Z2240⟩,⟨(R u63 Z3024 63),Z6092,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u79 Z551 79),(R Z4128 u86 86),Z6898,(R u79 Z551 79)⟩,⟨Z1505,(R (R (R Z5078 u36 36) u86 86) u100 100),(R (R Z7673 u28 28) u44 44),Z1505⟩,⟨(R u49 Z2513 49),(R (R Z5615 u36 36) u100 100),(R u49 Z2513 49),(R u49 Z2513 49)⟩,⟨Z3196,Z6310,Z3196,Z3196⟩⟩,⟨⟨(R u15 Z732 15),Z4716,(R Z7092 u88 88),(R u15 Z732 15)⟩,⟨Z1783,Z5185,Z1783,Z1783⟩,⟨(R u84 Z2686 84),(R (R Z5782 u36 36) u100 100),(R u84 Z2686 84),(R u84 Z2686 84)⟩,⟨Z3375,Z6440,Z3375,Z3375⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3463,(R Z6488 u28 28),(R u65 Z20 65)⟩,⟨(R u15 Z759 15),Z4755,Z7125,(R u15 Z759 15)⟩,⟨(R Z1896 u38 38),(R (R Z5329 u86 86) u90 90),(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R u113 Z2745 113),Z5833,(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R u65 Z227 65),Z3663,Z6628,(R u65 Z227 65)⟩,⟨Z1086,Z4855,(R Z7433 u28 28),Z1086⟩,⟨Z2133,(R Z5411 u86 86),Z2133,Z2133⟩,⟨(R u49 Z2920 49),(R Z6016 u110 110),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u1 Z414 1),Z3847,Z6746,(R u1 Z414 1)⟩,⟨(R Z1364 u28 28),(R Z4960 u76 76),(R (R Z7551 u88 88) u104 104),(R Z1364 u28 28)⟩,⟨Z2318,(R Z5518 u90 90),Z2318,Z2318⟩,⟨(R (R Z3094 u28 28) u44 44),(R Z6143 u104 104),(R (R Z3094 u28 28) u44 44),(R (R Z3094 u28 28) u44 44)⟩⟩,⟨⟨Z643,(R Z4304 u86 86),(R Z6956 u88 88),Z643⟩,⟨(R (R Z1547 u86 86) u90 90),(R Z5102 u90 90),Z7730,(R (R Z1547 u86 86) u90 90)⟩,⟨(R u49 Z2544 49),Z5692,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨(R u63 Z3238 63),Z6348,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3539,Z6538,(R u1 Z44 1)⟩,⟨(R u49 (R u1 Z827 1) 49),(R (R (R Z4789 u36 36) u86 86) u100 100),(R Z7164 u44 44),(R u49 (R u1 Z827 1) 49)⟩,⟨(R (R u102 Z1975 102) u110 110),(R Z5349 u86 86),(R (R u102 Z1975 102) u110 110),(R (R u102 Z1975 102) u110 110)⟩,⟨(R u102 Z2791 102),Z5854,(R u102 Z2791 102),(R u102 Z2791 102)⟩⟩,⟨⟨(R u102 Z277 102),Z3703,(R Z6655 u44 44),(R u102 Z277 102)⟩,⟨Z1168,Z4881,(R Z7491 u88 88),Z1168⟩,⟨Z2164,(R (R Z5433 u36 36) u100 100),Z2164,Z2164⟩,⟨Z2965,Z6044,Z2965,Z2965⟩⟩,⟨⟨Z460,Z3878,(R (R Z6802 u88 88) u110 110),Z460⟩,⟨(R (R Z1443 u76 76) u90 90),(R (R (R Z5002 u36 36) u76 76) u100 100),(R (R Z7571 u28 28) u104 104),(R (R Z1443 u76 76) u90 90)⟩,⟨Z2364,(R (R (R Z5547 u36 36) u90 90) u100 100),Z2364,Z2364⟩,⟨(R Z3120 u128 128),Z6236,(R Z3120 u128 128),(R Z3120 u128 128)⟩⟩,⟨⟨Z686,(R Z4392 u90 90),Z6989,Z686⟩,⟨(R Z1627 u28 28),Z5135,Z7767,(R Z1627 u28 28)⟩,⟨(R u49 Z2597 49),Z5734,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨(R u63 Z3265 63),(R (R Z6375 u88 88) u104 104),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3572,Z6564,(R u1 Z100 1)⟩,⟨Z960,Z4809,(R (R Z7316 u88 88) u110 110),Z960⟩,⟨(R Z2028 u104 104),(R Z5369 u86 86),(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R u127 Z2849 127),Z5942,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u79 Z335 79),Z3758,(R Z6683 u44 44),(R u79 Z335 79)⟩,⟨Z1202,Z4902,(R (R (R Z7508 u28 28) u88 88) u110 110),Z1202⟩,⟨Z2203,Z5462,Z2203,Z2203⟩,⟨Z3003,(R Z6075 u104 104),Z3003,Z3003⟩⟩,⟨⟨(R (R Z509 u76 76) u90 90),(R Z3996 u90 90),(R Z6866 u104 104),(R (R Z509 u76 76) u90 90)⟩,⟨Z1491,(R Z5041 u76 76),(R Z7642 u28 28),Z1491⟩,⟨Z2470,(R Z5578 u90 90),Z2470,Z2470⟩,⟨(R u127 Z3163 127),Z6282,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z714,(R (R Z4577 u36 36) u100 100),Z7071,Z714⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5168,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2652,(R (R Z5770 u36 36) u100 100),Z2652,Z2652⟩,⟨Z3324,(R Z6396 u88 88),Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),Z3617,Z6599,(R (R Z164 u20 20) u36 36)⟩,⟨Z1045,Z4833,Z7395,Z1045⟩,⟨Z2104,(R Z5394 u86 86),Z2104,Z2104⟩,⟨Z2879,Z5986,Z2879,Z2879⟩⟩,⟨⟨Z370,Z3799,Z6708,Z370⟩,⟨(R (R Z1283 u81 81) u90 90),(R (R (R (R Z4942 u36 36) u76 76) u86 86) u100 100),(R (R Z7526 u44 44) u88 88),(R (R Z1283 u81 81) u90 90)⟩,⟨Z2274,Z5493,Z2274,Z2274⟩,⟨(R u63 Z3037 63),Z6098,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R Z562 u76 76),(R Z4136 u90 90),(R Z6920 u28 28),(R Z562 u76 76)⟩,⟨Z1509,(R Z5083 u86 86),(R (R Z7680 u28 28) u44 44),Z1509⟩,⟨(R u49 Z2520 49),Z5647,(R u49 Z2520 49),(R u49 Z2520 49)⟩,⟨Z3201,Z6316,Z3201,Z3201⟩⟩,⟨⟨(R u79 Z742 79),(R (R Z4735 u76 76) u86 86),Z7104,(R u79 Z742 79)⟩,⟨(R Z1788 u36 36),Z5189,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z2700,(R (R Z5786 u36 36) u100 100),Z2700,Z2700⟩,⟨Z3397,Z6448,Z3397,Z3397⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3500,(R Z6507 u104 104),(R u65 Z25 65)⟩,⟨(R u15 Z763 15),Z4760,(R Z7132 u44 44),(R u15 Z763 15)⟩,⟨(R u102 Z1906 102),(R (R Z5335 u86 86) u90 90),(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨Z2762,Z5837,Z2762,Z2762⟩⟩,⟨⟨Z247,Z3684,(R (R Z6636 u44 44) u104 104),Z247⟩,⟨Z1096,(R (R Z4860 u36 36) u100 100),Z7442,Z1096⟩,⟨Z2141,(R Z5415 u86 86),Z2141,Z2141⟩,⟨(R u49 Z2930 49),Z6022,(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R u1 Z426 1),Z3859,(R Z6779 u88 88),(R u1 Z426 1)⟩,⟨Z1371,(R Z4964 u76 76),(R Z7556 u88 88),Z1371⟩,⟨(R Z2343 u110 110),(R Z5528 u90 90),(R Z2343 u110 110),(R Z2343 u110 110)⟩,⟨Z3099,(R Z6150 u44 44),Z3099,Z3099⟩⟩,⟨⟨(R u79 Z648 79),(R Z4312 u86 86),Z6970,(R u79 Z648 79)⟩,⟨(R (R Z1551 u86 86) u90 90),(R Z5107 u90 90),(R Z7752 u104 104),(R (R Z1551 u86 86) u90 90)⟩,⟨(R u113 Z2568 113),Z5705,(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨(R u63 Z3247 63),(R (R Z6356 u28 28) u88 88),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3546,(R Z6544 u104 104),(R u65 Z65 65)⟩,⟨(R (R (R u82 (R Z915 u81 81) 82) u86 86) u90 90),(R Z4794 u86 86),Z7170,(R (R (R u82 (R Z915 u81 81) 82) u86 86) u90 90)⟩,⟨Z1980,(R (R (R Z5353 u36 36) u86 86) u100 100),Z1980,Z1980⟩,⟨Z2806,Z5863,Z2806,Z2806⟩⟩,⟨⟨(R u102 Z288 102),Z3722,Z6663,(R u102 Z288 102)⟩,⟨(R Z1177 u88 88),Z4887,(R (R Z7496 u44 44) u88 88),(R Z1177 u88 88)⟩,⟨Z2171,Z5439,Z2171,Z2171⟩,⟨Z2976,(R Z6054 u28 28),Z2976,Z2976⟩⟩,⟨⟨Z472,Z3882,Z6817,Z472⟩,⟨Z1465,(R (R (R Z5014 u36 36) u76 76) u100 100),Z7595,Z1465⟩,⟨(R Z2374 u38 38),(R Z5559 u90 90),(R Z2374 u38 38),(R Z2374 u38 38)⟩,⟨(R u63 Z3125 63),Z6244,(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨Z691,(R Z4407 u90 90),(R Z7020 u104 104),Z691⟩,⟨Z1644,Z5145,(R (R Z7833 u44 44) u110 110),Z1644⟩,⟨(R u49 Z2610 49),Z5746,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨(R u63 Z3269 63),(R (R Z6382 u44 44) u88 88),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3578,Z6570,(R u65 Z116 65)⟩,⟨(R u84 (R u82 Z1000 82) 84),(R Z4813 u90 90),(R Z7332 u28 28),(R u84 (R u82 Z1000 82) 84)⟩,⟨Z2040,(R (R (R Z5374 u36 36) u86 86) u100 100),Z2040,Z2040⟩,⟨Z2859,Z5959,Z2859,Z2859⟩⟩,⟨⟨(R u79 Z344 79),Z3762,(R Z6688 u44 44),(R u79 Z344 79)⟩,⟨(R Z1208 u20 20),(R Z4910 u76 76),(R Z7512 u88 88),(R Z1208 u20 20)⟩,⟨Z2217,(R (R Z5471 u36 36) u100 100),Z2217,Z2217⟩,⟨(R Z3013 u90 90),Z6080,(R Z3013 u90 90),(R Z3013 u90 90)⟩⟩,⟨⟨(R u15 Z513 15),Z4032,Z6881,(R u15 Z513 15)⟩,⟨Z1496,(R Z5050 u76 76),(R Z7651 u28 28),Z1496⟩,⟨Z2478,(R Z5585 u90 90),Z2478,Z2478⟩,⟨Z3177,Z6290,Z3177,Z3177⟩⟩,⟨⟨(R Z721 u110 110),(R (R Z4587 u36 36) u100 100),(R (R Z7083 u28 28) u88 88),(R Z721 u110 110)⟩,⟨(R (R Z1735 u36 36) u38 38),Z5174,(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨(R (R Z2670 u20 20) u36 36),(R (R Z5774 u36 36) u100 100),(R (R Z2670 u20 20) u36 36),(R (R Z2670 u20 20) u36 36)⟩,⟨Z3351,(R Z6400 u88 88),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R (R Z189 u76 76) u100 100),Z3632,Z6607,(R (R Z189 u76 76) u100 100)⟩,⟨Z1063,Z4837,(R (R Z7399 u28 28) u88 88),Z1063⟩,⟨Z2109,(R Z5398 u86 86),Z2109,Z2109⟩,⟨Z2883,Z5994,Z2883,Z2883⟩⟩,⟨⟨Z378,Z3813,Z6713,Z378⟩,⟨Z1294,(R (R Z4947 u76 76) u86 86),(R Z7530 u88 88),Z1294⟩,⟨(R Z2291 u76 76),Z5500,(R Z2291 u76 76),(R Z2291 u76 76)⟩,⟨(R u127 Z3051 127),Z6108,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R Z587 u44 44),(R (R Z4259 u86 86) u90 90),(R Z6934 u28 28),(R Z587 u44 44)⟩,⟨Z1513,(R Z5087 u86 86),(R Z7685 u28 28),Z1513⟩,⟨(R u113 Z2525 113),(R (R Z5653 u36 36) u100 100),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3212,(R Z6324 u104 104),Z3212,Z3212⟩⟩,⟨⟨(R u79 Z746 79),(R Z4739 u76 76),(R Z7110 u28 28),(R u79 Z746 79)⟩,⟨Z1810,(R Z5314 u86 86),Z1810,Z1810⟩,⟨(R u49 Z2707 49),Z5818,(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3432,(R Z6458 u28 28),Z3432,Z3432⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3445,(R (R Z6474 u28 28) u44 44),(R u1 Z5 1)⟩,⟨(R u79 Z751 79),(R Z4747 u76 76),(R Z7115 u28 28),(R u79 Z751 79)⟩,⟨Z1817,(R Z5320 u86 86),Z1817,Z1817⟩,⟨(R u113 Z2731 113),Z5823,(R u113 Z2731 113),(R u113 Z2731 113)⟩⟩,⟨⟨(R u1 Z206 1),Z3641,(R Z6616 u110 110),(R u1 Z206 1)⟩,⟨(R (R Z1074 u81 81) u86 86),Z4846,(R Z7409 u88 88),(R (R Z1074 u81 81) u86 86)⟩,⟨Z2116,(R Z5403 u86 86),Z2116,Z2116⟩,⟨(R (R Z2907 u88 88) u128 128),(R Z6002 u104 104),(R (R Z2907 u88 88) u128 128),(R (R Z2907 u88 88) u128 128)⟩⟩,⟨⟨(R (R Z402 u88 88) u104 104),Z3826,Z6721,(R (R Z402 u88 88) u104 104)⟩,⟨(R (R Z1310 u18 18) u28 28),(R (R Z4952 u76 76) u90 90),(R (R Z7541 u44 44) u88 88),(R (R Z1310 u18 18) u28 28)⟩,⟨Z2300,Z5506,Z2300,Z2300⟩,⟨(R u127 Z3063 127),(R Z6124 u28 28),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨Z618,(R (R (R Z4273 u36 36) u86 86) u100 100),(R Z6946 u88 88),Z618⟩,⟨Z1518,Z5094,Z7695,Z1518⟩,⟨(R u113 Z2531 113),(R (R Z5665 u36 36) u100 100),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R (R Z3227 u110 110) u128 128),(R Z6335 u110 110),(R (R Z3227 u110 110) u128 128),(R (R Z3227 u110 110) u128 128)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u81 81),Z3517,Z6522,(R (R u65 Z34 65) u81 81)⟩,⟨(R u15 Z768 15),Z4766,(R Z7155 u104 104),(R u15 Z768 15)⟩,⟨(R u102 Z1957 102),(R Z5341 u86 86),(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R Z2777 u38 38),Z5846,(R Z2777 u38 38),(R Z2777 u38 38)⟩⟩,⟨⟨Z268,Z3691,(R Z6644 u104 104),Z268⟩,⟨Z1130,(R (R Z4865 u36 36) u100 100),(R Z7480 u44 44),Z1130⟩,⟨Z2146,(R (R (R Z5421 u36 36) u90 90) u100 100),Z2146,Z2146⟩,⟨(R u113 Z2947 113),Z6030,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u65 Z446 65),Z3864,(R (R Z6794 u28 28) u88 88),(R u65 Z446 65)⟩,⟨Z1390,(R (R Z4975 u76 76) u90 90),(R (R Z7561 u88 88) u110 110),Z1390⟩,⟨Z2351,(R Z5536 u90 90),Z2351,Z2351⟩,⟨Z3107,Z6159,Z3107,Z3107⟩⟩,⟨⟨(R u79 Z660 79),Z4352,(R (R Z6977 u28 28) u44 44),(R u79 Z660 79)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R Z5117 u36 36) u100 100),(R (R Z7759 u44 44) u110 110),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2573 113),(R (R Z5713 u36 36) u100 100),(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨(R u127 Z3257 127),(R Z6364 u88 88),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3555,(R Z6555 u110 110),(R u65 Z70 65)⟩,⟨(R Z940 u20 20),(R Z4799 u90 90),Z7305,(R Z940 u20 20)⟩,⟨Z2002,(R Z5361 u86 86),Z2002,Z2002⟩,⟨Z2829,Z5870,Z2829,Z2829⟩⟩,⟨⟨(R u15 Z309 15),Z3741,Z6672,(R u15 Z309 15)⟩,⟨Z1186,Z4895,(R (R Z7501 u28 28) u88 88),Z1186⟩,⟨Z2182,Z5450,Z2182,Z2182⟩,⟨Z2986,Z6066,Z2986,Z2986⟩⟩,⟨⟨Z483,Z3980,(R Z6827 u28 28),Z483⟩,⟨Z1470,(R (R (R Z5019 u36 36) u76 76) u100 100),(R Z7633 u28 28),Z1470⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z5565 u90 90),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u63 Z3139 63),Z6256,(R u63 Z3139 63),(R u63 Z3139 63)⟩⟩,⟨⟨Z696,Z4424,Z7035,Z696⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5153 u36 36) u100 100),(R Z7847 u44 44),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2632 113),(R (R Z5763 u36 36) u100 100),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨(R u63 Z3274 63),(R Z6389 u88 88),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3594,(R Z6587 u110 110),(R u65 Z128 65)⟩,⟨(R u84 (R u82 Z1011 82) 84),(R Z4819 u90 90),(R Z7348 u44 44),(R u84 (R u82 Z1011 82) 84)⟩,⟨(R Z2054 u38 38),(R (R (R Z5379 u36 36) u86 86) u100 100),(R Z2054 u38 38),(R Z2054 u38 38)⟩,⟨Z2870,Z5972,Z2870,Z2870⟩⟩,⟨⟨Z359,Z3769,(R Z6696 u110 110),Z359⟩,⟨Z1248,(R Z4918 u76 76),(R (R Z7518 u88 88) u110 110),Z1248⟩,⟨Z2236,Z5485,Z2236,Z2236⟩,⟨Z3018,(R Z6088 u110 110),Z3018,Z3018⟩⟩,⟨⟨(R u15 Z525 15),(R (R Z4060 u76 76) u86 86),Z6890,(R u15 Z525 15)⟩,⟨Z1502,(R Z5075 u86 86),(R (R Z7670 u28 28) u104 104),Z1502⟩,⟨(R u49 Z2509 49),(R (R Z5610 u36 36) u100 100),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3191,Z6298,Z3191,Z3191⟩⟩,⟨⟨(R u15 Z728 15),Z4680,(R Z7089 u88 88),(R u15 Z728 15)⟩,⟨(R Z1762 u100 100),Z5180,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u84 Z2680 84),(R (R Z5779 u36 36) u100 100),(R u84 Z2680 84),(R u84 Z2680 84)⟩,⟨Z3359,(R Z6430 u44 44),Z3359,Z3359⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3456,(R Z6482 u28 28),(R u1 Z12 1)⟩,⟨(R u79 Z755 79),(R Z4752 u86 86),Z7119,(R u79 Z755 79)⟩,⟨(R Z1892 u38 38),(R Z5326 u86 86),(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R u113 Z2739 113),Z5830,(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3647,Z6623,(R u65 Z221 65)⟩,⟨Z1080,Z4852,(R Z7423 u28 28),Z1080⟩,⟨Z2125,(R Z5408 u86 86),Z2125,Z2125⟩,⟨Z2912,(R Z6012 u44 44),Z2912,Z2912⟩⟩,⟨⟨Z406,Z3831,(R Z6736 u28 28),Z406⟩,⟨Z1341,(R (R (R Z4956 u36 36) u76 76) u100 100),(R (R (R Z7548 u88 88) u104 104) u110 110),Z1341⟩,⟨Z2312,(R Z5514 u90 90),Z2312,Z2312⟩,⟨Z3082,Z6136,Z3082,Z3082⟩⟩,⟨⟨(R u15 Z630 15),(R Z4292 u86 86),(R (R Z6952 u88 88) u104 104),(R u15 Z630 15)⟩,⟨Z1530,Z5099,(R Z7726 u44 44),Z1530⟩,⟨Z2541,(R (R Z5671 u36 36) u100 100),Z2541,Z2541⟩,⟨(R u63 Z3234 63),Z6343,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3531,Z6534,(R u1 Z39 1)⟩,⟨(R u79 Z792 79),(R Z4786 u86 86),(R Z7159 u110 110),(R u79 Z792 79)⟩,⟨(R (R (R u102 Z1972 102) u104 104) u110 110),(R Z5346 u86 86),(R (R (R u102 Z1972 102) u104 104) u110 110),(R (R (R u102 Z1972 102) u104 104) u110 110)⟩,⟨(R u102 Z2782 102),Z5850,(R u102 Z2782 102),(R u102 Z2782 102)⟩⟩,⟨⟨(R Z272 u38 38),Z3697,(R Z6651 u104 104),(R Z272 u38 38)⟩,⟨Z1154,Z4877,Z7487,Z1154⟩,⟨Z2156,(R Z5427 u90 90),Z2156,Z2156⟩,⟨(R u113 Z2956 113),Z6040,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u65 Z452 65),Z3874,(R Z6798 u88 88),(R u65 Z452 65)⟩,⟨Z1427,(R Z4984 u76 76),(R Z7565 u88 88),Z1427⟩,⟨Z2358,(R (R (R Z5544 u36 36) u90 90) u100 100),Z2358,Z2358⟩,⟨Z3117,Z6167,Z3117,Z3117⟩⟩,⟨⟨Z678,(R Z4372 u90 90),(R Z6981 u28 28),Z678⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5127,(R Z7764 u110 110),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 (R u82 Z2577 82) 113),Z5726,(R u113 (R u82 Z2577 82) 113),(R u113 (R u82 Z2577 82) 113)⟩,⟨(R u127 Z3261 127),(R Z6371 u88 88),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3563,Z6560,(R u1 Z90 1)⟩,⟨(R u84 Z950 84),(R (R Z4803 u36 36) u100 100),(R Z7310 u88 88),(R u84 Z950 84)⟩,⟨(R Z2024 u104 104),(R Z5366 u86 86),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u127 Z2841 127),(R Z5899 u88 88),(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R u79 Z328 79),Z3746,(R Z6678 u44 44),(R u79 Z328 79)⟩,⟨Z1196,Z4899,(R (R (R Z7505 u28 28) u88 88) u104 104),Z1196⟩,⟨(R Z2187 u110 110),(R (R Z5454 u36 36) u100 100),(R Z2187 u110 110),(R Z2187 u110 110)⟩,⟨Z2994,Z6071,Z2994,Z2994⟩⟩,⟨⟨(R (R Z506 u76 76) u90 90),Z3992,Z6837,(R (R Z506 u76 76) u90 90)⟩,⟨Z1480,(R Z5037 u76 76),(R (R Z7639 u28 28) u110 110),Z1480⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z5571 u90 90),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u127 Z3153 127),Z6272,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨Z705,(R (R Z4516 u36 36) u100 100),Z7066,Z705⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5165,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2636 113),(R (R Z5767 u36 36) u100 100),(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3320,(R Z6393 u88 88),Z3320,Z3320⟩⟩⟩,⟨⟨⟨Z141,Z3614,Z6594,Z141⟩,⟨Z1023,(R Z4825 u90 90),(R Z7381 u104 104),Z1023⟩,⟨Z2084,(R Z5391 u86 86),Z2084,Z2084⟩,⟨Z2874,Z5980,Z2874,Z2874⟩⟩,⟨⟨Z366,Z3793,Z6703,Z366⟩,⟨Z1274,(R (R Z4939 u76 76) u86 86),(R Z7523 u88 88),Z1274⟩,⟨Z2241,Z5490,Z2241,Z2241⟩,⟨(R u63 Z3025 63),Z6094,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u79 Z555 79),Z4132,Z6900,(R u79 Z555 79)⟩,⟨Z1506,(R Z5080 u86 86),(R Z7677 u28 28),Z1506⟩,⟨(R u49 Z2514 49),(R (R Z5616 u36 36) u100 100),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3197,Z6311,Z3197,Z3197⟩⟩,⟨⟨(R u15 Z734 15),Z4728,(R Z7093 u88 88),(R u15 Z734 15)⟩,⟨Z1785,Z5186,Z1785,Z1785⟩,⟨(R u84 Z2688 84),(R (R Z5783 u36 36) u100 100),(R u84 Z2688 84),(R u84 Z2688 84)⟩,⟨Z3378,Z6444,Z3378,Z3378⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3465,(R Z6491 u28 28),(R u65 Z21 65)⟩,⟨(R u15 Z760 15),Z4756,Z7126,(R u15 Z760 15)⟩,⟨Z1897,(R (R (R (R Z5330 u36 36) u86 86) u90 90) u100 100),Z1897,Z1897⟩,⟨Z2753,Z5834,Z2753,Z2753⟩⟩,⟨⟨(R u65 Z232 65),Z3665,(R Z6631 u104 104),(R u65 Z232 65)⟩,⟨Z1090,Z4856,Z7434,Z1090⟩,⟨Z2134,(R Z5412 u86 86),Z2134,Z2134⟩,⟨(R u49 Z2921 49),Z6018,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u1 Z415 1),Z3848,Z6747,(R u1 Z415 1)⟩,⟨(R Z1366 u28 28),(R Z4961 u76 76),(R (R Z7552 u44 44) u88 88),(R Z1366 u28 28)⟩,⟨Z2319,(R Z5520 u90 90),Z2319,Z2319⟩,⟨(R (R Z3095 u28 28) u44 44),(R Z6144 u104 104),(R (R Z3095 u28 28) u44 44),(R (R Z3095 u28 28) u44 44)⟩⟩,⟨⟨(R u79 Z645 79),(R Z4305 u86 86),(R Z6957 u88 88),(R u79 Z645 79)⟩,⟨(R (R Z1548 u86 86) u90 90),(R Z5103 u90 90),Z7731,(R (R Z1548 u86 86) u90 90)⟩,⟨(R u49 Z2546 49),Z5702,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨(R u63 Z3239 63),(R Z6350 u88 88),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3542,Z6539,(R u65 Z62 65)⟩,⟨(R u49 (R u1 Z830 1) 49),(R Z4791 u86 86),(R Z7165 u44 44),(R u49 (R u1 Z830 1) 49)⟩,⟨(R (R (R u102 Z1976 102) u104 104) u110 110),(R Z5350 u86 86),(R (R (R u102 Z1976 102) u104 104) u110 110),(R (R (R u102 Z1976 102) u104 104) u110 110)⟩,⟨(R u102 Z2793 102),Z5857,(R u102 Z2793 102),(R u102 Z2793 102)⟩⟩,⟨⟨(R u102 Z282 102),Z3710,(R Z6656 u44 44),(R u102 Z282 102)⟩,⟨Z1171,Z4884,(R Z7492 u88 88),Z1171⟩,⟨Z2165,Z5435,Z2165,Z2165⟩,⟨Z2966,(R Z6046 u88 88),Z2966,Z2966⟩⟩,⟨⟨Z462,Z3879,(R Z6803 u88 88),Z462⟩,⟨Z1447,(R Z5005 u76 76),(R (R Z7573 u28 28) u44 44),Z1447⟩,⟨Z2367,(R (R (R Z5548 u36 36) u90 90) u100 100),Z2367,Z2367⟩,⟨(R Z3122 u128 128),(R Z6238 u88 88),(R Z3122 u128 128),(R Z3122 u128 128)⟩⟩,⟨⟨Z688,(R Z4393 u90 90),Z6990,Z688⟩,⟨(R Z1629 u28 28),(R (R Z5138 u36 36) u100 100),Z7768,(R Z1629 u28 28)⟩,⟨(R u49 Z2598 49),Z5735,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨(R u63 Z3266 63),(R (R Z6376 u88 88) u104 104),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3574,Z6566,(R u1 Z103 1)⟩,⟨(R Z969 u81 81),Z4810,(R Z7317 u88 88),(R Z969 u81 81)⟩,⟨Z2029,(R Z5370 u86 86),Z2029,Z2029⟩,⟨(R u127 Z2850 127),Z5954,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u79 Z340 79),Z3759,(R Z6684 u44 44),(R u79 Z340 79)⟩,⟨(R Z1203 u20 20),Z4903,(R (R Z7509 u28 28) u88 88),(R Z1203 u20 20)⟩,⟨(R Z2210 u44 44),(R (R Z5466 u36 36) u100 100),(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨Z3005,(R Z6076 u104 104),Z3005,Z3005⟩⟩,⟨⟨(R Z510 u90 90),Z4000,(R Z6867 u104 104),(R Z510 u90 90)⟩,⟨Z1492,(R Z5043 u76 76),(R Z7646 u28 28),Z1492⟩,⟨(R Z2475 u44 44),(R Z5580 u90 90),(R Z2475 u44 44),(R Z2475 u44 44)⟩,⟨(R u127 Z3164 127),Z6284,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z718,(R (R Z4579 u36 36) u100 100),(R Z7077 u44 44),Z718⟩,⟨Z1712,Z5169,Z1712,Z1712⟩,⟨Z2658,(R (R Z5771 u36 36) u100 100),Z2658,Z2658⟩,⟨Z3325,(R Z6397 u88 88),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R (R Z165 u20 20) u36 36),Z3618,Z6600,(R (R Z165 u20 20) u36 36)⟩,⟨Z1046,Z4834,Z7396,Z1046⟩,⟨Z2105,(R Z5395 u86 86),Z2105,Z2105⟩,⟨Z2880,Z5990,Z2880,Z2880⟩⟩,⟨⟨Z371,Z3800,Z6710,Z371⟩,⟨(R (R Z1285 u81 81) u90 90),(R (R Z4944 u76 76) u86 86),(R (R Z7527 u88 88) u110 110),(R (R Z1285 u81 81) u90 90)⟩,⟨Z2280,Z5495,Z2280,Z2280⟩,⟨(R u127 Z3045 127),Z6099,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨Z567,Z4140,Z6921,Z567⟩,⟨Z1510,(R Z5084 u86 86),(R (R Z7681 u28 28) u44 44),Z1510⟩,⟨(R u49 Z2521 49),Z5648,(R u49 Z2521 49),(R u49 Z2521 49)⟩,⟨Z3203,Z6318,Z3203,Z3203⟩⟩,⟨⟨(R u79 Z743 79),(R Z4736 u76 76),(R Z7107 u28 28),(R u79 Z743 79)⟩,⟨(R Z1789 u36 36),Z5190,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u49 Z2701 49),(R (R Z5787 u36 36) u100 100),(R u49 Z2701 49),(R u49 Z2701 49)⟩,⟨Z3399,(R Z6450 u28 28),Z3399,Z3399⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3501,(R Z6508 u104 104),(R u65 Z27 65)⟩,⟨(R u15 Z764 15),Z4761,(R Z7133 u110 110),(R u15 Z764 15)⟩,⟨Z1911,(R (R Z5336 u86 86) u90 90),Z1911,Z1911⟩,⟨Z2768,Z5838,Z2768,Z2768⟩⟩,⟨⟨Z249,Z3686,(R (R Z6639 u104 104) u110 110),Z249⟩,⟨(R Z1097 u18 18),(R (R Z4861 u36 36) u100 100),Z7445,(R Z1097 u18 18)⟩,⟨Z2142,(R Z5416 u86 86),Z2142,Z2142⟩,⟨(R u49 Z2932 49),Z6023,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u65 Z434 65),Z3860,Z6782,(R u65 Z434 65)⟩,⟨Z1381,(R Z4965 u76 76),(R (R (R Z7557 u44 44) u88 88) u110 110),Z1381⟩,⟨(R Z2344 u110 110),(R Z5529 u90 90),(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨Z3100,(R Z6151 u44 44),Z3100,Z3100⟩⟩,⟨⟨(R u79 Z656 79),(R Z4316 u90 90),(R Z6971 u28 28),(R u79 Z656 79)⟩,⟨(R (R Z1552 u86 86) u90 90),(R Z5108 u90 90),(R Z7753 u104 104),(R (R Z1552 u86 86) u90 90)⟩,⟨(R u113 Z2569 113),Z5706,(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨(R u127 Z3253 127),(R Z6358 u88 88),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3547,Z6547,(R u65 Z66 65)⟩,⟨Z917,(R Z4795 u86 86),Z7171,Z917⟩,⟨Z1983,(R Z5356 u86 86),Z1983,Z1983⟩,⟨(R u63 Z2814 63),Z5864,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u102 Z291 102),Z3724,Z6664,(R u102 Z291 102)⟩,⟨(R Z1179 u88 88),Z4888,(R (R Z7497 u88 88) u110 110),(R Z1179 u88 88)⟩,⟨Z2172,Z5440,Z2172,Z2172⟩,⟨Z2977,(R Z6056 u28 28),Z2977,Z2977⟩⟩,⟨⟨Z473,Z3883,(R Z6818 u28 28),Z473⟩,⟨Z1466,(R (R (R Z5015 u36 36) u76 76) u100 100),Z7596,Z1466⟩,⟨Z2401,(R Z5560 u90 90),Z2401,Z2401⟩,⟨(R u63 Z3126 63),(R Z6246 u28 28),(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨Z692,(R Z4409 u90 90),(R Z7021 u104 104),Z692⟩,⟨(R Z1653 u88 88),Z5147,(R Z7836 u44 44),(R Z1653 u88 88)⟩,⟨(R u113 Z2621 113),Z5747,(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨(R u63 Z3270 63),(R (R Z6383 u44 44) u88 88),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3579,Z6571,(R u65 Z117 65)⟩,⟨(R u84 Z1004 84),(R Z4814 u90 90),(R (R Z7338 u28 28) u44 44),(R u84 Z1004 84)⟩,⟨Z2050,(R (R (R Z5375 u36 36) u86 86) u100 100),Z2050,Z2050⟩,⟨Z2860,Z5960,Z2860,Z2860⟩⟩,⟨⟨(R u79 Z346 79),Z3763,(R Z6690 u110 110),(R u79 Z346 79)⟩,⟨Z1235,(R (R (R Z4911 u36 36) u76 76) u100 100),(R Z7513 u88 88),Z1235⟩,⟨Z2218,(R (R Z5472 u36 36) u100 100),Z2218,Z2218⟩,⟨(R Z3014 u90 90),(R Z6082 u44 44),(R Z3014 u90 90),(R Z3014 u90 90)⟩⟩,⟨⟨(R u15 Z517 15),Z4037,Z6883,(R u15 Z517 15)⟩,⟨Z1497,(R Z5052 u76 76),(R (R Z7655 u28 28) u44 44),Z1497⟩,⟨(R Z2479 u44 44),Z5591,(R Z2479 u44 44),(R Z2479 u44 44)⟩,⟨Z3182,Z6291,Z3182,Z3182⟩⟩,⟨⟨(R Z722 u110 110),(R (R Z4588 u36 36) u100 100),(R Z7084 u88 88),(R Z722 u110 110)⟩,⟨(R Z1736 u36 36),Z5175,(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R (R Z2671 u20 20) u36 36),(R (R Z5775 u36 36) u100 100),(R (R Z2671 u20 20) u36 36),(R (R Z2671 u20 20) u36 36)⟩,⟨Z3352,(R Z6402 u28 28),Z3352,Z3352⟩⟩⟩,⟨⟨⟨Z194,Z3633,(R Z6610 u44 44),Z194⟩,⟨Z1064,(R (R Z4839 u36 36) u100 100),(R Z7400 u88 88),Z1064⟩,⟨Z2110,(R Z5399 u86 86),Z2110,Z2110⟩,⟨Z2884,Z5996,Z2884,Z2884⟩⟩,⟨⟨Z380,Z3814,Z6716,Z380⟩,⟨Z1295,(R (R Z4948 u76 76) u86 86),(R (R Z7532 u88 88) u104 104),Z1295⟩,⟨(R (R Z2292 u76 76) u100 100),Z5502,(R (R Z2292 u76 76) u100 100),(R (R Z2292 u76 76) u100 100)⟩,⟨(R u127 Z3056 127),Z6112,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R (R Z588 u28 28) u44 44),(R (R Z4260 u86 86) u90 90),Z6935,(R (R Z588 u28 28) u44 44)⟩,⟨Z1514,(R Z5088 u90 90),(R Z7686 u28 28),Z1514⟩,⟨(R u113 Z2526 113),Z5656,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3221,(R Z6330 u44 44),Z3221,Z3221⟩⟩,⟨⟨(R u79 Z747 79),(R Z4740 u76 76),(R (R Z7111 u28 28) u104 104),(R u79 Z747 79)⟩,⟨(R Z1812 u100 100),(R Z5315 u86 86),(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R u49 Z2712 49),Z5819,(R u49 Z2712 49),(R u49 Z2712 49)⟩,⟨Z3433,(R Z6460 u28 28),Z3433,Z3433⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3451,(R (R Z6476 u28 28) u44 44),(R u1 Z6 1)⟩,⟨(R u79 Z752 79),(R Z4748 u76 76),(R Z7116 u28 28),(R u79 Z752 79)⟩,⟨Z1871,(R Z5323 u86 86),Z1871,Z1871⟩,⟨(R u113 Z2732 113),Z5824,(R u113 Z2732 113),(R u113 Z2732 113)⟩⟩,⟨⟨(R u1 Z211 1),Z3642,Z6618,(R u1 Z211 1)⟩,⟨(R Z1075 u81 81),Z4847,(R Z7410 u88 88),(R Z1075 u81 81)⟩,⟨Z2119,(R Z5404 u86 86),Z2119,Z2119⟩,⟨(R (R (R Z2909 u88 88) u104 104) u128 128),(R Z6003 u104 104),(R (R (R Z2909 u88 88) u104 104) u128 128),(R (R (R Z2909 u88 88) u104 104) u128 128)⟩⟩,⟨⟨(R (R Z403 u88 88) u104 104),Z3828,(R Z6726 u44 44),(R (R Z403 u88 88) u104 104)⟩,⟨(R Z1311 u28 28),(R Z4953 u76 76),(R Z7543 u88 88),(R Z1311 u28 28)⟩,⟨Z2301,Z5507,Z2301,Z2301⟩,⟨Z3068,Z6128,Z3068,Z3068⟩⟩,⟨⟨(R u15 Z619 15),(R (R (R Z4275 u36 36) u86 86) u100 100),(R (R Z6947 u28 28) u88 88),(R u15 Z619 15)⟩,⟨Z1519,Z5095,(R Z7715 u104 104),Z1519⟩,⟨(R u113 Z2534 113),(R (R Z5668 u36 36) u100 100),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R (R Z3229 u110 110) u128 128),Z6338,(R (R Z3229 u110 110) u128 128),(R (R Z3229 u110 110) u128 128)⟩⟩⟩,⟨⟨⟨Z35,Z3524,Z6524,Z35⟩,⟨(R u79 Z786 79),Z4767,(R Z7156 u104 104),(R u79 Z786 79)⟩,⟨(R u102 Z1960 102),(R (R (R Z5342 u36 36) u86 86) u100 100),(R u102 Z1960 102),(R u102 Z1960 102)⟩,⟨(R Z2778 u38 38),Z5847,(R Z2778 u38 38),(R Z2778 u38 38)⟩⟩,⟨⟨(R Z269 u38 38),Z3692,(R Z6646 u104 104),(R Z269 u38 38)⟩,⟨Z1135,(R (R Z4866 u36 36) u100 100),(R Z7481 u44 44),Z1135⟩,⟨Z2153,(R Z5423 u90 90),Z2153,Z2153⟩,⟨(R u113 Z2952 113),Z6031,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u65 Z447 65),Z3866,(R Z6795 u88 88),(R u65 Z447 65)⟩,⟨Z1392,(R (R Z4976 u76 76) u90 90),(R (R Z7562 u88 88) u110 110),Z1392⟩,⟨Z2352,(R Z5539 u90 90),Z2352,Z2352⟩,⟨Z3111,Z6160,Z3111,Z3111⟩⟩,⟨⟨Z671,Z4356,(R (R Z6978 u28 28) u110 110),Z671⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5120,(R Z7760 u44 44),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 (R u82 Z2574 82) 113),(R (R Z5714 u36 36) u100 100),(R u113 (R u82 Z2574 82) 113),(R u113 (R u82 Z2574 82) 113)⟩,⟨(R u127 Z3258 127),(R Z6366 u88 88),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z71 65) 82),Z3559,(R Z6556 u110 110),(R u82 (R u65 Z71 65) 82)⟩,⟨(R Z941 u20 20),Z4800,(R Z7307 u88 88),(R Z941 u20 20)⟩,⟨Z2015,(R Z5362 u86 86),Z2015,Z2015⟩,⟨(R u127 Z2834 127),Z5872,(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R u15 Z315 15),Z3742,(R (R Z6674 u44 44) u110 110),(R u15 Z315 15)⟩,⟨Z1190,Z4896,(R (R Z7502 u28 28) u88 88),Z1190⟩,⟨(R Z2183 u110 110),Z5451,(R Z2183 u110 110),(R Z2183 u110 110)⟩,⟨Z2989,Z6067,Z2989,Z2989⟩⟩,⟨⟨Z484,(R Z3985 u86 86),Z6829,Z484⟩,⟨Z1471,(R (R (R Z5020 u36 36) u76 76) u100 100),(R Z7634 u28 28),Z1471⟩,⟨(R u127 (R u79 Z2437 79) 127),(R Z5567 u90 90),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u63 Z3140 63),Z6260,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z697,Z4452,(R Z7054 u88 88),Z697⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5154 u36 36) u100 100),(R Z7849 u110 110),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2633 113),(R (R Z5764 u36 36) u100 100),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3317,(R Z6390 u88 88),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3595,(R Z6588 u110 110),(R u65 Z129 65)⟩,⟨(R u84 (R u82 Z1012 82) 84),(R Z4821 u90 90),Z7350,(R u84 (R u82 Z1012 82) 84)⟩,⟨(R Z2055 u36 36),(R (R (R Z5380 u36 36) u86 86) u100 100),(R Z2055 u36 36),(R Z2055 u36 36)⟩,⟨Z2871,(R Z5974 u88 88),Z2871,Z2871⟩⟩,⟨⟨Z360,Z3771,(R Z6699 u110 110),Z360⟩,⟨Z1259,(R Z4920 u76 76),(R Z7519 u88 88),Z1259⟩,⟨Z2237,Z5486,Z2237,Z2237⟩,⟨(R u63 Z3019 63),Z6090,(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨(R u15 Z531 15),(R Z4064 u76 76),Z6891,(R u15 Z531 15)⟩,⟨Z1503,(R Z5076 u86 86),(R (R Z7671 u28 28) u104 104),Z1503⟩,⟨(R u49 Z2510 49),(R (R Z5613 u36 36) u100 100),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3194,(R Z6304 u28 28),Z3194,Z3194⟩⟩,⟨⟨(R u15 Z730 15),Z4696,(R (R Z7090 u44 44) u88 88),(R u15 Z730 15)⟩,⟨Z1765,Z5183,Z1765,Z1765⟩,⟨(R u84 Z2682 84),(R (R Z5780 u36 36) u100 100),(R u84 Z2682 84),(R u84 Z2682 84)⟩,⟨Z3372,(R Z6436 u110 110),Z3372,Z3372⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3458,(R Z6484 u28 28),(R u1 Z18 1)⟩,⟨(R u79 Z757 79),Z4753,Z7120,(R u79 Z757 79)⟩,⟨(R Z1893 u38 38),(R (R Z5327 u86 86) u90 90),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u113 Z2743 113),Z5831,(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R u65 Z225 65),Z3649,Z6624,(R u65 Z225 65)⟩,⟨Z1084,Z4853,(R (R Z7429 u28 28) u44 44),Z1084⟩,⟨Z2130,(R Z5409 u86 86),Z2130,Z2130⟩,⟨(R u49 Z2914 49),(R Z6014 u110 110),(R u49 Z2914 49),(R u49 Z2914 49)⟩⟩,⟨⟨(R u1 Z408 1),Z3832,Z6737,(R u1 Z408 1)⟩,⟨(R Z1362 u28 28),(R Z4958 u76 76),(R (R Z7549 u88 88) u104 104),(R Z1362 u28 28)⟩,⟨Z2314,(R Z5516 u90 90),Z2314,Z2314⟩,⟨(R Z3092 u44 44),Z6139,(R Z3092 u44 44),(R Z3092 u44 44)⟩⟩,⟨⟨(R u15 Z633 15),(R Z4296 u86 86),(R (R Z6954 u44 44) u88 88),(R u15 Z633 15)⟩,⟨Z1536,Z5100,(R Z7727 u110 110),Z1536⟩,⟨(R u49 Z2542 49),Z5688,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨(R u63 Z3235 63),Z6344,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3536,Z6535,(R u1 Z40 1)⟩,⟨(R u79 Z793 79),(R Z4787 u86 86),Z7162,(R u79 Z793 79)⟩,⟨(R (R u102 Z1973 102) u104 104),(R Z5347 u86 86),(R (R u102 Z1973 102) u104 104),(R (R u102 Z1973 102) u104 104)⟩,⟨(R u102 Z2787 102),Z5851,(R u102 Z2787 102),(R u102 Z2787 102)⟩⟩,⟨⟨(R Z273 u38 38),Z3699,(R Z6652 u104 104),(R Z273 u38 38)⟩,⟨Z1155,Z4879,(R (R Z7489 u28 28) u88 88),Z1155⟩,⟨(R Z2159 u44 44),(R Z5428 u90 90),(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨(R u113 Z2958 113),Z6042,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨Z455,Z3875,(R (R Z6799 u88 88) u104 104),Z455⟩,⟨(R u84 Z1429 84),(R (R (R Z4992 u36 36) u76 76) u100 100),(R Z7566 u88 88),(R u84 Z1429 84)⟩,⟨Z2360,(R (R (R Z5545 u36 36) u90 90) u100 100),Z2360,Z2360⟩,⟨(R Z3118 u128 128),Z6168,(R Z3118 u128 128),(R Z3118 u128 128)⟩⟩,⟨⟨Z680,(R (R (R Z4383 u36 36) u90 90) u100 100),Z6982,Z680⟩,⟨(R u127 (R u79 Z1599 79) 127),(R (R Z5128 u36 36) u100 100),(R Z7765 u110 110),(R u127 (R u79 Z1599 79) 127)⟩,⟨Z2594,Z5729,Z2594,Z2594⟩,⟨(R u127 Z3262 127),(R Z6372 u88 88),(R u127 Z3262 127),(R u127 Z3262 127)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3564,Z6562,(R u1 Z91 1)⟩,⟨(R u84 Z951 84),Z4806,(R (R Z7313 u88 88) u104 104),(R u84 Z951 84)⟩,⟨(R Z2025 u104 104),(R Z5367 u86 86),(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R u127 Z2846 127),Z5915,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u79 Z331 79),Z3747,(R Z6680 u44 44),(R u79 Z331 79)⟩,⟨Z1197,Z4900,(R (R Z7506 u28 28) u88 88),Z1197⟩,⟨(R Z2188 u110 110),Z5457,(R Z2188 u110 110),(R Z2188 u110 110)⟩,⟨Z2997,Z6072,Z2997,Z2997⟩⟩,⟨⟨(R Z507 u76 76),(R Z3993 u90 90),Z6846,(R Z507 u76 76)⟩,⟨Z1481,(R Z5038 u76 76),(R Z7640 u28 28),Z1481⟩,⟨Z2454,(R Z5573 u90 90),Z2454,Z2454⟩,⟨(R u127 Z3154 127),(R Z6276 u44 44),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨Z708,(R (R Z4561 u36 36) u100 100),(R Z7068 u88 88),Z708⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5166,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2645,(R (R Z5768 u36 36) u100 100),Z2645,Z2645⟩,⟨Z3321,(R Z6394 u88 88),Z3321,Z3321⟩⟩⟩,⟨⟨⟨Z146,Z3615,Z6595,Z146⟩,⟨Z1025,(R (R Z4828 u36 36) u100 100),(R Z7382 u104 104),Z1025⟩,⟨Z2095,(R Z5392 u86 86),Z2095,Z2095⟩,⟨Z2875,(R Z5982 u28 28),Z2875,Z2875⟩⟩,⟨⟨Z368,Z3794,Z6704,Z368⟩,⟨Z1280,(R (R Z4940 u76 76) u86 86),(R (R Z7524 u88 88) u104 104),Z1280⟩,⟨Z2269,Z5491,Z2269,Z2269⟩,⟨(R u63 Z3030 63),Z6095,(R u63 Z3030 63),(R u63 Z3030 63)⟩⟩,⟨⟨(R u79 Z556 79),(R Z4133 u90 90),Z6917,(R u79 Z556 79)⟩,⟨Z1507,(R Z5081 u86 86),(R (R (R Z7678 u28 28) u44 44) u110 110),Z1507⟩,⟨(R u49 Z2515 49),Z5635,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3199,Z6312,Z3199,Z3199⟩⟩,⟨⟨(R u15 Z737 15),Z4731,(R Z7094 u88 88),(R u15 Z737 15)⟩,⟨(R Z1786 u36 36),Z5187,(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u84 Z2691 84),(R (R Z5784 u36 36) u100 100),(R u84 Z2691 84),(R u84 Z2691 84)⟩,⟨Z3380,Z6446,Z3380,Z3380⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3467,(R Z6492 u28 28),(R u65 Z23 65)⟩,⟨(R u15 Z761 15),Z4757,Z7127,(R u15 Z761 15)⟩,⟨(R u102 Z1899 102),(R (R Z5332 u86 86) u90 90),(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨Z2755,Z5835,Z2755,Z2755⟩⟩,⟨⟨(R u65 Z237 65),Z3666,(R Z6632 u104 104),(R u65 Z237 65)⟩,⟨Z1091,Z4857,(R Z7437 u104 104),Z1091⟩,⟨Z2135,(R Z5413 u86 86),Z2135,Z2135⟩,⟨(R u49 Z2926 49),Z6019,(R u49 Z2926 49),(R u49 Z2926 49)⟩⟩,⟨⟨(R u1 Z423 1),Z3854,(R Z6765 u88 88),(R u1 Z423 1)⟩,⟨Z1369,(R Z4962 u76 76),(R (R Z7553 u88 88) u110 110),Z1369⟩,⟨Z2339,(R (R (R Z5522 u36 36) u90 90) u100 100),Z2339,Z2339⟩,⟨(R (R Z3096 u28 28) u44 44),Z6147,(R (R Z3096 u28 28) u44 44),(R (R Z3096 u28 28) u44 44)⟩⟩,⟨⟨(R u79 Z646 79),(R Z4307 u86 86),(R Z6958 u88 88),(R u79 Z646 79)⟩,⟨(R Z1549 u90 90),(R Z5104 u90 90),Z7746,(R Z1549 u90 90)⟩,⟨(R u49 Z2547 49),Z5703,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨(R u63 Z3241 63),(R Z6352 u88 88),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3543,(R Z6542 u104 104),(R u65 Z63 65)⟩,⟨(R u49 (R u1 Z831 1) 49),(R Z4792 u86 86),(R Z7166 u44 44),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1977,(R Z5351 u86 86),Z1977,Z1977⟩,⟨(R u102 Z2796 102),Z5858,(R u102 Z2796 102),(R u102 Z2796 102)⟩⟩,⟨⟨Z284,Z3716,(R Z6659 u110 110),Z284⟩,⟨Z1174,Z4885,(R Z7493 u88 88),Z1174⟩,⟨Z2166,Z5436,Z2166,Z2166⟩,⟨Z2969,(R Z6047 u88 88),Z2969,Z2969⟩⟩,⟨⟨Z465,Z3880,(R Z6804 u88 88),Z465⟩,⟨Z1452,(R Z5008 u76 76),(R Z7575 u28 28),Z1452⟩,⟨(R Z2369 u38 38),(R (R (R Z5549 u36 36) u90 90) u100 100),(R Z2369 u38 38),(R Z2369 u38 38)⟩,⟨(R Z3123 u128 128),(R Z6240 u88 88),(R Z3123 u128 128),(R Z3123 u128 128)⟩⟩,⟨⟨Z689,(R Z4395 u90 90),Z6999,Z689⟩,⟨Z1630,Z5141,Z7796,Z1630⟩,⟨(R u49 Z2606 49),Z5737,(R u49 Z2606 49),(R u49 Z2606 49)⟩,⟨(R u63 Z3267 63),(R Z6379 u88 88),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3575,Z6567,(R u1 Z104 1)⟩,⟨(R u84 (R u82 Z998 82) 84),Z4811,(R Z7318 u88 88),(R u84 (R u82 Z998 82) 84)⟩,⟨Z2038,(R Z5371 u86 86),Z2038,Z2038⟩,⟨(R u127 Z2852 127),Z5955,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u79 Z341 79),Z3760,(R Z6686 u44 44),(R u79 Z341 79)⟩,⟨(R Z1205 u20 20),(R (R Z4905 u76 76) u86 86),(R (R Z7510 u28 28) u88 88),(R Z1205 u20 20)⟩,⟨(R Z2212 u44 44),(R (R Z5469 u36 36) u100 100),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3008,Z6078,Z3008,Z3008⟩⟩,⟨⟨(R (R Z511 u76 76) u90 90),Z4004,(R Z6868 u104 104),(R (R Z511 u76 76) u90 90)⟩,⟨Z1494,(R Z5047 u76 76),(R (R Z7647 u28 28) u44 44),Z1494⟩,⟨(R Z2476 u44 44),(R Z5581 u90 90),(R Z2476 u44 44),(R Z2476 u44 44)⟩,⟨(R u127 Z3165 127),Z6286,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R Z719 u110 110),(R (R Z4580 u36 36) u100 100),(R Z7078 u110 110),(R Z719 u110 110)⟩,⟨(R (R Z1733 u36 36) u38 38),Z5170,(R (R Z1733 u36 36) u38 38),(R (R Z1733 u36 36) u38 38)⟩,⟨(R Z2668 u36 36),(R (R Z5772 u36 36) u100 100),(R Z2668 u36 36),(R Z2668 u36 36)⟩,⟨Z3327,(R Z6398 u88 88),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u84 Z173 84),Z3619,(R Z6602 u104 104),(R u84 Z173 84)⟩,⟨Z1048,Z4835,Z7397,Z1048⟩,⟨Z2107,(R Z5396 u86 86),Z2107,Z2107⟩,⟨Z2881,Z5991,Z2881,Z2881⟩⟩,⟨⟨Z372,Z3810,Z6711,Z372⟩,⟨(R (R Z1286 u81 81) u90 90),(R (R Z4945 u76 76) u86 86),(R Z7528 u88 88),(R (R Z1286 u81 81) u90 90)⟩,⟨(R Z2289 u100 100),Z5497,(R Z2289 u100 100),(R Z2289 u100 100)⟩,⟨(R u127 Z3049 127),Z6100,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨Z576,(R Z4256 u86 86),Z6930,Z576⟩,⟨Z1511,(R Z5085 u86 86),(R (R Z7683 u28 28) u110 110),Z1511⟩,⟨(R u49 Z2522 49),Z5650,(R u49 Z2522 49),(R u49 Z2522 49)⟩,⟨Z3208,(R Z6322 u104 104),Z3208,Z3208⟩⟩,⟨⟨(R u79 Z744 79),(R (R Z4737 u76 76) u90 90),(R Z7108 u28 28),(R u79 Z744 79)⟩,⟨Z1808,Z5191,Z1808,Z1808⟩,⟨(R u49 Z2705 49),(R (R Z5788 u36 36) u100 100),(R u49 Z2705 49),(R u49 Z2705 49)⟩,⟨Z3418,(R Z6454 u28 28),Z3418,Z3418⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3503,Z6512,(R u65 Z28 65)⟩,⟨(R u15 Z765 15),Z4763,Z7135,(R u15 Z765 15)⟩,⟨Z1913,(R (R Z5337 u86 86) u90 90),Z1913,Z1913⟩,⟨(R Z2774 u38 38),Z5843,(R Z2774 u38 38),(R Z2774 u38 38)⟩⟩,⟨⟨Z250,Z3688,(R (R Z6640 u104 104) u110 110),Z250⟩,⟨(R Z1101 u18 18),(R (R Z4862 u36 36) u100 100),(R Z7448 u44 44),(R Z1101 u18 18)⟩,⟨Z2143,(R Z5417 u86 86),Z2143,Z2143⟩,⟨(R u113 Z2940 113),Z6024,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u65 Z437 65),Z3861,(R Z6788 u44 44),(R u65 Z437 65)⟩,⟨Z1382,(R (R Z4968 u76 76) u90 90),(R (R Z7558 u44 44) u88 88),Z1382⟩,⟨(R Z2345 u110 110),(R Z5531 u90 90),(R Z2345 u110 110),(R Z2345 u110 110)⟩,⟨Z3101,(R Z6152 u44 44),Z3101,Z3101⟩⟩,⟨⟨(R u79 Z657 79),Z4320,(R Z6972 u28 28),(R u79 Z657 79)⟩,⟨Z1553,(R Z5110 u90 90),(R Z7754 u44 44),Z1553⟩,⟨(R u113 Z2570 113),(R (R Z5709 u36 36) u100 100),(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨(R u127 Z3254 127),(R Z6360 u88 88),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z67 65) 82),Z3550,Z6548,(R u82 (R u65 Z67 65) 82)⟩,⟨Z935,(R Z4796 u86 86),Z7172,Z935⟩,⟨Z1990,(R Z5358 u86 86),Z1990,Z1990⟩,⟨(R u63 Z2815 63),Z5865,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R Z294 u86 86),Z3735,Z6667,(R Z294 u86 86)⟩,⟨(R Z1180 u88 88),Z4891,(R Z7498 u88 88),(R Z1180 u88 88)⟩,⟨Z2176,Z5441,Z2176,Z2176⟩,⟨Z2978,Z6062,Z2978,Z2978⟩⟩,⟨⟨Z475,Z3885,(R (R Z6822 u28 28) u104 104),Z475⟩,⟨Z1467,(R (R (R Z5016 u36 36) u76 76) u100 100),Z7630,Z1467⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z5561 u90 90),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u63 Z3127 63),(R Z6248 u28 28),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z693,(R Z4411 u90 90),(R Z7028 u44 44),Z693⟩,⟨(R (R Z1654 u88 88) u128 128),(R (R Z5149 u36 36) u100 100),(R Z7839 u110 110),(R (R Z1654 u88 88) u128 128)⟩,⟨(R u113 Z2622 113),Z5751,(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨(R u63 Z3271 63),(R (R Z6386 u88 88) u110 110),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3589,(R Z6574 u104 104),(R u65 Z118 65)⟩,⟨(R u84 Z1005 84),(R Z4815 u90 90),Z7343,(R u84 Z1005 84)⟩,⟨(R (R Z2051 u36 36) u38 38),(R (R (R Z5376 u36 36) u86 86) u100 100),(R (R Z2051 u36 36) u38 38),(R (R Z2051 u36 36) u38 38)⟩,⟨Z2862,Z5966,Z2862,Z2862⟩⟩,⟨⟨Z353,Z3764,(R Z6691 u110 110),Z353⟩,⟨Z1236,(R Z4914 u76 76),(R (R Z7515 u88 88) u104 104),Z1236⟩,⟨Z2223,Z5481,Z2223,Z2223⟩,⟨(R Z3015 u90 90),(R Z6083 u44 44),(R Z3015 u90 90),(R Z3015 u90 90)⟩⟩,⟨⟨(R u15 Z518 15),Z4039,Z6885,(R u15 Z518 15)⟩,⟨Z1499,(R Z5053 u76 76),(R Z7658 u28 28),Z1499⟩,⟨(R (R (R Z2501 u104 104) u110 110) u128 128),Z5595,(R (R (R Z2501 u104 104) u110 110) u128 128),(R (R (R Z2501 u104 104) u110 110) u128 128)⟩,⟨Z3184,Z6292,Z3184,Z3184⟩⟩,⟨⟨(R Z723 u110 110),Z4636,(R Z7085 u88 88),(R Z723 u110 110)⟩,⟨(R Z1737 u38 38),Z5176,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R (R Z2672 u20 20) u36 36),(R (R Z5776 u36 36) u100 100),(R (R Z2672 u20 20) u36 36),(R (R Z2672 u20 20) u36 36)⟩,⟨Z3353,(R Z6404 u28 28),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u1 Z199 1),Z3635,(R Z6611 u44 44),(R u1 Z199 1)⟩,⟨(R (R Z1070 u81 81) u86 86),Z4842,(R (R Z7404 u88 88) u104 104),(R (R Z1070 u81 81) u86 86)⟩,⟨Z2112,(R Z5400 u86 86),Z2112,Z2112⟩,⟨Z2885,Z5998,Z2885,Z2885⟩⟩,⟨⟨Z390,Z3816,(R Z6717 u88 88),Z390⟩,⟨Z1298,(R (R Z4949 u76 76) u86 86),(R (R Z7534 u44 44) u88 88),Z1298⟩,⟨(R (R Z2293 u76 76) u100 100),Z5503,(R (R Z2293 u76 76) u100 100),(R (R Z2293 u76 76) u100 100)⟩,⟨(R u127 Z3057 127),(R Z6116 u88 88),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R (R Z589 u28 28) u44 44),(R Z4264 u86 86),Z6936,(R (R Z589 u28 28) u44 44)⟩,⟨Z1515,Z5089,(R Z7687 u28 28),Z1515⟩,⟨(R u113 Z2527 113),Z5658,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R (R Z3224 u110 110) u128 128),(R Z6331 u44 44),(R (R Z3224 u110 110) u128 128),(R (R Z3224 u110 110) u128 128)⟩⟩,⟨⟨(R u79 Z748 79),(R (R (R Z4741 u36 36) u76 76) u100 100),(R Z7112 u28 28),(R u79 Z748 79)⟩,⟨(R Z1813 u100 100),(R Z5316 u86 86),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u49 Z2717 49),Z5820,(R u49 Z2717 49),(R u49 Z2717 49)⟩,⟨Z3434,(R Z6464 u28 28),Z3434,Z3434⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37262 ok37262)
