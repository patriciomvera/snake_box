import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1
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
private def s34179 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3473729) (lf 9003001981259928535060) (lf 57349)) (node (lf 4362346521) (lf 1135024766928781398) (lf 1062968266563715152) (lf 4362346521)) (node (lf 12027736550504384708614) (lf 131955220676686) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 16175194343) (lf 111063492853834) (lf 16175194343) (lf 16175194343))) (node (node (lf 11342585993) (lf 3342691) (lf 828760191729549360) (lf 11342585993)) (node (lf 1053944578863022218) (lf 9298023783451228373008) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 1513271052884099088) (lf 9150666030031676768320) (lf 1513271052884099088) (lf 1513271052884099088)) (node (lf 16712130743) (lf 6789149491433807593480) (lf 16712130743) (lf 16712130743))) (node (node (lf 88520417976457) (lf 113260637044760) (lf 1098999263142838320) (lf 88520417976457)) (node (lf 93694038668630720082395158) (lf 131948912214040) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 67626072694811) (lf 891817738975625228) (lf 67626072694811) (lf 67626072694811)) (node (lf 141304224719085) (lf 8117234002149041668108) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 10537361555) (lf 14631329882) (lf 972878681561825336) (lf 10537361555)) (node (lf 9224227823600260169882) (lf 7084333443002902364200) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 7315693637) (lf 115461539381296) (lf 7315693637) (lf 7315693637)) (node (lf 3326217) (lf 9002776801278559600660) (lf 3326217) (lf 3326217)))) (node (node (node (lf 1597579) (lf 3162443) (lf 91266444820518) (lf 1597579)) (node (lf 100617059377319) (lf 1116971880478343184) (lf 1099008059235991656) (lf 100617059377319)) (node (lf 14497120392) (lf 7896026214343152943150) (lf 14497120392) (lf 14497120392)) (node (lf 111225898279995991998988336) (lf 12818645072) (lf 111225898279995991998988336) (lf 111225898279995991998988336))) (node (node (lf 13624369291) (lf 3539315) (lf 990893079265738800) (lf 13624369291)) (node (lf 35737416622121) (lf 10469212184) (lf 35737416622121) (lf 35737416622121)) (node (lf 8929206034056095482002) (lf 9298239990318203011150) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 113643491687329514818043960) (lf 972852292208689160) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 12013723795) (lf 878301993364799516) (lf 882803388868755506) (lf 12013723795)) (node (lf 4362543159) (lf 100066027552796) (lf 4362543159) (lf 4362543159)) (node (lf 68725718556701) (lf 105013292957716) (lf 68725718556701) (lf 68725718556701)) (node (lf 1056879) (lf 891789696731316236) (lf 1056879) (lf 1056879))) (node (node (lf 85837127663781805736280084) (lf 963870386754863158) (lf 8707773033276978577468) (lf 85837127663781805736280084)) (node (lf 138551351550138) (lf 8043708250025619996712) (lf 138551351550138) (lf 138551351550138)) (node (lf 16040911047) (lf 105015306485810) (lf 16040911047) (lf 16040911047)) (node (lf 3244315) (lf 7305712375291212873748) (lf 3244315) (lf 3244315)))) (node (node (node (lf 13221568645) (lf 3162451) (lf 7748515307749944885286) (lf 13221568645)) (node (lf 7046766631) (lf 8043537100045640073232) (lf 7046766631) (lf 7046766631)) (node (lf 15906611403) (lf 9150566940944269787182) (lf 15906611403) (lf 15906611403)) (node (lf 16443662515) (lf 1062968266563772504) (lf 16443662515) (lf 16443662515))) (node (node (lf 10537246853) (lf 3506557) (lf 107757508788272) (lf 10537246853)) (node (lf 102816619585683) (lf 1134999473395925016) (lf 102816619585683) (lf 102816619585683)) (node (lf 64327403610133) (lf 9298276037806919712880) (lf 64327403610133) (lf 64327403610133)) (node (lf 2056315) (lf 9002839845076273135624) (lf 2056315) (lf 2056315))) (node (node (lf 85771907383428) (lf 1116999920441557020) (lf 9002983983354093436978) (lf 85771907383428)) (node (lf 35737953443865) (lf 9297942725255005323292) (lf 35737953443865) (lf 35737953443865)) (node (lf 17181671640) (lf 1098959680724262932) (lf 17181671640) (lf 17181671640)) (node (lf 1958079) (lf 8707691942095406694412) (lf 1958079) (lf 1958079))) (node (node (lf 121508719730829) (lf 1135014320964337722) (lf 8117477227315245695044) (lf 121508719730829)) (node (lf 96718788228421268288241712) (lf 102266258800686) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 7315742795) (lf 103360469008444) (lf 7315742795) (lf 7315742795)) (node (lf 3326245) (lf 9002839851673342902292) (lf 3326245) (lf 3326245)))) (node (node (node (lf 11208417415) (lf 3227993) (lf 828755793683021866) (lf 11208417415)) (node (lf 11342758024) (lf 7084333429808762830864) (lf 11342758024) (lf 11342758024)) (node (lf 61028197556295) (lf 7896134310629814681664) (lf 61028197556295) (lf 61028197556295)) (node (lf 1135043461982863588) (lf 7231754255613330292744) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 1187857) (lf 864780748316999696) (lf 118753162035248) (lf 1187857)) (node (lf 4094107669) (lf 864791188308672536) (lf 4094107669) (lf 4094107669)) (node (lf 1108004270018969750) (lf 972852292678778888) (lf 1108004270018969750) (lf 1108004270018969750)) (node (lf 68727732084845) (lf 1098953083654373384) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 963870385950048390) (lf 11678277678) (lf 8707746009480191049784) (lf 963870385950048390)) (node (lf 32439015923739) (lf 963856087936303132) (lf 32439015923739) (lf 32439015923739)) (node (lf 1990887) (lf 93464864358442) (lf 1990887) (lf 1990887)) (node (lf 2105585) (lf 9002893890470824935436) (lf 2105585) (lf 2105585))) (node (node (lf 1319067) (lf 1135020366734786638) (lf 9003002007648207601732) (lf 1319067)) (node (lf 1614019) (lf 105565599039546) (lf 1614019) (lf 1614019)) (node (lf 13429788193594314408036) (lf 107759119622212) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3424565) (lf 8707745989688981749780) (lf 3424565) (lf 3424565))))) (node (node (node (node (lf 9518817189505810874372) (lf 3178821) (lf 765703199339659302) (lf 9518817189505810874372)) (node (lf 1319069) (lf 1135039058432458864) (lf 134148204068944) (lf 1319069)) (node (lf 15503909063) (lf 16643981396) (lf 15503909063) (lf 15503909063)) (node (lf 16040943791) (lf 972888576562495562) (lf 16040943791) (lf 16040943791))) (node (node (lf 1812045835) (lf 3309929) (lf 945853783786012720) (lf 1812045835)) (node (lf 61026184060967) (lf 981863889644453904) (lf 61026184060967) (lf 61026184060967)) (node (lf 102158438020456222141603906) (lf 981897974504915022) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 16577781943) (lf 8117315064743311228936) (lf 16577781943) (lf 16577781943))) (node (node (lf 87970662170764) (lf 117660831105048) (lf 6936804531906789441586) (lf 87970662170764)) (node (lf 101717107957927) (lf 1080981565829988376) (lf 101717107957927) (lf 101717107957927)) (node (lf 121510733439179) (lf 105012756348940) (lf 121510733439179) (lf 121510733439179)) (node (lf 139104664527069) (lf 747674507178983436) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 12550627475) (lf 16644333688) (lf 1062950674377801784) (lf 12550627475)) (node (lf 68723839311931) (lf 7084369471799921393704) (lf 68723839311931) (lf 68723839311931)) (node (lf 827461) (lf 12818645040) (lf 827461) (lf 827461)) (node (lf 3293453) (lf 882786895388868628) (lf 3293453) (lf 3293453)))) (node (node (node (lf 1089541) (lf 3293515) (lf 7231925408891845099558) (lf 1089541)) (node (lf 127005875314855) (lf 6420169578360718196752) (lf 127005875314855) (lf 127005875314855)) (node (lf 12175328513094792527882) (lf 864786791604420654) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 16175186156) (lf 134153237332048) (lf 16175186156) (lf 16175186156))) (node (node (lf 15944059559947) (lf 3408249) (lf 882808885621522480) (lf 15944059559947)) (node (lf 62126769446959) (lf 927827290380009496) (lf 62126769446959) (lf 62126769446959)) (node (lf 48933972369429) (lf 1117010363385823316) (lf 48933972369429) (lf 48933972369429)) (node (lf 136905775554745) (lf 1098953083654111240) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 14161436819) (lf 864776894858919964) (lf 9002893911361545863218) (lf 14161436819)) (node (lf 35737953558569) (lf 10469670940) (lf 35737953558569) (lf 35737953558569)) (node (lf 1810651) (lf 882786897200971796) (lf 1810651) (lf 1810651)) (node (lf 974959) (lf 76972793659404) (lf 974959) (lf 974959))) (node (node (lf 86322065875085) (lf 1135007172595253302) (lf 1062952873400860732) (lf 86322065875085)) (node (lf 138551351550108) (lf 1080956277062533160) (lf 138551351550108) (lf 138551351550108)) (node (lf 15503777959) (lf 990896933328093234) (lf 15503777959) (lf 15503777959)) (node (lf 3490077) (lf 801722104512135188) (lf 3490077) (lf 3490077)))) (node (node (node (lf 882786900221427845) (lf 3342675) (lf 891803991053746214) (lf 882786900221427845)) (node (lf 3825606697) (lf 95667175669776) (lf 3825606697) (lf 3825606697)) (node (lf 14832672909) (lf 7600923349557583544374) (lf 14832672909) (lf 14832672909)) (node (lf 16846315699) (lf 1062970465587028060) (lf 16846315699) (lf 16846315699))) (node (node (lf 5301739535) (lf 3408255) (lf 107759119401008) (lf 5301739535)) (node (lf 1089973376620322978) (lf 12885426200) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 64327135043605) (lf 74773166424072) (lf 64327135043605) (lf 64327135043605)) (node (lf 8255135803) (lf 8117414143935113560072) (lf 8255135803) (lf 8255135803))) (node (node (lf 10470203524) (lf 11274838056) (lf 7231970454783723536440) (lf 10470203524)) (node (lf 106115288719529) (lf 9297996768450533867548) (lf 106115288719529) (lf 106115288719529)) (node (lf 17181638816) (lf 860290894061338662) (lf 17181638816) (lf 17181638816)) (node (lf 8658067569) (lf 846753701128798220) (lf 8658067569) (lf 8658067569))) (node (node (lf 8117414155484147122316) (lf 981890282822516800) (lf 107759119499332) (lf 8117414155484147122316)) (node (lf 106115557171361) (lf 117659421818926) (lf 106115557171361) (lf 106115557171361)) (node (lf 16846266603) (lf 105015977771068) (lf 16846266603) (lf 16846266603)) (node (lf 3162411) (lf 846758099175309332) (lf 3162411) (lf 3162411)))) (node (node (node (lf 1122313) (lf 3440987) (lf 93465468076074) (lf 1122313)) (node (lf 1400875) (lf 8855220860888101011472) (lf 1400875) (lf 1400875)) (node (lf 131405532717255) (lf 9298086860234290741312) (lf 131405532717255) (lf 131405532717255)) (node (lf 138554908754148) (lf 6124985639985762959368) (lf 138554908754148) (lf 138554908754148))) (node (node (lf 18143082815497) (lf 1080953530431176720) (lf 134148203872304) (lf 18143082815497)) (node (lf 499733) (lf 927847081589604376) (lf 499733) (lf 499733)) (node (lf 48934106603545) (lf 1062954524547579912) (lf 48934106603545) (lf 48934106603545)) (node (lf 68726792364093) (lf 9002983960264349253640) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 84628054252200188107210772) (lf 12483584058) (lf 8707755016679445807160) (lf 84628054252200188107210772)) (node (lf 94905178124558541550665754) (lf 9298239962830412316700) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1925315) (lf 105014769811498) (lf 1925315) (lf 1925315)) (node (lf 3187075) (lf 8117513225325939146764) (lf 3187075) (lf 3187075))) (node (node (lf 1269911) (lf 119859854393428) (lf 1098987168514834502) (lf 1269911)) (node (lf 1613893) (lf 136351925076026) (lf 1613893) (lf 1613893)) (node (lf 1639378441600868452) (lf 909835989198389318) (lf 1639378441600868452) (lf 1639378441600868452)) (node (lf 3473719) (lf 7748542319452104507412) (lf 3473719) (lf 3473719))))) (node (node (node (node (lf 1335429) (lf 3293509) (lf 846767993437683750) (lf 1335429)) (node (lf 1368227) (lf 702640708586242064) (lf 990907373722501202) (lf 1368227)) (node (lf 13356277897) (lf 138552827412566) (lf 13356277897) (lf 13356277897)) (node (lf 8855513644349823500462) (lf 1062960569982378058) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 5033385995) (lf 3244397) (lf 1098976173398310960) (lf 5033385995)) (node (lf 96218744414351) (lf 8043744265628499492880) (lf 96218744414351) (lf 96218744414351)) (node (lf 133605361377491) (lf 8043744299713359953998) (lf 133605361377491) (lf 133605361377491)) (node (lf 66528440393817) (lf 6936741458422261956616) (lf 66528440393817) (lf 66528440393817))) (node (node (lf 1812111379) (lf 136350381572120) (lf 9002839868166017318962) (lf 1812111379)) (node (lf 135802102669479) (lf 1135043453861691416) (lf 135802102669479) (lf 135802102669479)) (node (lf 990912328639266970) (lf 972854491702034444) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 9445872513900345131228) (lf 765688905688498188) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 14698373275) (lf 107214061338670) (lf 7969876248729490063420) (lf 14698373275)) (node (lf 4362575901) (lf 7600923341861002149928) (lf 4362575901) (lf 4362575901)) (node (lf 134156258156740) (lf 134153237332016) (lf 134156258156740) (lf 134156258156740)) (node (lf 3490065) (lf 945837291111579668) (lf 3490065) (lf 3490065)))) (node (node (node (lf 1409392645) (lf 3457359) (lf 9002812839971183280166) (lf 1409392645)) (node (lf 8486322024707362447522) (lf 9150287701274697891856) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 13893197963) (lf 8855364992568851546158) (lf 13893197963) (lf 13893197963)) (node (lf 1990771) (lf 115461539561554) (lf 1990771) (lf 1990771))) (node (node (lf 1206980094170578948) (lf 3506553) (lf 945859281344233520) (lf 1206980094170578948)) (node (lf 62125695639569) (lf 11274616856) (lf 62125695639569) (lf 62125695639569)) (node (lf 64327135158341) (lf 1135039055815114836) (lf 64327135158341) (lf 64327135158341)) (node (lf 136905641107641) (lf 801715507442368520) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 1946361877) (lf 107212853379100) (lf 909824988243640370) (lf 1946361877)) (node (lf 66524279136297) (lf 136349911810076) (lf 66524279136297) (lf 66524279136297)) (node (lf 14832853149) (lf 972882532805312532) (lf 14832853149) (lf 14832853149)) (node (lf 2105591) (lf 801717704855011340) (lf 2105591) (lf 2105591))) (node (node (lf 88521223348365) (lf 102265520816186) (lf 972880880585080892) (lf 88521223348365)) (node (lf 516143) (lf 8855401018067335692328) (lf 516143) (lf 516143)) (node (lf 108807751488355205487820840) (lf 860290895269298232) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (node (lf 3440927) (lf 7231952420594004721684) (lf 3440927) (lf 3440927)))) (node (node (node (lf 4765048839) (lf 3539285) (lf 945847188192903206) (lf 4765048839)) (node (lf 7046897705) (lf 113259361976336) (lf 7046897705) (lf 7046897705)) (node (lf 120959836651660) (lf 9150512902146787754038) (lf 120959836651660) (lf 120959836651660)) (node (lf 8389566579) (lf 134153237332072) (lf 8389566579) (lf 8389566579))) (node (node (lf 11745239183) (lf 3539327) (lf 108858631045168) (lf 11745239183)) (node (lf 466995) (lf 14630469656) (lf 466995) (lf 466995)) (node (lf 48934106587207) (lf 882810539452432392) (lf 48934106587207) (lf 48934106587207)) (node (lf 16980598971) (lf 7748515291257270468616) (lf 16980598971) (lf 16980598971))) (node (node (lf 3691192343) (lf 92369916166184) (lf 846777891995222072) (lf 3691192343)) (node (lf 105565532897448) (lf 8855301932278463594524) (lf 105565532897448) (lf 105565532897448)) (node (lf 942187) (lf 105014769352746) (lf 942187) (lf 942187)) (node (lf 8657969217) (lf 846753702739410956) (lf 8657969217) (lf 8657969217))) (node (node (lf 778273) (lf 1135012670153392192) (lf 8117513256112264724548) (lf 778273)) (node (lf 9445602264933595545760) (lf 138550143057966) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 16040943787) (lf 107764957970500) (lf 16040943787) (lf 16040943787)) (node (lf 3457327) (lf 846758100785922068) (lf 3457327) (lf 3457327)))) (node (node (node (lf 9740061023700435124228) (lf 3244381) (lf 7231952432688632627242) (lf 9740061023700435124228)) (node (lf 1342130966160039946) (lf 8855256889685120040976) (lf 1342130966160039946) (lf 1342130966160039946)) (node (lf 113813011087502) (lf 1116998268757901376) (lf 113813011087502) (lf 113813011087502)) (node (lf 8121147447) (lf 6936642379230459625480) (lf 8121147447) (lf 8121147447))) (node (node (lf 44533509398541) (lf 89620666875928) (lf 1062964968028782640) (lf 44533509398541)) (node (lf 11363716799950966112276) (lf 1116998268757737496) (lf 11363716799950966112276) (lf 11363716799950966112276)) (node (lf 1549287205854937112) (lf 1098953083654496264) (lf 1549287205854937112) (lf 1549287205854937112)) (node (lf 114852675792889672121417788) (lf 1098953083654569992) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 1269787) (lf 13825761358) (lf 972878680488017976) (lf 1269787)) (node (lf 103916399583387) (lf 105564391079976) (lf 103916399583387) (lf 103916399583387)) (node (lf 1597603) (lf 107764957872176) (lf 1597603) (lf 1597603)) (node (lf 3252619) (lf 747678905225494548) (lf 3252619) (lf 3252619))) (node (node (lf 1564823) (lf 138549404860500) (lf 8117513259410799607882) (lf 1564823)) (node (lf 11953940565910645915652) (lf 117660629778496) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 16980517101) (lf 972886377539240006) (lf 16980517101) (lf 16980517101)) (node (lf 3391803) (lf 990873288056635412) (lf 3391803) (lf 3391803))))) (node (node (node (node (lf 1335431) (lf 3227975) (lf 91264834207782) (lf 1335431)) (node (lf 1368103) (lf 819734300642705424) (lf 9003074072938827055186) (lf 1368103)) (node (lf 118760544960648) (lf 136355548954736) (lf 118760544960648) (lf 118760544960648)) (node (lf 62129722695729) (lf 118760074313808) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 11476770955) (lf 3375473) (lf 909828284765110320) (lf 11476770955)) (node (lf 855780147877691534) (lf 9298140877041540218896) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 1089990970954113218) (lf 8855419053356566134862) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 66527500640313) (lf 828737101985349640) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 10134659219) (lf 10940022812) (lf 8117414167024857743410) (lf 10134659219)) (node (lf 9076653869361651925142) (lf 7895963154052764991516) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1810525) (lf 1062926485121916940) (lf 1810525) (lf 1810525)) (node (lf 9335178535360133824700) (lf 801717702841729036) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 51129237020685) (lf 837769597188259894) (lf 891816085681651772) (lf 51129237020685)) (node (lf 106115557187741) (lf 9150449844055423057960) (lf 106115557187741) (lf 106115557187741)) (node (lf 7047274567) (lf 882803389875388466) (lf 7047274567) (lf 7047274567)) (node (lf 3408153) (lf 1062930883168043028) (lf 3408153) (lf 3408153)))) (node (node (node (lf 4630683653) (lf 3244369) (lf 7969840207837843128358) (lf 4630683653)) (node (lf 1384489) (lf 6715371526736136437776) (lf 1384489) (lf 1384489)) (node (lf 8634058124478159274122) (lf 8043744282121173909550) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 111830139851395719213236274) (lf 1098993765584724050) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 10537246859) (lf 3375485) (lf 1062952873400696880) (lf 10537246859)) (node (lf 11216124835161333678096) (lf 92364614205464) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 64327672078421) (lf 9298140915524447191126) (lf 64327672078421) (lf 64327672078421)) (node (lf 9445854497302812229816) (lf 828737103596027912) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 5704458261) (lf 981891931620196380) (lf 990889780731052082) (lf 5704458261)) (node (lf 8120705081) (lf 7895990175650529263644) (lf 8120705081) (lf 8120705081)) (node (lf 16980353181) (lf 81370840555540) (lf 16980353181) (lf 16980353181)) (node (lf 2056431) (lf 828739302619283468) (lf 2056431) (lf 2056431))) (node (node (lf 121508719763613) (lf 981891933633462330) (lf 9003074060844199149628) (lf 121508719763613)) (node (lf 1564847) (lf 9150666016837537234984) (lf 1564847) (lf 1564847)) (node (lf 13282196226605860028456) (lf 1098983324787834936) (lf 13282196226605860028456) (lf 13282196226605860028456)) (node (lf 3195173) (lf 7969822183543728963604) (lf 3195173) (lf 3195173)))) (node (node (node (lf 11208302727) (lf 3490135) (lf 1062940778773151782) (lf 11208302727)) (node (lf 57728185999369) (lf 131951059927056) (lf 57728185999369) (lf 57728185999369)) (node (lf 129757137633420) (lf 9298023806540972556346) (lf 129757137633420) (lf 129757137633420)) (node (lf 8389566549) (lf 6272523563778688778248) (lf 8389566549) (lf 8389566549))) (node (node (lf 11745222791) (lf 10939924496) (lf 111057654333488) (lf 11745222791)) (node (lf 417813) (lf 864786790262095896) (lf 417813) (lf 417813)) (node (lf 118211661586583) (lf 909832137216704520) (lf 118211661586583) (lf 118211661586583)) (node (lf 16846250171) (lf 9002920909869565952008) (lf 16846250171) (lf 16846250171))) (node (node (lf 14429642899) (lf 981877083783847976) (lf 7748515317645549535288) (lf 14429642899)) (node (lf 1116998273120780456) (lf 7896134290838605381660) (lf 1116998273120780456) (lf 1116998273120780456)) (node (lf 1990885) (lf 882798991828877354) (lf 1990885) (lf 1990885)) (node (lf 17249050817) (lf 882782498147827724) (lf 17249050817) (lf 17249050817))) (node (node (lf 778267) (lf 963883583041880142) (lf 972885278631592004) (lf 778267)) (node (lf 565315) (lf 119858981978166) (lf 565315) (lf 565315)) (node (lf 1941613) (lf 972885278027612228) (lf 1941613) (lf 1941613)) (node (lf 3244337) (lf 882786896194338836) (lf 3244337) (lf 3244337)))) (node (node (node (lf 9731907719) (lf 3514795) (lf 7453367404769078444074) (lf 9731907719)) (node (lf 129204361715851) (lf 7896071233846752313360) (lf 129204361715851) (lf 129204361715851)) (node (lf 62127843434513) (lf 9150548936441364922432) (lf 62127843434513) (lf 62127843434513)) (node (lf 7986667575) (lf 8117233999950018412552) (lf 7986667575) (lf 7986667575))) (node (node (lf 82209907356971112272592904) (lf 1597464) (lf 1062968266563715120) (lf 82209907356971112272592904)) (node (lf 65424767508519) (lf 981897974504865816) (lf 65424767508519) (lf 65424767508519)) (node (lf 2040025) (lf 105012756086796) (lf 2040025) (lf 2040025)) (node (lf 139105067245757) (lf 6936642381429482881036) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 3959644179) (lf 1597524) (lf 1098979471933440056) (lf 3959644179)) (node (lf 7010609527555859234970) (lf 119858042454056) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 7852597349) (lf 111063492804656) (lf 7852597349) (lf 7852597349)) (node (lf 3326211) (lf 747678908983590932) (lf 3326211) (lf 3326211))) (node (node (lf 2214830105) (lf 981902379597906006) (lf 972892974139195472) (lf 2214830105)) (node (lf 47834057990151) (lf 138551351017536) (lf 47834057990151) (lf 47834057990151)) (node (lf 7584211023) (lf 1062958376529264710) (lf 7584211023) (lf 7584211023)) (node (lf 3350935) (lf 8117513229723985657876) (lf 3350935) (lf 3350935)))))) (node (node (node (node (node (lf 90117) (lf 3506497) (lf 1062930883168501780) (lf 90117)) (node (lf 4362346513) (lf 1080983768276009050) (lf 1098997064119550032) (lf 4362346513)) (node (lf 14430101703) (lf 136353267253326) (lf 14430101703) (lf 14430101703)) (node (lf 16175194319) (lf 111057050402890) (lf 16175194319) (lf 16175194319))) (node (node (lf 756683911430455428) (lf 3178857) (lf 846774590507466800) (lf 756683911430455428)) (node (lf 8633913991695749628042) (lf 7896134284241535614992) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 184725470322704) (lf 9298239982621621616704) (lf 184725470322704) (lf 184725470322704)) (node (lf 16577880279) (lf 6936723444023752441864) (lf 16577880279) (lf 16577880279))) (node (node (lf 720655664502898824) (lf 113262784528408) (lf 129749620686896) (lf 720655664502898824)) (node (lf 93696104730989123407855654) (lf 136347495596056) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 104576584825608357357961290) (lf 891789698409218060) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 141304224719037) (lf 666609717644263436) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 10537361547) (lf 16107462768) (lf 8707836081472738623544) (lf 10537361547)) (node (lf 1548349) (lf 7895990182247599030312) (lf 1548349) (lf 1548349)) (node (lf 893029) (lf 115455096930352) (lf 893029) (lf 893029)) (node (lf 3178765) (lf 801722100888240148) (lf 3178765) (lf 3178765)))) (node (node (node (lf 1335443) (lf 3195211) (lf 1062940778772693030) (lf 1335443)) (node (lf 96218610196615) (lf 1134986279256260624) (lf 96218610196615) (lf 96218610196615)) (node (lf 1663051) (lf 8043600166933097791534) (lf 1663051) (lf 1663051)) (node (lf 111225898279995991730552880) (lf 6980100176) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 13624500363) (lf 3277173) (lf 101162049536048) (lf 13624500363)) (node (lf 26941189333009) (lf 783712100156669976) (lf 26941189333009) (lf 26941189333009)) (node (lf 51133264076883) (lf 9298276019115222040654) (lf 51133264076883) (lf 51133264076883)) (node (lf 113643749955258445145505848) (lf 990866690986606600) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 14161207443) (lf 837759151358033948) (lf 7969876243231931924530) (lf 14161207443)) (node (lf 3825655849) (lf 102265050841116) (lf 3825655849) (lf 3825655849)) (node (lf 1567320846287716436) (lf 828743699524943892) (lf 1567320846287716436) (lf 1567320846287716436)) (node (lf 1056863) (lf 909804095509233676) (lf 1056863) (lf 1056863))) (node (node (lf 85837127663781805736280076) (lf 1080963977066709046) (lf 972880879511273532) (lf 85837127663781805736280076)) (node (lf 1135012671898730652) (lf 9150512894450206359592) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 16040911015) (lf 97862910869554) (lf 16040911015) (lf 16040911015)) (node (lf 3375389) (lf 7453286327881157722132) (lf 3375389) (lf 3375389)))) (node (node (node (lf 10000375941) (lf 3195219) (lf 882796793409601574) (lf 10000375941)) (node (lf 57727649128487) (lf 8855193839290336739344) (lf 57727649128487) (lf 57727649128487)) (node (lf 14832722061) (lf 9150666020136072118318) (lf 14832722061) (lf 14832722061)) (node (lf 16577880275) (lf 1098997069152944216) (lf 16577880275) (lf 16577880275))) (node (node (lf 702640716170477700) (lf 3539325) (lf 945863679390810160) (lf 702640716170477700)) (node (lf 133603213631667) (lf 11677319192) (lf 133603213631667) (lf 133603213631667)) (node (lf 64327672045637) (lf 630578720997998600) (lf 64327672045637) (lf 64327672045637)) (node (lf 8389615731) (lf 7231970428395444469768) (lf 8389615731) (lf 8389615731))) (node (node (lf 10470203538) (lf 1134996726765027356) (lf 1062947375842918450) (lf 10470203538)) (node (lf 66524816023593) (lf 9150404801462079504412) (lf 66524816023593) (lf 66524816023593)) (node (lf 14765719712) (lf 860280998456541222) (lf 14765719712) (lf 14765719712)) (node (lf 1153058960071049406) (lf 7231970430594467725324) (lf 1153058960071049406) (lf 1153058960071049406))) (node (node (lf 8117288054694580748428) (lf 927847087293972544) (lf 909834883848290372) (lf 8117288054694580748428)) (node (lf 96718788228421268288241696) (lf 105564793733166) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 7315742763) (lf 945860937725395004) (lf 7315742763) (lf 7315742763)) (node (lf 3162407) (lf 7231970434992514236436) (lf 3162407) (lf 3162407)))) (node (node (node (lf 13355901063) (lf 3277145) (lf 846770192460939306) (lf 13355901063)) (node (lf 101166412513416) (lf 783705505637187600) (lf 101166412513416) (lf 101166412513416)) (node (lf 100949364644900102929465358) (lf 8043708263219759530048) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 1135043461982863588) (lf 630578721601978376) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 26939175854093) (lf 89619862028304) (lf 120952453726256) (lf 26939175854093)) (node (lf 466965) (lf 927841584031383576) (lf 466965) (lf 466965)) (node (lf 1108003719927611542) (lf 990866691188293640) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 68727329366109) (lf 7969939270536971042824) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 48929945329673) (lf 13087653934) (lf 9002893914660080746552) (lf 48929945329673)) (node (lf 67623924949035) (lf 1080949679992766492) (lf 67623924949035) (lf 67623924949035)) (node (lf 1892547) (lf 972882534281707562) (lf 1892547) (lf 1892547)) (node (lf 17248952513) (lf 990868890010124300) (lf 17248952513) (lf 17248952513))) (node (node (lf 1319063) (lf 1135020368882270286) (lf 1062957271447568452) (lf 1319063)) (node (lf 1630403) (lf 113262180548666) (lf 1630403) (lf 1630403)) (node (lf 1639371844329750628) (lf 1062957271447494724) (lf 1639371844329750628) (lf 1639371844329750628)) (node (lf 3359031) (lf 9002893894868871446548) (lf 3359031) (lf 3359031))))) (node (node (node (node (lf 1106053) (lf 3195205) (lf 765703203097755686) (lf 1106053)) (node (lf 12953329809) (lf 1135039060579942512) (lf 1099008059235991632) (lf 12953329809)) (node (lf 14430036103) (lf 16912449620) (lf 14430036103) (lf 14430036103)) (node (lf 16040911055) (lf 990902975072010314) (lf 16040911055) (lf 16040911055))) (node (node (lf 2885787659) (lf 3342697) (lf 972875381952888880) (lf 2885787659)) (node (lf 91277957943850287122169870) (lf 1080943082922999824) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 102157552558725185994768402) (lf 1080977167783460942) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 16577650871) (lf 747672311913824264) (lf 16577650871) (lf 16577650871))) (node (node (lf 87970662170760) (lf 119857706909720) (lf 828760193340211250) (lf 87970662170760)) (node (lf 101717107957911) (lf 1135024762163740696) (lf 101717107957911) (lf 101717107957911)) (node (lf 138003542139091) (lf 76972189941772) (lf 138003542139091) (lf 138003542139091)) (node (lf 139104664527037) (lf 7231871351402665394188) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 14698111123) (lf 16644595832) (lf 9003074058645175894072) (lf 14698111123)) (node (lf 4094124061) (lf 7600878305864728363048) (lf 4094124061) (lf 4094124061)) (node (lf 16443613413) (lf 6980100144) (lf 16443613413) (lf 16443613413)) (node (lf 3326221) (lf 891794094777827348) (lf 3326221) (lf 3326221)))) (node (node (node (lf 872488965) (lf 3342667) (lf 7305712385186817523750) (lf 872488965)) (node (lf 100617059360903) (lf 7084252365015470014480) (lf 100617059360903) (lf 100617059360903)) (node (lf 12175328519691862294538) (lf 7896071250339426730030) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 140753663541484) (lf 134148203995216) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 15944059559941) (lf 3424633) (lf 891816085010481200) (lf 15944059559941)) (node (lf 62125695688721) (lf 85767544340504) (lf 62125695688721) (lf 62125695688721)) (node (lf 51132995625029) (lf 1135024762163740756) (lf 51132995625029) (lf 51132995625029)) (node (lf 136905775325369) (lf 6789203534629336137736) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 7748434236364146507923) (lf 927831143905607708) (lf 891810588123512882) (lf 7748434236364146507923)) (node (lf 35737953558553) (lf 117658213859356) (lf 35737953558553) (lf 35737953558553)) (node (lf 16980353243) (lf 909808494965243924) (lf 16980353243) (lf 16980353243)) (node (lf 974943) (lf 1062926485121531916) (lf 974943) (lf 974943))) (node (node (lf 103914386186389) (lf 1135014320695902262) (lf 1098981670956695612) (lf 103914386186389)) (node (lf 532543) (lf 1116985074618368040) (lf 532543) (lf 532543)) (node (lf 1108016365720617126) (lf 105015306682418) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 3522845) (lf 8707664924895688933396) (lf 3522845) (lf 3522845)))) (node (node (node (lf 1105927) (lf 3375445) (lf 909818391173873702) (lf 1105927)) (node (lf 3288670217) (lf 100065222246416) (lf 3288670217) (lf 3288670217)) (node (lf 15906414733) (lf 864791189650931766) (lf 15906414733) (lf 15906414733)) (node (lf 16309182643) (lf 1098999263142862940) (lf 16309182643) (lf 16309182643))) (node (node (lf 5301985295) (lf 3441023) (lf 1062957271447273520) (lf 5301985295)) (node (lf 1089971177395601554) (lf 13825064984) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 102762974726248130400632852) (lf 860285394489851912) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 16980599027) (lf 846751503716155400) (lf 16980599027) (lf 16980599027))) (node (node (lf 1237015) (lf 13087604776) (lf 7305757431078695960632) (lf 1237015)) (node (lf 136902151184567) (lf 7600923335263932383260) (lf 136902151184567) (lf 136902151184567)) (node (lf 843877) (lf 909832139229970470) (lf 843877) (lf 843877)) (node (lf 8658067521) (lf 7748479264659274694668) (lf 8658067521) (lf 8658067521))) (node (node (lf 8117414157133615890572) (lf 1080969474624847936) (lf 1062957271447371844) (lf 8117414157133615890572)) (node (lf 141300197728441) (lf 119858445107246) (lf 141300197728441) (lf 141300197728441)) (node (lf 15906726091) (lf 891820491177246788) (lf 15906726091) (lf 15906726091)) (node (lf 3309867) (lf 7748479269057321205780) (lf 3309867) (lf 3309867)))) (node (node (node (lf 13745036271623) (lf 3490139) (lf 1098971775351783466) (lf 13745036271623)) (node (lf 58827831894059) (lf 9150368766067990708240) (lf 58827831894059) (lf 58827831894059)) (node (lf 113813078204559) (lf 963875879145603136) (lf 113813078204559) (lf 113813078204559)) (node (lf 138555110105316) (lf 666607514862911496) (lf 138555110105316) (lf 138555110105316))) (node (node (lf 26939175837705) (lf 1116982327450206224) (lf 972892974139195440) (lf 26939175837705)) (node (lf 958525) (lf 963875879145439256) (lf 958525) (lf 958525)) (node (lf 66526426882073) (lf 1062924286098661384) (lf 66526426882073) (lf 66526426882073)) (node (lf 114852675792889672658419804) (lf 990866691792273416) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 84628054252196339615170568) (lf 13087752250) (lf 7969903268128231079992) (lf 84628054252196339615170568)) (node (lf 103916399648939) (lf 95668786282536) (lf 103916399648939) (lf 103916399648939)) (node (lf 1925283) (lf 105015306240048) (lf 1925283) (lf 1925283)) (node (lf 3195139) (lf 9002956940865608237068) (lf 3195139) (lf 3195139))) (node (node (lf 1269903) (lf 131952334995540) (lf 9002956972751445442630) (lf 1269903)) (node (lf 1459221260487139394) (lf 138550948364346) (lf 1459221260487139394) (lf 1459221260487139394)) (node (lf 16175177963) (lf 909835982755938374) (lf 16175177963) (lf 16175177963)) (node (lf 3506487) (lf 909808495569223700) (lf 3506487) (lf 3506487))))) (node (node (node (node (lf 1597573) (lf 3342661) (lf 882796790993518630) (lf 1597573)) (node (lf 1400995) (lf 756683904919994384) (lf 8707854110164899299410) (lf 1400995)) (node (lf 14564253833) (lf 131956025983066) (lf 14564253833) (lf 14564253833)) (node (lf 1974385) (lf 1098989367538212938) (lf 1974385) (lf 1974385))) (node (node (lf 5033517067) (lf 3260781) (lf 846777889042399280) (lf 5033517067)) (node (lf 131403384971431) (lf 8855401004873196158992) (lf 131403384971431) (lf 131403384971431)) (node (lf 120410953375891) (lf 8855401038958056620110) (lf 120410953375891) (lf 120410953375891)) (node (lf 66528306077785) (lf 765686710423339016) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 5570207763) (lf 138549404860440) (lf 7231970451485188653106) (lf 5570207763)) (node (lf 135801968418983) (lf 92369446043676) (lf 135801968418983) (lf 135801968418983)) (node (lf 1126020867820241050) (lf 990868890211549196) (lf 1126020867820241050) (lf 1126020867820241050)) (node (lf 9445872513900345131196) (lf 7231889365801174908940) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 8043618171440365453450) (lf 1116988373153112110) (lf 882808888037507132) (lf 8043618171440365453450)) (node (lf 8389140541) (lf 864783493069537320) (lf 8389140541) (lf 8389140541)) (node (lf 1892455) (lf 134148203995184) (lf 1892455) (lf 1892455)) (node (lf 3522833) (lf 972858889278455828) (lf 3522833) (lf 3522833)))) (node (node (node (lf 106501) (lf 3490127) (lf 828753596270444582) (lf 106501)) (node (lf 8486285992611741450374) (lf 9297861653864642740240) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 15772377291) (lf 9150512897748741242926) (lf 15772377291) (lf 15772377291)) (node (lf 7852679251) (lf 115455701016658) (lf 7852679251) (lf 7852679251))) (node (node (lf 1206980094371930116) (lf 3539321) (lf 972880879511109680) (lf 1206980094371930116)) (node (lf 62126769446929) (lf 783718697226534936) (lf 62126769446929) (lf 62126769446929)) (node (lf 46734814781461) (lf 1135043453861691476) (lf 46734814781461) (lf 46734814781461)) (node (lf 141303956054201) (lf 9002812823478508863496) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 46731190542357) (lf 963859940924637212) (lf 9002920932959310135346) (lf 46731190542357)) (node (lf 66524279136281) (lf 138548935098396) (lf 66524279136281) (lf 66524279136281)) (node (lf 2072797) (lf 972858889748545556) (lf 2072797) (lf 2072797)) (node (lf 2105583) (lf 801717706465624076) (lf 2105583) (lf 2105583))) (node (node (lf 103914654638229) (lf 107214866645050) (lf 8707836083671761879100) (lf 103914654638229)) (node (lf 1581247) (lf 9150548923247225389096) (lf 1581247) (lf 1581247)) (node (lf 13282160193960349040680) (lf 882810542673657912) (lf 13282160193960349040680) (lf 13282160193960349040680)) (node (lf 3490079) (lf 7305739396888977145876) (lf 3490079) (lf 3490079)))) (node (node (node (lf 79187223900077411688054791) (lf 3359063) (lf 9002956955159259398182) (lf 79187223900077411688054791)) (node (lf 7046766601) (lf 9664364560) (lf 7046766601) (lf 7046766601)) (node (lf 129755929673868) (lf 8855401025763917086774) (lf 129755929673868) (lf 129755929673868)) (node (lf 68727597867093) (lf 134148204068959) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 13892722831) (lf 89619861536784) (lf 1062958370958917680) (lf 13892722831)) (node (lf 3825623061) (lf 16107044888) (lf 3825623061) (lf 3825623061)) (node (lf 103367511432038939215151126) (lf 882780300131205128) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 16846315739) (lf 7969876220142187741192) (lf 16846315739) (lf 16846315739))) (node (node (lf 5838675991) (lf 107213658685480) (lf 8707709980683172020280) (lf 5838675991)) (node (lf 1116998273120780456) (lf 9150449837458353291292) (lf 1116998273120780456) (lf 1116998273120780456)) (node (lf 13060808272824844976194) (lf 860285396771553322) (lf 13060808272824844976194) (lf 13060808272824844976194)) (node (lf 17249050873) (lf 8707709956493916209164) (lf 17249050873) (lf 17249050873))) (node (node (lf 221207) (lf 113260637093966) (lf 945863680867319876) (lf 221207)) (node (lf 1153027620231151776) (lf 105565330604086) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 16846250187) (lf 107758515519556) (lf 16846250187) (lf 16846250187)) (node (lf 3506479) (lf 8707709960891962720276) (lf 3506479) (lf 3506479)))) (node (node (node (lf 9740061028098481635332) (lf 3277149) (lf 828755795293700138) (lf 9740061028098481635332)) (node (lf 1342130966965346314) (lf 9150404794865009737744) (lf 1342130966965346314) (lf 1342130966965346314)) (node (lf 130855776895118) (lf 1135012667535818816) (lf 130855776895118) (lf 130855776895118)) (node (lf 7986896983) (lf 7231790284410349322248) (lf 7986896983) (lf 7986896983))) (node (node (lf 44533509398537) (lf 107212852920344) (lf 1098993765584617520) (lf 44533509398537)) (node (lf 1499191) (lf 1135012667535654936) (lf 1499191) (lf 1499191)) (node (lf 1777879) (lf 666609717040283660) (lf 1777879) (lf 1777879)) (node (lf 114852675792886373586534460) (lf 666609713886167052) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 1946378259) (lf 13826023502) (lf 990893079265935416) (lf 1946378259)) (node (lf 138001394393259) (lf 113260972589096) (lf 138001394393259) (lf 138001394393259)) (node (lf 8929278100447367282850) (lf 107758515421232) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3285391) (lf 6936723450620822208532) (lf 3285391) (lf 3285391))) (node (node (lf 1564815) (lf 138546787287107) (lf 9002956974950468698186) (lf 1564815)) (node (lf 1876165) (lf 119859653066816) (lf 1876165) (lf 1876165)) (node (lf 16980484325) (lf 990900776048754758) (lf 16980484325) (lf 16980484325)) (node (lf 3440955) (lf 81370840432660) (lf 3440955) (lf 3440955))))) (node (node (node (node (lf 1597575) (lf 3260743) (lf 945847186716229670) (lf 1597575)) (node (lf 30239724216359) (lf 864770297587499024) (lf 9003002018643323879512) (lf 30239724216359)) (node (lf 13289160840) (lf 138554572243056) (lf 13289160840) (lf 13289160840)) (node (lf 62129722499121) (lf 118753631862864) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 13624254603) (lf 3457393) (lf 101160438923312) (lf 13624254603)) (node (lf 1071961176664260774) (lf 9150666003643397701648) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 981902380672499858) (lf 9150566958536455831630) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 113643749955258445950943320) (lf 846751500763267080) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 10403094675) (lf 10469531676) (lf 846774593460338738) (lf 10403094675)) (node (lf 9076653869361651826838) (lf 8043537106642709839900) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 68725718605909) (lf 1098955282677751820) (lf 68725718605909) (lf 68725718605909)) (node (lf 9445872510601273245884) (lf 828739301008605196) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 51131384569877) (lf 927841589735833654) (lf 7969885255928744820796) (lf 51131384569877)) (node (lf 139101174472891) (lf 9298023796645367906344) (lf 139101174472891) (lf 139101174472891)) (node (lf 7047274535) (lf 891817741525762098) (lf 7047274535) (lf 7047274535)) (node (lf 3424537) (lf 1098959680723877908) (lf 3424537) (lf 3424537)))) (node (node (node (lf 565253) (lf 3260753) (lf 846767996390572070) (lf 565253)) (node (lf 3288670247) (lf 7084306408210998558736) (lf 3288670247) (lf 3288670247)) (node (lf 14832722117) (lf 8855401021365870575662) (lf 14832722117) (lf 14832722117)) (node (lf 16577896691) (lf 990910671653404760) (lf 16577896691) (lf 16577896691))) (node (node (lf 86321394720901) (lf 3391869) (lf 1098981670956531760) (lf 86321394720901)) (node (lf 11216124835161333628944) (lf 963862685005709336) (lf 11216124835161333628944) (lf 11216124835161333628944)) (node (lf 51133264076821) (lf 9150666042126304673878) (lf 51133264076821) (lf 51133264076821)) (node (lf 1121531563521802424) (lf 7969822176946659196936) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 5704491029) (lf 1080953531236483100) (lf 97863514849330) (lf 5704491029)) (node (lf 3825541145) (lf 8043564128240474112028) (lf 3825541145) (lf 3825541145)) (node (lf 778331) (lf 1062954525352886292) (lf 778331) (lf 778331)) (node (lf 2056383) (lf 7969822179145682452492) (lf 2056383) (lf 2056383))) (node (node (lf 103914386137229) (lf 1080966176089964602) (lf 891820483728162884) (lf 103914386137229)) (node (lf 1581121) (lf 9298239969427482083368) (lf 1581121) (lf 1581121)) (node (lf 1925227) (lf 882810542942093372) (lf 1925227) (lf 1925227)) (node (lf 3227941) (lf 8117396136133673811988) (lf 3227941) (lf 3227941)))) (node (node (node (lf 13355786375) (lf 3539287) (lf 1098969576328986662) (lf 13355786375)) (node (lf 101716168335497) (lf 136349106503696) (lf 101716168335497) (lf 101716168335497)) (node (lf 1695823) (lf 8043744288718243676218) (lf 1695823) (lf 1695823)) (node (lf 112434676557187077582389332) (lf 630578717843881992) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 13892706439) (lf 13087408144) (lf 1062960569982206000) (lf 13892706439)) (node (lf 958515) (lf 981880382318559256) (lf 958515) (lf 958515)) (node (lf 1108004270019068102) (lf 909801897895477256) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 16846119099) (lf 972852292208951304) (lf 16846119099) (lf 16846119099))) (node (node (lf 12282159239) (lf 1080956280485314600) (lf 7969876246530466807864) (lf 12282159239)) (node (lf 136352328261800) (lf 8043708243428550230044) (lf 136352328261800) (lf 136352328261800)) (node (lf 1876163) (lf 891817740988891178) (lf 1876163) (lf 1876163)) (node (lf 17249018097) (lf 7748515293456293724172) (lf 17249018097) (lf 17249018097))) (node (node (lf 188431) (lf 981897979403911246) (lf 8707836088069808390212) (lf 188431)) (node (lf 581699) (lf 131953610063926) (lf 581699) (lf 581699)) (node (lf 68727060930667) (lf 990899676537126980) (lf 68727060930667) (lf 68727060930667)) (node (lf 3326257) (lf 7748515297854340235284) (lf 3326257) (lf 3326257)))) (node (node (node (lf 11342520455) (lf 3162467) (lf 882798990822244394) (lf 11342520455)) (node (lf 837765199679471754) (lf 8043645186436697161744) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 184725470322766) (lf 9298122889031309770816) (lf 184725470322766) (lf 184725470322766)) (node (lf 16712130803) (lf 666607518621007880) (lf 16712130803) (lf 16712130803))) (node (node (lf 82209907429036952849072140) (lf 102265520603160) (lf 1098997064119550000) (lf 82209907429036952849072140)) (node (lf 30239992635415) (lf 1080977167783411736) (lf 30239992635415) (lf 30239992635415)) (node (lf 1794139) (lf 76972189679628) (lf 1794139) (lf 1794139)) (node (lf 139105067180253) (lf 7231790286609372577804) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 3959644171) (lf 14362632278) (lf 8117513249515194957880) (lf 3959644171)) (node (lf 9224227824150620029098) (lf 131952670539816) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 7047258181) (lf 111057050353712) (lf 7047258181) (lf 7047258181)) (node (lf 3457287) (lf 9002758786880050085908) (lf 3457287) (lf 3457287))) (node (node (lf 2214830097) (lf 1080981569252753494) (lf 990907372917112912) (lf 2214830097)) (node (lf 12027736550504854511682) (lf 13825114190) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 7584210991) (lf 1062958370959122502) (lf 7584210991) (lf 7584210991)) (node (lf 3375425) (lf 945837292588253204) (lf 3375425) (lf 3375425)))))) (node (node (node (node (node (lf 548869) (lf 3522881) (lf 1098959680724336660) (lf 548869)) (node (lf 10805813393) (lf 1135026965952036954) (lf 1098999263142838352) (lf 10805813393)) (node (lf 15503843527) (lf 14362001492) (lf 15503843527) (lf 15503843527)) (node (lf 16175194287) (lf 945866978798223434) (lf 16175194287) (lf 16175194287))) (node (node (lf 1138699) (lf 3211625) (lf 882803388063301680) (lf 1138699)) (node (lf 1433647) (lf 8043708236831480463376) (lf 1433647) (lf 1433647)) (node (lf 1728595) (lf 9298276011418640646208) (lf 1728595) (lf 1728595)) (node (lf 16577880247) (lf 7231871349203642138632) (lf 16577880247) (lf 16577880247))) (node (node (lf 720655664502898824) (lf 13086916632) (lf 134148204068912) (lf 720655664502898824)) (node (lf 93696104730989123407855638) (lf 138546787287064) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 104576584825608357357961242) (lf 909832137485139980) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 141304224653501) (lf 8707529812508821061644) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 12550643867) (lf 16107044931) (lf 990893080071340088) (lf 12550643867)) (node (lf 4362575931) (lf 8855220874082240544808) (lf 4362575931) (lf 4362575931)) (node (lf 7852564549) (lf 118760074313776) (lf 7852564549) (lf 7852564549)) (node (lf 3195149) (lf 828743699055116308) (lf 3195149) (lf 3195149)))) (node (node (node (lf 1597587) (lf 3244363) (lf 1098969576328527910) (lf 1597587)) (node (lf 127005338443943) (lf 6198808649475800924176) (lf 127005338443943) (lf 127005338443943)) (node (lf 12175328519692063694914) (lf 8855256906177794457646) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 140753663541484) (lf 129755190755408) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 7453250302387237781643) (lf 3252619) (lf 1062950674377408560) (lf 7453250302387237781643)) (node (lf 62125695688745) (lf 819740897712504856) (lf 62125695688745) (lf 62125695688745)) (node (lf 48933972369477) (lf 981902372551442516) (lf 48933972369477) (lf 48933972369477)) (node (lf 113643749955257345633878072) (lf 74773770403848) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 12013756563) (lf 878304192388087836) (lf 882803390479368242) (lf 12013756563)) (node (lf 3825655833) (lf 105563585773596) (lf 3825655833) (lf 3825655833)) (node (lf 1567303803656110108) (lf 828743701672427540) (lf 1567303803656110108) (lf 1567303803656110108)) (node (lf 1007735) (lf 76971183046668) (lf 1007735) (lf 1007735))) (node (node (lf 85837127663780156267462668) (lf 1116992774085738550) (lf 990895278289190972) (lf 85837127663780156267462668)) (node (lf 1135012671898730652) (lf 963862685006069800) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 16577781959) (lf 945860937054306354) (lf 16577781959) (lf 16577781959)) (node (lf 3391773) (lf 801722102901522452) (lf 3391773) (lf 3391773)))) (node (node (node (lf 13221601413) (lf 3227987) (lf 8707745999584586399782) (lf 13221601413)) (node (lf 57728185999399) (lf 9150341744470226436112) (lf 57728185999399) (lf 57728185999399)) (node (lf 15906463885) (lf 9298239972726016966702) (lf 15906463885) (lf 15906463885)) (node (lf 16577880243) (lf 1098997064119607384) (lf 16577880243) (lf 16577880243))) (node (node (lf 1171471) (lf 3359103) (lf 972885277557686320) (lf 1171471)) (node (lf 133603213598867) (lf 12214255640) (lf 133603213598867) (lf 133603213598867)) (node (lf 51132995510293) (lf 860280996443275272) (lf 51132995510293) (lf 51132995510293)) (node (lf 8389615707) (lf 7305757404690416893960) (lf 8389615707) (lf 8389615707))) (node (node (lf 10000416900) (lf 1135014318951071772) (lf 1098976173398753330) (lf 10000416900)) (node (lf 66524816023577) (lf 7084387479601361141788) (lf 66524816023577) (lf 66524816023577)) (node (lf 140752254075040) (lf 860285396503117862) (lf 140752254075040) (lf 140752254075040)) (node (lf 2105473) (lf 7305757406889440149516) (lf 2105473) (lf 2105473))) (node (node (lf 8117414157133615939732) (lf 105564055699520) (lf 9002920942854914785348) (lf 8117414157133615939732)) (node (lf 96718788228421268288176160) (lf 113261375242286) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (node (lf 7181262891) (lf 972882535489667132) (lf 7181262891) (lf 7181262891)) (node (lf 3211559) (lf 7305757411287486660628) (lf 3211559) (lf 3211559)))) (node (node (node (lf 13356032135) (lf 3359067) (lf 882798990016774186) (lf 13356032135)) (node (lf 101166412513416) (lf 7895990169053459496976) (lf 101166412513416) (lf 101166412513416)) (node (lf 100949364644900102929432590) (lf 8855365002464456196160) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 138555110105330) (lf 8707493781512778776584) (lf 138555110105330) (lf 138555110105330))) (node (node (lf 26939175854089) (lf 963859940119330832) (lf 6979977264) (lf 26939175854089)) (node (lf 958521) (lf 1080963973643681816) (lf 958521) (lf 958521)) (node (lf 1777753) (lf 105012488110088) (lf 1777753) (lf 1777753)) (node (lf 68727329366077) (lf 8117513223126915891208) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 84626873552489231146975240) (lf 12215148598) (lf 891813886658396216) (lf 84626873552489231146975240)) (node (lf 67623924883483) (lf 1116978477548601372) (lf 67623924883483) (lf 67623924883483)) (node (lf 1892515) (lf 972870984376451114) (lf 1892515) (lf 1892515)) (node (lf 2105537) (lf 1062926485121794060) (lf 2105537) (lf 2105537))) (node (node (lf 1319055) (lf 117658683621460) (lf 1098986069003403332) (lf 1319055)) (node (lf 1663171) (lf 12482936890) (lf 1663171) (lf 1663171)) (node (lf 1639378441600868458) (lf 1098986074036666436) (lf 1639378441600868458) (lf 1639378441600868458)) (node (lf 3408183) (lf 7748524305053594992660) (lf 3408183) (lf 3408183))))) (node (node (node (node (lf 1138821) (lf 3227973) (lf 801731996492890150) (lf 1138821)) (node (lf 1319057) (lf 1135043456478969976) (lf 8117540285406610391122) (lf 1319057)) (node (lf 8486466157489704943750) (lf 131955757547606) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16040911023) (lf 111063493050442) (lf 16040911023) (lf 16040911023))) (node (node (lf 5033271307) (lf 3178861) (lf 97863514603568) (lf 5033271307)) (node (lf 91277957943850287122137102) (lf 1116971880478834704) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 102158438020455122562727954) (lf 1117005965339295822) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 9150697582724241866934) (lf 8707610875103090622472) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 87970662154376) (lf 119859854393368) (lf 828760194950823986) (lf 87970662154376)) (node (lf 135802102669491) (lf 1117024657037197336) (lf 135802102669491) (lf 135802102669491)) (node (lf 138003542139083) (lf 945832893937762316) (lf 138003542139083) (lf 138003542139083)) (node (lf 139104664395965) (lf 747674509326467084) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 12550627467) (lf 16912769148) (lf 882808886426894396) (lf 12550627467)) (node (lf 8389107771) (lf 8855256902879259574312) (lf 8389107771) (lf 8389107771)) (node (lf 15906676933) (lf 129755190755376) (lf 15906676933) (lf 15906676933)) (node (lf 3375377) (lf 909808493555744788) (lf 3375377) (lf 3375377)))) (node (node (node (lf 73733) (lf 3359055) (lf 801731998506172454) (lf 73733)) (node (lf 127005875364007) (lf 702640712344371216) (lf 127005875364007) (lf 127005875364007)) (node (lf 99740291233317385788735498) (lf 8855301942174068244526) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 17181843694) (lf 972892974609006674) (lf 17181843694) (lf 17181843694))) (node (node (lf 1206973497100812292) (lf 3449251) (lf 909830483788398640) (lf 1206973497100812292)) (node (lf 35737416572945) (lf 1080949679992307736) (lf 35737416572945) (lf 35737416572945)) (node (lf 64327672045651) (lf 1080983764853276756) (lf 64327672045651) (lf 64327672045651)) (node (lf 141303956283609) (lf 7231925392399170682888) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 1220629) (lf 927848736091652124) (lf 8707755013380910923826) (lf 1220629)) (node (lf 66524816023607) (lf 119857237147676) (lf 66524816023607) (lf 66524816023607)) (node (lf 14832853149) (lf 105013293219860) (lf 14832853149) (lf 14832853149)) (node (lf 115457138689183988937637950) (lf 1098955282677366796) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 103914386186381) (lf 864793393975787578) (lf 7969939299124273365052) (lf 103914386186381)) (node (lf 516155) (lf 1134999473396285480) (lf 516155) (lf 516155)) (node (lf 66528037642281) (lf 1062954527366152242) (lf 66528037642281) (lf 66528037642281)) (node (lf 3359007) (lf 9002812830075578630164) (lf 3359007) (lf 3359007)))) (node (node (node (lf 2617319431) (lf 3391829) (lf 91266445082662) (lf 2617319431)) (node (lf 7046832169) (lf 102264245534736) (lf 7046832169) (lf 7046832169)) (node (lf 15906611341) (lf 8855301946572114755638) (lf 15906611341) (lf 15906611341)) (node (lf 9224480056519836713138) (lf 129755190755432) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 9731956875) (lf 3473791) (lf 1098986069003108400) (lf 9731956875)) (node (lf 1089973376418857106) (lf 688152) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 102762974726246480931749908) (lf 860288693024784392) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 16980599019) (lf 8707709954294892953608) (lf 16980599019) (lf 16980599019))) (node (node (lf 1677910035) (lf 783718705078321192) (lf 7453331383668640809016) (lf 1677910035)) (node (lf 136901614297257) (lf 864776895999770652) (lf 136901614297257) (lf 136901614297257)) (node (lf 876645) (lf 105014501376038) (lf 876645) (lf 876645)) (node (lf 8658034801) (lf 7969840193544191967244) (lf 8658034801) (lf 8658034801))) (node (node (lf 270363) (lf 1080969471201927232) (lf 1098986069003206724) (lf 270363)) (node (lf 869299194305118368) (lf 131953073193006) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 15906726059) (lf 891820484734795844) (lf 15906726059) (lf 15906726059)) (node (lf 3326251) (lf 7969840197942238478356) (lf 3326251) (lf 3326251)))) (node (node (node (lf 13745036271621) (lf 3539291) (lf 6936777505910978658346) (lf 13745036271621)) (node (lf 1342104577880973322) (lf 9297942718657935556624) (lf 1342104577880973322) (lf 1342104577880973322)) (node (lf 131405532684431) (lf 981890277923520576) (lf 131405532684431) (lf 131405532684431)) (node (lf 2023543) (lf 6567707497755597504520) (lf 2023543) (lf 2023543))) (node (node (lf 44531361882121) (lf 1134996725959720976) (lf 990907372917112880) (lf 44531361882121)) (node (lf 7852236821) (lf 981890277923356696) (lf 7852236821) (lf 7852236821)) (node (lf 66526426865689) (lf 1098953083654234120) (lf 66526426865689) (lf 66526426865689)) (node (lf 114852675792889672658419772) (lf 9003001974662858768392) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 84628054252200188107210760) (lf 12886237248) (lf 8707773031077955321912) (lf 84628054252200188107210760)) (node (lf 103916399648923) (lf 100066832859176) (lf 103916399648923) (lf 103916399648923)) (node (lf 1990851) (lf 105015708942384) (lf 1990851) (lf 1990851)) (node (lf 3219847) (lf 9003001976861882023948) (lf 3219847) (lf 3219847))) (node (node (lf 1564827) (lf 136350381572180) (lf 1062958370959196230) (lf 1564827)) (node (lf 1459221259480481796) (lf 113262583201856) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 16980484331) (lf 108864469598278) (lf 16980484331) (lf 16980484331)) (node (lf 3522871) (lf 9002920916466635718676) (lf 3522871) (lf 3522871))))) (node (node (node (node (lf 1138823) (lf 3162439) (lf 891803990382477350) (lf 1138823)) (node (lf 1466531) (lf 9663873040) (lf 9003002015344788996178) (lf 1466531)) (node (lf 14564237449) (lf 136354072559706) (lf 14564237449) (lf 14564237449)) (node (lf 62129856946281) (lf 115461539381328) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 9597722763) (lf 3342701) (lf 882806686598234160) (lf 9597722763)) (node (lf 131403384971407) (lf 9298122862643030704144) (lf 131403384971407) (lf 131403384971407)) (node (lf 133605092909203) (lf 9150548944137946316878) (lf 133605092909203) (lf 133605092909203)) (node (lf 66528306077753) (lf 8707628889501600137224) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 5570256915) (lf 138551552344088) (lf 846774591849726002) (lf 5570256915)) (node (lf 7010591510958326464662) (lf 7600815248872875294748) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1126020867820175514) (lf 105012756545548) (lf 1126020867820175514) (lf 1126020867820175514)) (node (lf 9445872513900345000124) (lf 765688909446594572) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 1286173) (lf 1135002771931029550) (lf 8707746011679214305340) (lf 1286173)) (node (lf 68723839311901) (lf 7896071247040891846696) (lf 68723839311901) (lf 68723839311901)) (node (lf 7449944167) (lf 860288695843356722) (lf 7449944167) (lf 7449944167)) (node (lf 3227925) (lf 990873288056373268) (lf 3227925) (lf 3227925)))) (node (node (node (lf 4630618117) (lf 3178833) (lf 828753597881057318) (lf 4630618117)) (node (lf 8486322021408760414342) (lf 92368640737296) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 14698504331) (lf 9298086850338686091310) (lf 14698504331) (lf 14698504331)) (node (lf 8255332403) (lf 1062964968028889170) (lf 8255332403) (lf 8255332403))) (node (node (lf 86321394720907) (lf 3187075) (lf 990895278289027120) (lf 86321394720907)) (node (lf 11216124835161333678120) (lf 864783491727163416) (lf 11216124835161333678120) (lf 11216124835161333678120)) (node (lf 64327135158293) (lf 8855419057754612645974) (lf 64327135158293) (lf 64327135158293)) (node (lf 1153058410315284696) (lf 6936804508817045258248) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 1677893637) (lf 963877533110681628) (lf 945853783786258482) (lf 1677893637)) (node (lf 4362543145) (lf 6715398554930970476572) (lf 4362543145) (lf 4362543145)) (node (lf 1810589) (lf 990873288258060308) (lf 1810589) (lf 1810589)) (node (lf 2105535) (lf 9002812825677532119052) (lf 2105535) (lf 2105535))) (node (node (lf 121506840682645) (lf 963872585778118714) (lf 9002983988851651575868) (lf 121506840682645)) (node (lf 1564859) (lf 9298122875837170237480) (lf 1564859) (lf 1564859)) (node (lf 13282196222757368004648) (lf 101161445752888) (lf 13282196222757368004648) (lf 13282196222757368004648)) (node (lf 3522847) (lf 7453313349478921994260) (lf 3522847) (lf 3522847)))) (node (node (node (lf 9597689991) (lf 3408215) (lf 972868785957175334) (lf 9597689991)) (node (lf 57728186064937) (lf 117657408552976) (lf 57728186064937) (lf 57728186064937)) (node (lf 129757137682572) (lf 9150666024534118629430) (lf 129757137682572) (lf 129757137682572)) (node (lf 8389599349) (lf 1099008059235991647) (lf 8389599349) (lf 8389599349))) (node (node (lf 11745222795) (lf 734172510832263184) (lf 1098987168514752560) (lf 11745222795)) (node (lf 499763) (lf 16643981336) (lf 499763) (lf 499763)) (node (lf 103367511432038939215052822) (lf 891817738707189768) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 16846315707) (lf 9002893888271801679880) (lf 16846315707) (lf 16846315707))) (node (node (lf 5838921751) (lf 963862690173468712) (lf 9002857885863061717048) (lf 5838921751)) (node (lf 136352328261814) (lf 9298023790048298139676) (lf 136352328261814) (lf 136352328261814)) (node (lf 1892581) (lf 860288695306485802) (lf 1892581) (lf 1892581)) (node (lf 17249050865) (lf 9002857861673805905932) (lf 17249050865) (lf 17249050865))) (node (node (lf 221199) (lf 113262784577614) (lf 9002956971651933814852) (lf 221199)) (node (lf 1153027620231119008) (lf 12214501430) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 16846250155) (lf 945863686705791044) (lf 16846250155) (lf 16846250155)) (node (lf 3178801) (lf 9002857866071852417044) (lf 3178801) (lf 3178801)))) (node (node (node (lf 9740061028098951421958) (lf 3342685) (lf 7453331375972059414570) (lf 9740061028098951421958)) (node (lf 102816082649227) (lf 7600923328666862616592) (lf 102816082649227) (lf 102816082649227)) (node (lf 130855776862350) (lf 8043744292016778559552) (lf 130855776862350) (lf 130855776862350)) (node (lf 7986896951) (lf 666607517010395144) (lf 7986896951) (lf 7986896951))) (node (node (lf 44533509529617) (lf 92369915805720) (lf 990910671452045360) (lf 44533509529617)) (node (lf 31339772796967) (lf 113255335444504) (lf 31339772796967) (lf 31339772796967)) (node (lf 16711885015) (lf 860278797688422412) (lf 16711885015) (lf 16711885015)) (node (lf 139105067245805) (lf 6567707499954620760076) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 3959660571) (lf 1335380) (lf 101162049732664) (lf 3959660571)) (node (lf 102816351084699) (lf 11274977320) (lf 102816351084699) (lf 102816351084699)) (node (lf 1876069) (lf 108864469516336) (lf 1876069) (lf 1876069)) (node (lf 3293443) (lf 7231871355800711905300) (lf 3293443) (lf 3293443))) (node (node (lf 855771900466610318) (lf 138551552344148) (lf 9003002010946742485066) (lf 855771900466610318)) (node (lf 1613957) (lf 131954281152576) (lf 1613957) (lf 1613957)) (node (lf 1135039063399416036) (lf 108864469794886) (lf 1135039063399416036) (lf 1135039063399416036)) (node (lf 3506491) (lf 1062930883168305172) (lf 3506491) (lf 3506491))))) (node (node (node (node (lf 1204363) (lf 3293511) (lf 972868784883105830) (lf 1204363)) (node (lf 10847144907794660253702) (lf 79170474541072) (lf 1062968266563846232) (lf 10847144907794660253702)) (node (lf 118760544960648) (lf 138555109113976) (lf 118760544960648) (lf 118760544960648)) (node (lf 70926084153425) (lf 120959097602128) (lf 70926084153425) (lf 70926084153425))) (node (node (lf 11476787339) (lf 3482023) (lf 945857082320945200) (lf 11476787339)) (node (lf 1071961176664260750) (lf 9298275985030361579536) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 1089988771729391762) (lf 9298140911126400680014) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 113643749955258445950943288) (lf 882780298319101960) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 12013707411) (lf 13087506460) (lf 8707709977384637136946) (lf 12013707411)) (node (lf 9076653868811560468630) (lf 9297915703657241051164) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 51133398294557) (lf 860278798225293332) (lf 51133398294557) (lf 51133398294557)) (node (lf 1056891) (lf 846753699786522636) (lf 1056891) (lf 1056891))) (node (node (lf 51131384569869) (lf 927848737836482614) (lf 8707755018878469062716) (lf 51131384569869)) (node (lf 139101174472861) (lf 927833887852838952) (lf 139101174472861) (lf 139101174472861)) (node (lf 7986798663) (lf 891810589130145842) (lf 7986798663) (lf 7986798663)) (node (lf 3490073) (lf 6789203541226405904404) (lf 3490073) (lf 3490073)))) (node (node (node (lf 9463472261) (lf 3293521) (lf 9002857875967457067046) (lf 9463472261)) (node (lf 3825541159) (lf 7600815242275805528080) (lf 3825541159) (lf 3825541159)) (node (lf 15906463941) (lf 9298122879135705120814) (lf 15906463941) (lf 15906463941)) (node (lf 16846332147) (lf 118754235899992) (lf 16846332147) (lf 16846332147))) (node (node (lf 9731940485) (lf 3416479) (lf 891820483057057840) (lf 9731940485)) (node (lf 1466419) (lf 1080956277062172696) (lf 1466419) (lf 1466419)) (node (lf 64327403610181) (lf 9298239994716249522262) (lf 64327403610181) (lf 64327403610181)) (node (lf 1153058410315055288) (lf 828737105206640648) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 83418980732527781374738436) (lf 1080971123422527516) (lf 1062947375842721842) (lf 83418980732527781374738436)) (node (lf 8120639529) (lf 8855220867485170778140) (lf 8120639529) (lf 8120639529)) (node (lf 778327) (lf 1062930883168428052) (lf 778327) (lf 778327)) (node (lf 2023663) (lf 8117396131735627300876) (lf 2023663) (lf 2023663))) (node (node (lf 121506572181645) (lf 1116994973108994106) (lf 8117459212916736180292) (lf 121506572181645)) (node (lf 70922862534705) (lf 9298275998224501112872) (lf 70922862534705) (lf 70922862534705)) (node (lf 7449976939) (lf 882808887433527356) (lf 7449976939) (lf 7449976939)) (node (lf 3260709) (lf 828743702276407316) (lf 3260709) (lf 3260709)))) (node (node (node (lf 11208351879) (lf 3178841) (lf 9003074048749571244070) (lf 11208351879)) (node (lf 101166412513416) (lf 138548129792016) (lf 101166412513416) (lf 101166412513416)) (node (lf 44535523139655) (lf 9298239979323086733370) (lf 44535523139655) (lf 44535523139655)) (node (lf 139104933028083) (lf 6789032397843495747592) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 13892968591) (lf 819744752043212816) (lf 1098989367538040880) (lf 13892968591)) (node (lf 7852154901) (lf 1080959575597105176) (lf 7852154901) (lf 7852154901)) (node (lf 972895731106496662) (lf 105012487913480) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 9298289549712696230074) (lf 74773770665992) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 14429642887) (lf 1116985077504344104) (lf 8117450199120411656248) (lf 14429642887)) (node (lf 1531963) (lf 8855364982673246896156) (lf 1531963) (lf 1531963)) (node (lf 1876131) (lf 891806191083634730) (lf 1876131) (lf 1876131)) (node (lf 2105593) (lf 882782499758440460) (lf 2105593) (lf 2105593))) (node (node (lf 778263) (lf 981897981551394894) (lf 9002983993249698086980) (lf 778263)) (node (lf 614467) (lf 136351656640566) (lf 614467) (lf 614467)) (node (lf 68727060930661) (lf 107759119401023) (lf 68727060930661) (lf 68727060930661)) (node (lf 3375413) (lf 8117450179329202356244) (lf 3375413) (lf 3375413)))) (node (node (node (lf 9731907717) (lf 3195235) (lf 882798992432857130) (lf 9731907717)) (node (lf 1053944579064422562) (lf 8855301925681393827856) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 184723389923344) (lf 9150566950839874437184) (lf 184723389923344) (lf 184723389923344)) (node (lf 16712130791) (lf 9002677715489687502856) (lf 16712130791) (lf 16712130791))) (node (node (lf 82209907429036952849072136) (lf 107214866432024) (lf 120953259130928) (lf 82209907429036952849072136)) (node (lf 65424633258023) (lf 1117005965339246616) (lf 65424633258023) (lf 65424633258023)) (node (lf 51133398278219) (lf 860285394758287372) (lf 51133398278219) (lf 51133398278219)) (node (lf 139105067180221) (lf 666609716033650700) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 6107389979) (lf 14362894422) (lf 9002956965054864048184) (lf 6107389979)) (node (lf 9224227824150620029082) (lf 136350717116456) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 860261) (lf 12818448432) (lf 860261) (lf 860261)) (node (lf 3211529) (lf 765693303735009300) (lf 3211529) (lf 3211529))) (node (node (lf 4362346525) (lf 1117010366271782998) (lf 1098993765584617552) (lf 4362346525)) (node (lf 12027664488512300269574) (lf 117661569302606) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 7449731119) (lf 1098987173548294214) (lf 7449731119) (lf 7449731119)) (node (lf 3408193) (lf 9002956945263654748180) (lf 3408193) (lf 3408193)))))) (node (node (node (node (node (lf 90119) (lf 3547567) (lf 9003074038853966594068) (lf 90119)) (node (lf 12953329821) (lf 1117024659922944112) (lf 129749620686928) (lf 12953329821)) (node (lf 13893165191) (lf 16107044948) (lf 13893165191) (lf 13893165191)) (node (lf 16040943823) (lf 972888583004946506) (lf 16040943823) (lf 16040943823))) (node (node (lf 1006739467) (lf 3228009) (lf 97861903990832) (lf 1006739467)) (node (lf 26941189349415) (lf 8855364976076177129488) (lf 26941189349415) (lf 26941189349415)) (node (lf 50033618231379) (lf 963883575726997582) (lf 50033618231379) (lf 50033618231379)) (node (lf 16577781975) (lf 7969741112153366380552) (lf 16577781975) (lf 16577781975))) (node (node (lf 79724123619464) (lf 117658683621400) (lf 1099008059235991600) (lf 79724123619464)) (node (lf 93696104730989123407757334) (lf 981902372551442456) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 104576584825608357357895706) (lf 909804096918732812) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 141304224522429) (lf 9002677717688710758412) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 14698127515) (lf 16107724912) (lf 9003002001051137835064) (lf 14698127515)) (node (lf 35738222026781) (lf 9150368779262130241576) (lf 35738222026781) (lf 35738222026781)) (node (lf 958565) (lf 118753631862832) (lf 958565) (lf 958565)) (node (lf 3244301) (lf 846758097833033748) (lf 3244301) (lf 3244301)))) (node (node (node (lf 7158066364012550996100) (lf 3260747) (lf 6936777503711955402790) (lf 7158066364012550996100)) (node (lf 100616656707719) (lf 85771570872336) (lf 100616656707719) (lf 100616656707719)) (node (lf 12175256455500754599946) (lf 9297978763947629002798) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 140753663541484) (lf 129749620613200) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 1155085) (lf 3375481) (lf 1098979471933243440) (lf 1155085)) (node (lf 35737416622097) (lf 864776894657298456) (lf 35737416622097) (lf 35737416622097)) (node (lf 64327403610195) (lf 1080981565829988436) (lf 64327403610195) (lf 64327403610195)) (node (lf 136905775554777) (lf 1062924286098276360) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 14161240211) (lf 864780749122306076) (lf 8707746006181656166450) (lf 14161240211)) (node (lf 8120639543) (lf 113260167282716) (lf 8120639543) (lf 8120639543)) (node (lf 1567320846287716380) (lf 882810540257738772) (lf 1567320846287716380) (lf 1567320846287716380)) (node (lf 1007711) (lf 990868890009862156) (lf 1007711) (lf 1007711))) (node (node (lf 85837127663781805736230924) (lf 1116999922186387510) (lf 103361072988220) (lf 85837127663781805736230924)) (node (lf 138551150198940) (lf 981877083783987240) (lf 138551150198940) (lf 138551150198940)) (node (lf 16577781927) (lf 972882534818578482) (lf 16577781927) (lf 16577781927)) (node (lf 3440925) (lf 7969795161945964691476) (lf 3440925) (lf 3440925)))) (node (node (node (lf 13221666949) (lf 3277139) (lf 9002893904764476096550) (lf 13221666949)) (node (lf 57727112241161) (lf 9297915697060171284496) (lf 57727112241161) (lf 57727112241161)) (node (lf 15906611397) (lf 9298276001523035996206) (lf 15906611397) (lf 15906611397)) (node (lf 16846315731) (lf 120953259155548) (lf 16846315731) (lf 16846315731))) (node (node (lf 3154255887) (lf 3383707) (lf 990899676335603760) (lf 3154255887)) (node (lf 837769598262853778) (lf 12482723864) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 64327672045589) (lf 105012487651336) (lf 64327672045589) (lf 64327672045589)) (node (lf 8389615675) (lf 846751502105542664) (lf 8389615675) (lf 8389615675))) (node (node (lf 85771907383428) (lf 11275624488) (lf 9003074055346641010738) (lf 85771907383428)) (node (lf 66524279021593) (lf 8855274910680699322396) (lf 66524279021593) (lf 66524279021593)) (node (lf 17181671584) (lf 860288695038050342) (lf 17181671584) (lf 17181671584)) (node (lf 8658067577) (lf 7453331359479384997900) (lf 8658067577) (lf 8658067577))) (node (node (lf 8117414157133615939724) (lf 963875884313002048) (lf 972885277557784644) (lf 8117414157133615939724)) (node (lf 96718788228421268019740704) (lf 11677630510) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 16040960235) (lf 990896933999181884) (lf 16040960235) (lf 16040960235)) (node (lf 3309863) (lf 7453331363877431509012) (lf 3309863) (lf 3309863)))) (node (node (node (lf 7305658333200028598407) (lf 3391835) (lf 93463857463338) (lf 7305658333200028598407)) (node (lf 12349415560) (lf 8043564121643404345360) (lf 12349415560) (lf 12349415560)) (node (lf 100949364644899552838074382) (lf 9150512907644345892928) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 136355885498596) (lf 9002641686692668473352) (lf 136355885498596) (lf 136355885498596))) (node (node (lf 44533509398543) (lf 981874338628845584) (lf 129749620490288) (lf 44533509398543)) (node (lf 7852204053) (lf 1116992771199516696) (lf 7852204053) (lf 7852204053)) (node (lf 66526426882133) (lf 74773770788872) (lf 66526426882133) (lf 66526426882133)) (node (lf 68727329235005) (lf 9002956938666584981512) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 84628054144109948558278664) (lf 13087719478) (lf 7969885253729721565240) (lf 84628054144109948558278664)) (node (lf 94905178124558541550665770) (lf 8043744272225569259548) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 1990891) (lf 990885382885965866) (lf 1990891) (lf 1990891)) (node (lf 3162371) (lf 1098955282677628940) (lf 3162371) (lf 3162371))) (node (node (lf 1564833) (lf 117660831105108) (lf 9003074065242245660740) (lf 1564833)) (node (lf 1728707) (lf 131953878499386) (lf 1728707) (lf 1728707)) (node (lf 1639378441399517284) (lf 1098986069003329604) (lf 1639378441399517284) (lf 1639378441399517284)) (node (lf 3424567) (lf 9002902902068126203924) (lf 3424567) (lf 3424567))))) (node (node (node (node (lf 1204357) (lf 3260741) (lf 828753594659766310) (lf 1204357)) (node (lf 1581217) (lf 1135043458626453624) (lf 9002984000946279481426) (lf 1581217)) (node (lf 14564253893) (lf 136353804124246) (lf 14564253893) (lf 14564253893)) (node (lf 16040714415) (lf 111057654505546) (lf 16040714415) (lf 16040714415))) (node (node (lf 2885902347) (lf 3195245) (lf 1062947375842476080) (lf 2885902347)) (node (lf 91277957943849737030778894) (lf 1134986279256752144) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 102158438020456222074355730) (lf 1135020364117213262) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 2039929) (lf 9002758780282980319240) (lf 2039929) (lf 2039929))) (node (node (lf 1204243) (lf 131952334995480) (lf 8707691962986127622194) (lf 1204243)) (node (lf 101717107859607) (lf 1135039055815114776) (lf 101717107859607) (lf 101717107859607)) (node (lf 1126020867820241098) (lf 972882532268441612) (lf 1126020867820241098) (lf 1126020867820241098)) (node (lf 139104127525053) (lf 747674510937079820) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 14698111115) (lf 16913031292) (lf 7748515319844572790844) (lf 14698111115)) (node (lf 68723570860061) (lf 9150404808059149271080) (lf 68723570860061) (lf 68723570860061)) (node (lf 16443547845) (lf 129749620613168) (lf 16443547845) (lf 16443547845)) (node (lf 3440913) (lf 81369229557780) (lf 3440913) (lf 3440913)))) (node (node (node (lf 4630585349) (lf 3440975) (lf 801732000116785190) (lf 4630585349)) (node (lf 6715398561535624495238) (lf 8043483056850111528976) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 14698537163) (lf 9150449847353957941294) (lf 14698537163) (lf 14698537163)) (node (lf 17181843692) (lf 990907373118521426) (lf 17181843692) (lf 17181843692))) (node (node (lf 1206980094371930122) (lf 3473785) (lf 103359462211632) (lf 1206980094371930122)) (node (lf 62126769446953) (lf 1116978477548142616) (lf 62126769446953) (lf 62126769446953)) (node (lf 51132995624981) (lf 1117024657037197396) (lf 51132995624981) (lf 51132995624981)) (node (lf 141303956283577) (lf 801715505831755784) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 46730922074131) (lf 89620667334684) (lf 9002902918560800620594) (lf 46730922074131)) (node (lf 31339772715033) (lf 131951865233436) (lf 31339772715033) (lf 31339772715033)) (node (lf 16980353243) (lf 81370236452884) (lf 16980353243) (lf 16980353243)) (node (lf 2105595) (lf 7231925394598193938444) (lf 2105595) (lf 2105595))) (node (node (lf 121508719730843) (lf 927848738104918074) (lf 9002956967253887303740) (lf 121508719730843)) (node (lf 516151) (lf 8043744278822639026216) (lf 516151) (lf 516151)) (node (lf 13282196226605860044900) (lf 1098983324385181746) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3408159) (lf 6936804515414115024916) (lf 3408159) (lf 3408159)))) (node (node (node (lf 4764803079) (lf 3424597) (lf 1062940778772955174) (lf 4764803079)) (node (lf 3825541129) (lf 105562780467216) (lf 3825541129) (lf 3825541129)) (node (lf 129757137682628) (lf 9150449851752004452406) (lf 129757137682628) (lf 129757137682628)) (node (lf 2007157) (lf 129749620686943) (lf 2007157) (lf 2007157))) (node (node (lf 9731956871) (lf 3506559) (lf 108857020432432) (lf 9731956871)) (node (lf 8929061901273685835922) (lf 14362001432) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 1761367) (lf 860290892048072712) (lf 1761367) (lf 1761367)) (node (lf 16980599003) (lf 9002857859474782650376) (lf 16980599003) (lf 16980599003))) (node (node (lf 1677910023) (lf 864783498371137576) (lf 846777890384609336) (lf 1677910023)) (node (lf 136902151184553) (lf 7896071240443822080028) (lf 136902151184553) (lf 136902151184553)) (node (lf 876647) (lf 1098983323579875366) (lf 876647) (lf 876647)) (node (lf 8658034753) (lf 8117414146134136815628) (lf 8658034753) (lf 8658034753))) (node (node (lf 270359) (lf 1116998271643877440) (lf 7969939303522319876164) (lf 270359)) (node (lf 1153027620231151800) (lf 136351119769646) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 16040943819) (lf 909834883244310596) (lf 16040943819) (lf 16040943819)) (node (lf 3359023) (lf 8117414150532183326740) (lf 3359023) (lf 3359023)))) (node (node (node (lf 22541666230281) (lf 3178845) (lf 7231925411090868355114) (lf 22541666230281)) (node (lf 1342130966965370923) (lf 7084369458605781860368) (lf 1342130966965370923) (lf 1342130966965370923)) (node (lf 130855776895174) (lf 1080969471202066496) (lf 130855776895174) (lf 130855776895174)) (node (lf 8121147479) (lf 6789068426640514777096) (lf 8121147479) (lf 8121147479))) (node (node (lf 44532435656717) (lf 1135014318145765392) (lf 115455700910128) (lf 44532435656717)) (node (lf 958485) (lf 1080969471201902616) (lf 958485) (lf 958485)) (node (lf 1549304248486510676) (lf 1098983321566609416) (lf 1549304248486510676) (lf 1549304248486510676)) (node (lf 114852675792889672658288700) (lf 1062924286098735112) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 84628054252200188107194376) (lf 13087801408) (lf 945857082321141816) (lf 84628054252200188107194376)) (node (lf 138001394393267) (lf 102265856147496) (lf 138001394393267) (lf 138001394393267)) (node (lf 1990819) (lf 103360468844592) (lf 1990819) (lf 1990819)) (node (lf 3227907) (lf 1062926485121990668) (lf 3227907) (lf 3227907))) (node (node (lf 1237135) (lf 136352529055828) (lf 9003074066341757288518) (lf 1237135)) (node (lf 11953940565910645915652) (lf 12885590080) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 16175177957) (lf 108858027147334) (lf 16175177957) (lf 16175177957)) (node (lf 3359035) (lf 945837291111841812) (lf 3359035) (lf 3359035))))) (node (node (node (node (lf 1204359) (lf 3211591) (lf 909818389160394790) (lf 1204359)) (node (lf 160535408869380) (lf 783705503086870544) (lf 1098993765584797778) (lf 160535408869380)) (node (lf 14497136836) (lf 138553095848026) (lf 14497136836) (lf 14497136836)) (node (lf 62129722695761) (lf 115455096930384) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 10403029131) (lf 3285391) (lf 891813885987192880) (lf 10403029131)) (node (lf 131403384938639) (lf 9150566924451595370512) (lf 131403384938639) (lf 131403384938639)) (node (lf 133605361344659) (lf 9298122896727891165262) (lf 133605361344659) (lf 133605361344659)) (node (lf 66528305946681) (lf 801715503818473480) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 5570453523) (lf 878294296783290396) (lf 7748479285549995622450) (lf 5570453523)) (node (lf 9076653869361651925158) (lf 756690504942682140) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1126020317460381850) (lf 76972794044428) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 9445872513899808129212) (lf 8707628891700623392780) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 33537050976269) (lf 1135014320159031342) (lf 9002893916859104002108) (lf 33537050976269)) (node (lf 8389107741) (lf 8855301938875533361192) (lf 8389107741) (lf 8389107741)) (node (lf 7986815079) (lf 882810542271004722) (lf 7986815079) (lf 7986815079)) (node (lf 3375385) (lf 81370840170516) (lf 3375385) (lf 3375385)))) (node (node (node (lf 172037) (lf 3211601) (lf 7231970444888118886438) (lf 172037)) (node (lf 8486322024707295297670) (lf 6420223621556246741008) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 129207314768011) (lf 1080959575597416494) (lf 129207314768011) (lf 129207314768011)) (node (lf 7718199347) (lf 1098993765584617535) (lf 7718199347) (lf 7718199347))) (node (node (lf 9731940491) (lf 3219847) (lf 103361072824368) (lf 9731940491)) (node (lf 11216124826914795094032) (lf 927833887449874456) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 51133264076869) (lf 9150566962934502342742) (lf 51133264076869) (lf 51133264076869)) (node (lf 1153058410315284664) (lf 7231952413996934955016) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 46730922074117) (lf 981874339434151964) (lf 972875381953134642) (lf 46730922074117)) (node (lf 4362543129) (lf 7600842270470639566876) (lf 4362543129) (lf 4362543129)) (node (lf 16980353181) (lf 105013293416468) (lf 16980353181) (lf 16980353181)) (node (lf 2056439) (lf 6936804511016068513804) (lf 2056439) (lf 2056439))) (node (node (lf 103914654638221) (lf 981886984287633466) (lf 1062952873401057340) (lf 103914654638221)) (node (lf 1564855) (lf 9298140890235679752232) (lf 1564855) (lf 1564855)) (node (lf 13282196226605860044840) (lf 105015709335608) (lf 13282196226605860044840) (lf 13282196226605860044840)) (node (lf 3178789) (lf 828743700665794580) (lf 3178789) (lf 3178789)))) (node (node (node (lf 10134560903) (lf 3424599) (lf 990883184466690086) (lf 10134560903)) (node (lf 57727649128457) (lf 119856431841296) (lf 57727649128457) (lf 57727649128457)) (node (lf 1062970471896088716) (lf 8855301948771138011194) (lf 1062970471896088716) (lf 1062970471896088716)) (node (lf 8121131093) (lf 5460866824533992112136) (lf 8121131093) (lf 8121131093))) (node (node (lf 13892706443) (lf 878287698908119056) (lf 111056043720752) (lf 13892706443)) (node (lf 4094058517) (lf 16912449560) (lf 4094058517) (lf 4094058517)) (node (lf 119311441748167) (lf 891787499385962504) (lf 119311441748167) (lf 119311441748167)) (node (lf 16846250203) (lf 9002902895471056437256) (lf 16846250203) (lf 16846250203))) (node (node (lf 12282159251) (lf 963877533915988008) (lf 882806687403638840) (lf 12282159251)) (node (lf 136351858475176) (lf 927827290783072284) (lf 136351858475176) (lf 136351858475176)) (node (lf 1925349) (lf 882810541734133802) (lf 1925349) (lf 1925349)) (node (lf 2105597) (lf 7453367388276404027404) (lf 2105597) (lf 2105597))) (node (node (lf 516123) (lf 963883580894396494) (lf 8117540277710028996676) (lf 516123)) (node (lf 1597507) (lf 117659958689846) (lf 1597507) (lf 1597507)) (node (lf 15772246187) (lf 945863680263340100) (lf 15772246187) (lf 15772246187)) (node (lf 3211569) (lf 7305793440084505690132) (lf 3211569) (lf 3211569)))) (node (node (node (lf 9740061028098951421956) (lf 3318163) (lf 9002857878166480322602) (lf 9740061028098951421956)) (node (lf 129205167055019) (lf 864770298930003984) (lf 129205167055019) (lf 129205167055019)) (node (lf 1071970524325265550) (lf 8855401031261475225664) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 7986798679) (lf 7748299118475156291592) (lf 7986798679) (lf 7986798679))) (node (node (lf 82208726765350394861289480) (lf 1335320) (lf 118754235842608) (lf 82208726765350394861289480)) (node (lf 31339772698647) (lf 963883575726948376) (lf 31339772698647) (lf 31339772698647)) (node (lf 16711885015) (lf 860280996711710732) (lf 16711885015) (lf 16711885015)) (node (lf 139105067245789) (lf 6789068428839538032652) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 6107144219) (lf 688195) (lf 1062950674377605176) (lf 6107144219)) (node (lf 138001260109995) (lf 117659019165736) (lf 138001260109995) (lf 138001260109995)) (node (lf 7315726437) (lf 108858027065392) (lf 7315726437) (lf 7315726437)) (node (lf 3318163) (lf 7748380189865518874644) (lf 3318163) (lf 3318163))) (node (node (lf 1318945) (lf 981902377450422358) (lf 1062960569982451786) (lf 1318945)) (node (lf 1630279) (lf 136352327729216) (lf 1630279) (lf 1630279)) (node (lf 1957999) (lf 108858631249990) (lf 1957999) (lf 1957999)) (node (lf 3522875) (lf 1098959680724140052) (lf 3522875) (lf 3522875))))) (node (node (node (node (lf 1335435) (lf 3342663) (lf 990883183661023270) (lf 1335435)) (node (lf 10847144912192706764806) (lf 1080943082922508304) (lf 9003074076237361938520) (lf 10847144912192706764806)) (node (lf 14497136776) (lf 7084369475098456277038) (lf 14497136776) (lf 14497136776)) (node (lf 62129454063665) (lf 120952655151184) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 11476885643) (lf 3539313) (lf 972878680487821360) (lf 11476885643)) (node (lf 1071961176664227982) (lf 756690501989793816) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 1089990970752647314) (lf 9150666037728258162766) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 113643749955258445950812216) (lf 74772159791112) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 14161191059) (lf 819744752848519196) (lf 9002857882564526833714) (lf 14161191059)) (node (lf 1515577) (lf 95667980976156) (lf 1515577) (lf 1515577)) (node (lf 68725718605853) (lf 765693306889125908) (lf 68725718605853) (lf 68725718605853)) (node (lf 1056887) (lf 882782497342357516) (lf 1056887) (lf 1056887))) (node (node (lf 85835946946058649289785356) (lf 107214598209590) (lf 7969903270327254335548) (lf 85835946946058649289785356)) (node (lf 105565801365660) (lf 7896134297435675148328) (lf 105565801365660) (lf 105565801365660)) (node (lf 6912794663) (lf 909832140035276850) (lf 6912794663) (lf 6912794663)) (node (lf 3522841) (lf 6936777493816350752788) (lf 3522841) (lf 3522841)))) (node (node (node (lf 10000343173) (lf 3342673) (lf 882796791798988838) (lf 10000343173)) (node (lf 2751782921) (lf 756683907872915472) (lf 2751782921) (lf 2751782921)) (node (lf 13624713357) (lf 8855419035764380090414) (lf 13624713357) (lf 13624713357)) (node (lf 16443662547) (lf 1062968272133914712) (lf 16443662547) (lf 16443662547))) (node (node (lf 10537279629) (lf 3441021) (lf 909834881834975280) (lf 10537279629)) (node (lf 3959873587) (lf 1116985074618007576) (lf 3959873587) (lf 3959873587)) (node (lf 48933972254741) (lf 9298276023513268551766) (lf 48933972254741) (lf 48933972254741)) (node (lf 1153058410180837560) (lf 8707691939896383438856) (lf 1153058410180837560) (lf 1153058410180837560))) (node (node (lf 85771907383428) (lf 1116982328255512604) (lf 1098976173398556722) (lf 85771907383428)) (node (lf 8120639513) (lf 9150368772665060474908) (lf 8120639513) (lf 8120639513)) (node (lf 778319) (lf 1098959680724000788) (lf 778319) (lf 778319)) (node (lf 2023615) (lf 828739304229896204) (lf 2023615) (lf 2023615))) (node (node (lf 121508719730837) (lf 1135009371618508858) (lf 9002902928456405270596) (lf 121508719730837)) (node (lf 96716463925156082222497824) (lf 100067235512366) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 8255283307) (lf 891816086688284732) (lf 8255283307) (lf 8255283307)) (node (lf 3309861) (lf 8707691946493453205524) (lf 3309861) (lf 3309861)))) (node (node (node (lf 13355835527) (lf 3211609) (lf 801734195516145706) (lf 13355835527)) (node (lf 12349415590) (lf 6715398548333900709904) (lf 12349415590) (lf 12349415590)) (node (lf 61028331806795) (lf 927847081992372288) (lf 61028331806795) (lf 61028331806795)) (node (lf 139104933028069) (lf 6936606350433440595976) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 7600842263877932630150) (lf 837759150552727568) (lf 115454224498736) (lf 7600842263877932630150)) (node (lf 499769) (lf 1135002771930857496) (lf 499769) (lf 499769)) (node (lf 1108004270019068054) (lf 74773166686216) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 2072701) (lf 1062924286098538504) (lf 2072701) (lf 2072701))) (node (node (lf 14429905047) (lf 1134999476013858856) (lf 882806689014251576) (lf 14429905047)) (node (lf 33539064487979) (lf 9150512887853136592924) (lf 33539064487979) (lf 33539064487979)) (node (lf 1925351) (lf 105014769614890) (lf 1925351) (lf 1925351)) (node (lf 17249018049) (lf 8707745985290935238668) (lf 17249018049) (lf 17249018049))) (node (node (lf 86441664369572614215221262) (lf 1117005968225271886) (lf 990899677141106756) (lf 86441664369572614215221262)) (node (lf 680003) (lf 138550679928886) (lf 680003) (lf 680003)) (node (lf 13429788193594314408036) (lf 107764958167108) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3391797) (lf 882786897804951572) (lf 3391797) (lf 3391797)))) (node (node (node (lf 11342520453) (lf 3309923) (lf 8707746001783609655338) (lf 11342520453)) (node (lf 1053937981793255562) (lf 9150449830861283524624) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 1513271052884099088) (lf 9298140903429819285568) (lf 1513271052884099088) (lf 1513271052884099088)) (node (lf 16712130775) (lf 747672308155727880) (lf 16712130775) (lf 16712130775))) (node (node (lf 79724190736521) (lf 105564055535640) (lf 1062970465587003440) (lf 79724190736521)) (node (lf 65424633159703) (lf 1135020364117164056) (lf 65424633159703) (lf 65424633159703)) (node (lf 67626206978131) (lf 882782499154460684) (lf 67626206978131) (lf 67626206978131)) (node (lf 139105067049149) (lf 7748299120674179547148) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 85232590957988797898440714) (lf 14631067738) (lf 8117540271112959230008) (lf 85232590957988797898440714)) (node (lf 9224227824150619963546) (lf 138549740404776) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 7852630117) (lf 6375997488) (lf 7852630117) (lf 7852630117)) (node (lf 3293449) (lf 6936741465019331723284) (lf 3293449) (lf 3293449))) (node (node (lf 2214797329) (lf 1135024764781297750) (lf 118754235842640) (lf 2214797329)) (node (lf 12027736546106338197510) (lf 119860592590926) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 16175194347) (lf 1098987168514957382) (lf 16175194347) (lf 16175194347)) (node (lf 3440961) (lf 9002983966861419020308) (lf 3440961) (lf 3440961)))))))
set_option maxRecDepth 524288 in
private def p34179 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x8441174315876e0c5218cc3b706312b9e1da8ae6859f085416742c9842a0b22166c21505990a0e1098282881b0f8c206449f87ce127a1e7c3b3079d0f461d983d0879b0ecc1e6533f87c64d6a98fc213263d15c62b8933ea5e7081c97952ad842a4ab293ac3b724e94d9e302862ca6cb042c02e82328f3722b43cd429d845e08d42d1829ca6c70a6406c80d101051ebe3d781de90b321e442c47e7915a1f9a9b0c05d03e9414e0378e989eef3ddc829535f840e0f4a9aec743052e07d29adc0650b5210329acc0d901aa009a1f7c3d907dd41067ca90b5032e3c9a24ec3e709393dde9ac8f77099241029acc4b509623dd29abc3b901a2499a9aac4b523a1474e26484b523a51eae40387aaa6a728d41598b7a82fb05f436484870a094d46368837a84ef09dc1bd534f8c0217fc2b948ab915a22aa9a6c059007e020a9a5d00123c212cc90a53498e621cdc388449d8c9612729a3c68708121382829cf7b20a612cc82353459faa46bc2599196a68743347cd84b321e51276094849ca5671d54959932f0ae54d061f285d70ae54cfe2b1801b04690df61da837ca67b016404147cd8ff21f3299dc11f093d4ce6009801b01054cde9979330a66b00fc0a09333802e020a998c05904694cbe2d385a30e8530be1558c2ea65b0f9c08f849ca6571b441be52b38eaa4aca994c75907a14c9e1f3849ca64b22243bfc8770efd46fe86a90dd08ba43a244cd1bf238a11748e647cf8c4622643e75323818e0a321bfc3b506fd4c860c281c6a63f175c0518280a63b1d1c32a86ee853f0ee414f531b8766081c1e653198af616d2136c08b04d94c5e14d93158c1a18242b95313811609ca988c7610a910f563b283d4a61f15ec1f7530da61a3a640768f1aa61b03c40798e5ca6171cdc39786bca6131d243775307876a18f432083808eef0f742e2877726054c1601a83f0a607024c13943f18b020fc2408c87710214c062c5870b0cc53bb638686649dcb3b9426384af1dcd3b9677284b51dd92e3e2d48b8ea5ff04ec0d052fd87661d9410783d0a5f71d942a352f98eca083c1e952f78bf60ec415580c705154bd60688108a5e70e74978c75907a54bbe3a583c2a5db082c1e952eb87b216041f652e98f921eda973d2cb0ea61d0a972c20d258d4b8e3b292de821b024c1384107821a07940834a61854a0abc53052e182c63f8296fc20f0a914b760698104a5b7161c2c191e6a5b308fc8094305875e0c123bec77d10154b5e01783eca5ab0f8c02f80dd08194b4e1848b8ea5a3231c3e752cf83ce07cc08252cd847e3dc23d2c8bd0f494b2e36686cb0ae54b2610592c781a2042a962c5cf0c2108ce1088232971f08445c752c387661d7c1a583d4a5830ecc1ea52bf8416043295ec1770a0d498606e9260a5770f8c14f847300ca103295cc20b02154ade364817d06d14ad61da86d9256717fc3a152b1876a1b6c3a152af841e0f52956c64b02520b2a955c0d10416040a954c63b0ae6072e33e8666839307240f081caa51f154c94785e6a54f167c0288400a54b08fc951c217254301c494fc7b90efb22dc3be529d8c0a18aa94dc11d008606ec09f46bf8da21d0a35dc6bf0e621aea94cd27b0f754a5e42988c70f2d4a561298216a5271b8c2f34891805603b405647718ee222442f15291849a085a947c88d116a21ea946c6190bc54a2e30b92898b82178a943c5c30bc54a1630c85b2a507030c0d481b103e94a0602b8055001649e493fc37103e949f6406927b914a224293cc1b70202030a93bc1ad03e949d6345815f0631208641088b5101149ce41088b50f6d49c6345815f09bd49be0cc80b2a4db054c337816d0d4649ae3ce8879116149a6301862aa4cf181414f41498d9e144a0a1c149001e050a2f4c099018517962f4854d0bc918be92c813e8c5318a4399862ea4cb17042f352638a9e16ca92cc11b023207d23e1d2590f8549863078472a4a30ee4307829e8e370ee414e47198e321cbc38d5241842a4902002c0050006494240ec877103922664638898902b22d441047698ed2205292fc00124bb166c10e525b902a496645a88828f9322d43e45257902e208a92ac003108f170c13847738ee6211a929c005000222162cc83fe8edb1db444248178eda205a928c5c108511dde21487770f95493e2f3924d904222d444648298e92188a3e2c8b70f890a661dc82988eef1ddc414524b916a1f0a924c11f028d491e0ac815d004d49160ad8157004d0f4e1d983d2989f061c2894b8f80ca08d25c4c42f08e52b9e1cc820707a50f161d583c48cd7047416546658cd61564332432386460ce41908335171d0c8e5738c4f06462e62573c327067a2e22570cae7248a0cfc1938ae0a48b2b9c627832515e12b9e19c8321066e2b9a921c61f0c364622920c11d0c820b2a91fc2110036158c11b523d83ca07ac0e3517d898612ac8be523b86120d5291ac2110ac20b0c11b5231a46a48ec918522ba4560b7c1689114a4770b94168911ea46b0b7c91a523385be48ca91cc7350e5e06141be523785b6420a918d231246b0bac16a9110a4670bac8535231a2120b6c8aa522fa45e186c30b90b6a45f42e430f91b6a45b48b4847861f228548b630d8617211948ae88582d5229d48a602e806103e9489e15482b314d548960218146a447129425b8ff89caf00b401b80331cad) (ReplayFast.packedGroup 6 0x11e43b28547287e5104601543f8dbe1994a1f8c08a8831b7c33282ab01e22f3c60492610cb204ec0a184431e0d50fe32c813b02863e6aa1ec7a90fe950ee0d088c3261150e69b581a6a86f0aac5e7542fa85e3022a1ac0430bd150ce46186eea863010c061542f8cb204eca16c1431fed50ae0bb8504a85307ac28a54278eda154aa11c22105360a6439e9422a84b088414f942383de0c6a991c0dd2645508605687cb8f16204a3bac273009a1dd43e5541f8b6a50763b6880aa8371134314541984124f72a0bc40308e950569de83c6a82746d47e684c92321504601f940fa57a020aa06c42f08a1502e0f5810a83471e940d154098aae159c3335407880a10e2a02d24506ad500e22685468a07121c28152bb822e4aeaa00c7a910054ffe29a9320a7fb01a420d53fb8ec64bb29fcc1810306009a9fbc18903e94bc610592f0a7eb163c33353f38f1622529f8c7570da21c5a9f7c6830e8519163228742a7db081c3b183d2a7d717f414553e98b6a4f9e3b687b8a7cb1b641bf53e38d9e14ac38b53e1872a1d2c1e253df8e720dfa9eec7610a8d4f6e2e6827ca7b31d849c553d78ec618b29eac3c50de24f4e45087fca7a31d94104854703824bd29e7c0bf27494e6e3ab939aa79b14d410492faa7971db444753c98846118a9e3c7570a664dba9e2c299053e182414053c38be218a29c8c5330eae4e429e0c7c110254efe1e193bda6d205b29ddd24506354ee636d8516a76f020496453b5826605a29d9c15509a94dd62fc9374a7630f149bd80faa75b1b549d653af819e042a9d6c189058a0e029d5c7a70f3605a29d4c7a50f5d4e9e21c845291871eac46153a58102041a9d1c0d302154e8602c8232a73f04242228472a73b054c0b6539b841214dc2a353998a66151a9cbc1eb02094e560bb851f0d8a141a9c9d2990bcd4e461078546a71f034c9c6c0bf02114e2e10492d8a71310bc9c3c1910db614529c2c13303414e0e20184750e7a1382436c1670f3e21b29c0c1fd26ff1d441e2537d81a604229bdc79110054de6068871aa6ef05dc0d153758192118a9b9c89b0c45227e402889ea6e314649b7c20d0a8d4db60bb816f03424dae3d28798a6d31e74401535d82ee1b149adc4870a094cde416878ca647183c38d53178bfa0a323c9c0fd0f26188a987c773101d4bbe362850487ab0ecc1ea52d98a6a151a96bc15302d14af602a805703e94aee3ba87aca567077c43e47938f26227a957c60308e94a9600a8082a527100c27048858d8a2212948c0c901f94a0e2588f88a503181414d52798252192c166526f91421bca936c211256529861dc92ba91a30ee49ae48cf80864a0a466c01525010a76108829c91970ee498b48c984224cda463c02d25492316275926c917b092c96c48bb806249ba45bc57f252505f629d817c84ef0ee413b48b5805e4c3a3bbc0930eed22b61d89322914b0ac453048a387564bba1f8c3d907e122761ec92d6821b171408648858a764af243cc761255d21de1ed888490d700f493c48078afa4a421e3c3ab078d0a2e1d8828a885b0f7421643fb87b60fea200c3db08010c1e1d78306851b0ec4146442987ba10a2181c3af06050c061d7830086cf0eb41b3428f87620a3a1e1c3ab07850f061d583c0877f0eac1df43ed87b20fb21f5c3d907d50ff61ed83fc87ff0f6c1ff448987be1222247c3df091d122e1ef848a8a0f14ec28344638a7e118a281c53b0a051e8640387a0900b201c40247f7900e1fda3f6c8070fd91e7e403879e8f27201c3c941df90f2077a3d4c8790f5120ce43c88328ff321e4435479190f21e423cec8790f3900263fc80088fb71fe43ed47c18ff21f023c5c7f90f151e063fc87808eeb21dc3ba483d90ee20f23c4c8770f11014e44e80529137227444d4831913a20c23e8c89d0fa1213e456884e8fc322b43f04857915a215a450c8bd1175219e45e8866909b22f442647f1917a1fc23efc8bd0fbd1ed646387b48ef3231c3bc4865918e2192429c8c710a520b6463882c8fdf231c3f747e3918e1f8a44bc897114521ce44b887290c7225c431417f914a05fa438c8a510e120e64528838904b229441247d9914a1f623c3c8a50f0d217e45b885e906f22dc41b47d7916e1f5a3d9c8b50f651d9e45a8766908322d4420472d919a1cb2440c8d10e5921fe464872c90fb233c396487b91961cb23dac8c50e5918e645086388aa721f42a947b390f6154a3d8c8810aa51eb643f855283bf1ecc0ef47a18f6a077a3bdc7b103bd1de63d681de82ff1e840bf40538ef6014a004c77900111dd63ba80088edf1dbc004476b8ed600223b3c76700110da61d683688a0b14ec28244d38a7a134a26ac53d09a9119e29f846688cb14fc232442787ba109a215c3dd085510961ee8424891b0f7c2465223897e488a9a8c3b526a14ca61d9932887ab083c1ea533184224cc29a0c21326814cae1da932aa6770f9c99d52d38b524b4a981c5c526054bd610592f4a56f0eb495b52a787b64a9a933c3b924cd0a6e1dc829a84f7084c13d427f842609fa13ec21304f910e61f284388cd708543354317876e0c5a18dc3b706350c761db831c89330f9c24c4381876a0e021bdc3b506f50de61da8378846b084411a4231842208c211bc211046d0a061098280858f085416342cb842a0b2a250c3e70941126e1f3849a845f)) (q (ReplayFast.packedGroup 6 0x22c3db87bf0f761f243c4927b04e202b444885e30bce17ec07587490f9e22b292bc5c30b8235a4a8d8e0c800b1174002925724a555066b8844b1b1954fe1db83b30b6e29f41968a70aa7b16642d953cba9fa33d266ec5770b32185c2d993cb0bc533663c1881508512a1e0f9874108ea33546638cdd19b2187c078845d150d54ee92b842895b30aac1598ad8aa7318fc99355378c7e15caa9ac5cd050554cea7682168f5b20743d6553186660d145e9552faa5236aaa7ec3b5076e0ee413e94fd04f554b62be85891bbd548e5b582a716e154761258d88a9c31db42d854d3876a0edc08e82ce9b93054ca488dc7a4d605a2614c2b3055630a26e1c509093136562b08230999f159c3314781aa521e046cb952b05aa0b646f28dbb1a4e162c3858dc2999718fc9964781876a0ecc6ca8ccb05aa0b446e487810b16371c1d08cce9b870edc1dc86690ac208dc6d8c00b002e0512667c03b1b6253c46e28dfd199e54741f784a50cd218fc6e14dc780761c2c3848db11b8e53c46e284b707de54746678dfd84b653423c0cdc9007654046fe8e511b721664a69825b19de013c3c083ec9b930edc1dc8239046253442aa85611b4a39441298cee9b4b36946e48da98e1619a26d2c24d04a6331a665d5292a0236bca918dab1b4a08e412994d11995369601d82170b161efc3dc88110eda0fbca70868f0cce199431f87091b4a12ac6d44d95807654a4a80864f05b60b946ca8d9b1b56534c11c8d6b100e1efc3dc88110eda0fbc32b94e0a9a70edc1d994d2aa570b6c6cb550b876a0edc1dc822f0462005ca855529876a0edc1dc952785920b1c2b09525802e08daa91c3b5076e366c6a18dfcaa43022c056551faa020edc1dc85930b3208dc02c8cd4aa3b00b49e0551b876a0ee4a8cc5d701460a0a3c0c3b70766204c40587810eda01cc2da833f0d1e0d546dc551790b221f2a8ad4270b69544e9f385b2aa231714214550f88ba387427e8e149a5b38740cc8d2caa1b03ac0768d7caa171584167529fa53e085aa84c3b707660d42a83c53f0196077aa82c8170ed5286650c832d1435540e3a087350c5a07cc23a8d151a02341467c845d0c3e2a1aa80c3b7077253fe2d48065046d53f62af8015046d53ee3db87bf0f7620543c4927b085202b423c85e2a9e70234a7954f98b320feaa7bc0930b8a10aaa7ac08d016153ce3df87890161539e31f8660a7b704a432582cea51b49ec2f04d4f8f0e02b26a6cc81066631326a5c3b50772539a6a4cbf706562f726a3c3b507724f6a6a2c5772519350e32082c89a3b022c0584cf59a8e08e46a78d4505b20b5468e8d491a9a15f40a181bb19ea00cc10b8d430f0f1e1c3dd4d43876a0ee40ca81bb19ea02c4042808b011a350c6a585d7050553c61db83b329df1ac41aa54ed8f7e20441f654eb8e121992a74c63f0e1219a2a73c09904f553963dc876d0f7649ec2be86190bc6153c2d854e38b32013c20054e18b324c62a6fc4d72659537601f94db823e0512a6cc4150d79534ea698352a9af1c2c1d054d58c7e4ceaa69c735076e1cfc1d983510d6d351e6a78d45076e0ecc16883511a8d353e1da83b70592514c3208d1d05de353aa68c3b70772533e02c822ea94313aca5054cd8726228aa65c3ad0d8e1ed29d8c75104060acc9d854c980760fac9e0d3c1042d531e10982110535531624a84e28c8b192432254c39f6e0bbc8bc54c18ec24dbaa5fc20d262152f605f8205038d52ee0c886db0a2552e63ae86b8a96f03340678026a96b1d74a5653998eae4e629bdd37b078d52ce0ba86c706d152c610792faa95f1a2418e54ad84121512a55c20d0a9152a633c8155060d529e1059499869e5262a52c29f278a1ccc57354a3871e2f9aa50c1530cde134aa4fc7e70fe55276881824b1ddd526e2c483eea9331d7c9605497a92e094c12590a2a92f3a641268ebca92b0ccc0a88671060d524e0af84e2a92319bc34f548f82a2054c5eb4127824e048c0fa548d8d8a146c984548b84020e4c3a58337078552261db834910f1521e1da818503e952160c2837ea90702fc08354818c1e037423a547f88220982a23c155288d51f605c843108a151ee2088266a8f306cc92c5477813251caa0fd41f07d951d6040810aa8e7173413f547184fe027404c8108a8df0c84539546d8c824fd2a35c6410ccd51a610192f70ea24b443fd83c6a8cf05dc28e92fe81cb00f406140e382ea0eb40fd80e5033e038c075877b0f360592072c7a70f461e6c3bc80e502c951962c58662a8c7013410f54498c1e5122a30c29903de0c72a2fc5d50501517609881f90341516e3ce87eaa7574eac0d3543da87a0682a17c2db1d514b66a1792d917ed516615f92b6a8af0e6497c4ecfa1763d540758ecea89b0554a2652d98eca4b62a2ac2f10fbe1e62a29c11d058d51460af84e0a89f0ac45be544d8a7a0eb433c82bf060a1fb4440451187ce0f94288544b857e420aa24c0dd053d511e33c8304a877498498f9322a85f2cc436f942f1536199454685210cb204eca1d9447152d50eea1d81f9144150be36f81fb183250bc3328c710a42196409d943b18fa511e2948143288550ee0bb86c52875511621a818f0a2950fe217943ea887196409d9000a66f4cdc07e543f8e5e1ccc28a81eb08e550bea1f92f90eca151c776942ea8831cc43999424a87f) (ReplayFast.packedGroup 6 0x541e3cb816caa07545ca5054fb8b9a17d2a76c76d0b5d53a608e82cc8f9734743e583f0a9a722ac43d549b80a2167c1ff54938ede20946d9541d837e050a9f5c34711894f5605185d708714f2e08e864105994f0600a80c2a49f0acc9275397a7a61bb29b9c36b07414c4e1b5839ea577011c0a25299823a0512942c3d306a949963208668a4af032c9f5485f90be202a927c7510bf2080c23c83c726e6200291fd3d30ddd48d694f80769cc3047c24d4e518af60934a6445378eae14dca564e4d8e961b149ea4e318422097a714c75b0d791afe3aa86be9c4b50742d942458d3209142da4e2184ae4a1270ec1e1272d3856184923505950876028821c8fe31fc41b44e0d85b60bbc7364e01811a1704a7d4dfd86d64c7a6fcc36b06120b1a6fac4f9262137b634984ee9bd3158411a4ddf8aee33bc6e8d3e7042d372e04680ac9b730dac1664db3811a36ca6dbc599009e0ffa6d9c5c10851164e2cc85929b5b170c9894dab861208d26d2c59b28c51f162cc85b48ed71f143b54da186120b2a6cfc68b2925366e206805b0841363604685c1249e10a26bcc033005a39826b4c23906a1357e01d949a9ab71d3c6aac3c319fa1a7a6a9c3b50766535a6a8c6b11dd934ee08b8637091921f6a83887c9a6f162c3344d2d8b1200ec1f64d158b1653a2684c6b10cc934163a7869f1a030f1c67ec805116533de3a783c699eb06ec0a14ce98b86179a672c11f244933560218a86999b155c6674a878376492245bc3b5076e350a3c0c3b5076e514a39dc2ef1a4d0a0e2e188b683db34040f68cf50e760a0c2be8cd50f0200b410b87b70f7e1ee43b4877f0eda33da3c0ca8703da0a0c2be8cf5199a00dc0198ce50f0254a42258cfc99cb07b467a83b7077236b46748d3b00b2534c2b08236999b0a0c5438ccd19aa15f410b87b70f7e1ee440a878910221db41f68c311ae23634225843d19f23394a904cd583da33d4a808cd499ef166402785b300e211e41ff4ccd99ea07b466694fd1aa53336a948cf4950f07b467a8d01199a546c5438d050b8633da682c28303da33d4a808cdd19a933dea948d52999b07b467a9501199a3356a948d9a99a34a642f14ccd83da0a0c67a8a8719ba1704a948d9e8b27013c2c94a8799ea07b439dd5291b4107b6141857d19ea54040f8873b03da1cfc6668cd1150e10fc224851519aa0f6c2cc8d01042e1edc3dd87b924f61db467b8cef1c0238742e092650f661b7c37186310c6e38a470a858f0932198427b84e099ef3334141857d1a02085c3dc876d19aa3344543844b07d23894618954099ab3344543843f08963334141857d19ea54046fc8ded1bd2185c2e085e3112a1f0410b823904a6534466a4a87999a0a0c2be8cf52a022a1c680821719ee1eec6ba927b1a8a170c2e08d5b2a3637a2680c28319ea08e412682531a2933de1418599150e33342be82170f721db467792851af933be2cc8cc58c2e16ca543ca8719ea54046fc8ccd050615f46c6824d042e1ee43b68e25186316646a74a8799a20a0c67a95010e8207cc39a81e707720ecc21e8475021218b45438d011a123414a818cf90c3e117463282a718612a1e0f981e719a2042421e8447199a0a0c2be8cf52a020edc1dc923f042207b4543806929a201646fe80412a3e08e410b87b70f7e1ee440a87890eda4f2c0528027198a022ca908d1d19ca37b47008d2d0b8a047c215950f085133960458cf52a0203c46ba8ce51af133163a087350c5a0a0c6a88d5f1aaa03c430f953e950f1d0439a8cd10c5a07cc0f38109087a3334141857d19ea54041da83b9150e094ca8682170f7e1e24a9080ad198a0214a9a4cc5999a0a0c2be8cf52a0233dc6ad8cc51abe013c12980ed25451e863d0885b2941334666682830afa33d4a808cef1b96166469b8cd129a208e46b882170f721db46e88d4f8c3e16ca69bc28319ea54046e585990afa094c02782170f6e1efc3dc87690efe1db41ff80710b6611e46e84cef999a0a0c2be8cef04a64f0444e4cef999a0a0c2be8cf519de085c11c824d1a2b53446634cef850615f4a764ce58b8a11742144ccd805a00ec67a950105a20b6c6728ccd19de53c420f4ce599ea1cd41db873f077201646fe82371b6636e42aa8561082a1af4333459388ba0ffa141ccf5050637f46db82d12a5d0a0e67a95010506164c72687cf8896106a2c9cce505061f3c2c98ddf113a204c3e0802d2a39164e92b82830f9e33d4a808df519ca013c016843f1c42383422e93cb1ad2024c2148cf5076e0ee441588230f82205c10b83ff0472164c11847cfaa5a160c2258e4c8507339468a87cf1c9a0a0c2a68da4850734543e78e4d19ca33d469b85bb050635a42e28e0d087a1e02141c02d076a0ee414180851b12092c0758d4f042d369667a95011bea013c2a5952d087a3884706845d011a54ec1ff4d378f9e393468a8ce5005a33d41db83b91a6e085c11c87810462542c2c685611b560b6c16a8da51ca134de67a95011bea1edc3df8815102222746ef843d1c42383422e808d08511f3e68a8ce50f9e38340468d370f7e1e244488e209a6f495c2c18cf52a0237d4027802d07b607c41db873f0772085c11c824f0462542c6db85610b2636ac16d82d91ca234dca7884e1265a38c431b92ba8f9f495c68a858319ca00b4a8d8d690f9e5476a8e82168f9f))) (q (q (ReplayFast.packedGroup 6 0xdc4aea841703ea02649238d9aa67b0264aea427b807a4cf413d565d83220e02b2dc065046558c603096308efb01343be561b81aa586a3e1c7c30b65596627c8354a9df53bc2c855498cae04e42768ffea9971954aa4476f8cae3fda1b8c1eb06e20a6209ac6550e8e032429f81ff0d3e22c4453879d1066077ca6587b502d205b4231811101221b14098813500d605fe0bf876eacaf0db41665655a412186490556538c32472ab27c1431feb593c7fa557f826255fab09c7390e66584ab28d1ff0c324802b27c61f0c36400a7facff50c323fcab26c3d517e958469b181512c9658440b5564b8ce21e5c3ce87e311620c1415f8be70736306cb24c7470caa1a7ab23c07900fa156c2ab841525ea164404b8eed089e009c0c58438a6c713b4603427b8e8200f4041827b26c5591620a86b10b21590e02c8057063959061b5831ca783002c9e0563f867e0ce4564563dabde58641108325066e2f4ab1dcb752c730ac45295637835a030ab17d62f054a0ac452455f9808657e2b1acac3054a2ac240eca550caa07e40988dc88f8f1f1c40e92a6ac670a1c5b55631861e08d2b17ca3505562daab16ca1505562b0ab15cbbf0556292ab14cac905522b0ab13c769080157f610685570aaa4b94afe437186e2027c9e25625942a0ac4558562395620abc5645621868a0d1c5b8561f8e820b2c164836d024207d2b0ec1391b91586e04c8298ac332b241598a14a89f513c52d5617ac2e0aa41578b6aac2f2dc41528bc28f671d3c1d58619130a17dc1538203179a0f0c307822110061fec6008bdb106614fc33887b30f695856597839917cd584e29987108f6716fc064861901e611942cc8e211106221c3d9927b0d861782b08c139180d583e3a081bb0c5d5796a1b860f2bc9583652982b317dd4c96069861080e34c94038560b81e203cc73256098cae301ab03c20b258158165fb82af16f9580e5fb96018566296aa1bd43714b557961dd838314b62b545ee8c0325b2054429f839d07362cc4af28be8a5b34b6460e55ff8aae155496495fda7461842afdcc0b0caa3022afcc1bb027e57de00e80c2abeb195c52955f38272294aaf8c131275707e49d555efabde0aac1548a4eabdf2f0c1598a48abdb2fe4af5c2b314b957a632b8b74abcf0ac42d68a5aabcb04c407155e38cb22dd2af0c1391651577e1588a26816719c435140af8166000c057477d805e1df2976cb7f2bb20abc9768bf8abbb577452782af1469577615882b316e11df6038877d1139576e32a8c18abb32dfc1588a5cabaf534c35155d581a20a62ae9c39316fd574619b8ad2ab9f0a9c5e655cd852618425f5d5cd07260e145f555cd97c20e345fc55bf8cb2195c60e55bbab7656faae5c54f1a8957260788a589c4b38941f655c78d1e1992ae2c59b0b65570e5bf8b13072a2dc2ae0c2ad17e9528e3998c1b29460e4c1cb8bf515ce2cbaa51cc1b17ce528c1c4935f17e956fe39c837b06fa0a4cadec09f04fd56ee18488c8a9472cbca518c1aa6a702fc9a9935f16e1298696a8a60a83f15eca0f4dc989d63722ad3c6832b4d56e60198dde8cb715fc32d4cc58aee3312adbc03507d938862bb8e20a9cb0934a7255b58b125322a21c52128852326a6888c8ab6700cc10b46bf876a1afaac8c03507dd33be2bb8ceea51715dc9455469856651a29aec51d26b94f469e892f8a98b1d8c960529582b656426d2c02d2529091e1238da49af300ec6bc54b38d0653129f0c38f296522d60fe93e084ef1b6413b43d987b222d297dc20b25f521e61d98878a55f034c95755b183c207ac08450498b6616642cd904908220fb481f55af8546251aad6c96d0542251aad5c3a12b530ea40c28380919b0924a4b48478116211a13dc09900aa016446693c504f5569e2b7856d248e009c20584e0ab4b10c406b8470a8a31a2ca2855a38ce20c12ad0c52d2831567e04c80950e355676314959b8896041aaccc2090a85565e39e87390c9a4d3aacac1e903c6070a2e7c5cf0871564e02f81f4ab23089c18d558f819617f4233558d828a070aac5d58b05b20bbc89f558b9fee0b6c7d24fa19f420b6c16c8fe69f433e84177912eab1356248a282ef1f51562616d82d92009331e0f6823f0476331aac3c6450599561606981f4ab0708040b44909920e24242b9558183fa080c1008a10908b21c4422557f890e14747fc557d857e0bc2abdc62d04c2180411b46078c0e15caa1fc529085e50fc2a381e103ca145439c8472aaf3032423c85f908c955de10787650a8955d604c8280aae71ccc39c8710aae31d4c35a556f841a0422ab6c20707a155ae2518ca4aad306eca1a5567807e0512ab2c2b101f9558e3208da0aac31904331555fa922557642988a6aab706f40a155598876105a6dbcdb7103a1efaaabc02d0afa388444587c1252955560dd9430aaa7096c998555180860512aa7c09904fd36a62c58da89a9f15f41268d4eaa9b366c20b554b82d2509e9b483c28b63509c2d84d3b895634ea32dc6e30cb54c161ec84c3050649f498255498cae32c2aa3c01d028d551600e800d0289550e184822e918f0134463554190261e2ca90553faa26085aa9ac11d027d54be0198806aa5b4fa410b551f88ba526aa8ec487182553b6a76880aaa3700fc9998144a52b15f494a550f8afa085aa86c5cd0501542e1ef84b11169) (ReplayFast.packedGroup 6 0x104c23847a78f4e57f28f6c13102c938367068e7d05b23aca758ceb11cf51e9e399820b07a64cf4b03427b84f609240d687a717ea02fc59791ed23ef4f1c60d51ed83fa029c93947a7835a4f1c0d6827b04921e9c12682af2c2e183c5f691ed17f202fc59283a9072e453a3d3c1ad278e06b43d3827b17ea09240538c1b23ee2cbc0fe9273872a228c40187a90e664dbc28c9272a3ef02fc0d647a7835a585c3d39309278e0ea23d3c1ad0e661e9c9e392ec8f4f06b413d824d055e585c3078bed23da08ec05f87a7164947b610687330c3657f42a385490886104c8f6845d23ed1e9e15791a7071e2f842ab95fd0f4e4132939c1a50276301a782d27308551e9e39c87332b7509ee0d693c7035a1ccc13d960716fe02fc58995c307522dec917873316e207f49b880a726de3c14224918d0a521e8c3d48b7516f22194460948d0d8a05dc258850484f7029c0d6827b017e2c4c399820b07a60e0c18f93712bfa01a497184e5156207e4098943902d506960d281cd034d1bce32a87490f4e1ea445588c1263a1bcc3929672a5b300dc10b427b863e2dec05381ad0e662dc4b0b875104f60e0c9848b1303fa4b62984c0d10ab6081405a80bb04560d4213dcb7b16e21d4418f80a7035a1ccc13d8b1303fa0e4496cc3c310061ea4782d36f0a5214649bb8b7884f71ccc9a9422b8e824914a4381f5278a06041158026835b06b4ae083d51e0a09ec125823b049a092496c8b2f2b822964aee860f18024be429f8ad302624c2460c960928aa1c7c9b1816b24d61a82a2ad60926c605ba984c131070607ec1a58bdb02a2059407187970f322f9c3f188a107360c1ca54830118361c7c3928c0d05b613d498486eea5b3092c12682492b821ccc9af8ae725e6306c5698be7070629640ff92d9183219543a38c0709da04e40b752d986962f6c6038151057e196409c945502c93c1613d95c11e0a4b641ea53098a3255da96cc2b1049a08ecaef824b0492589409892f92612292c1a5944f0e9a4b64afa816ea6130e0c0fc813102a205943cb87990fc62284180830705b60afc3928a4d07365764984852114a53c1613d82b1049608ec12695c10ab21ccc57392f3040e4b0478294ad06961992758c2d91d6152b652687390e66292c16482bf205e23247584f0584f6570497995d90e920ac4399820725822b9c125823b049a09242ac96251e0a513c32a95f302de4b662768a5282df1a94458879d02d705bc0e7816a9e0b29341a58a4b0592294c15f865902723acc818934d1f5909ee5bd92d904f6577430795c116e60f5451a80c90a7e4be418f95df146a07ec3278ab102623c145be86650e9a37243868b77289b13ccabb4f0595620c7c0fd834b0d622db4abb8143075e054478280eb02ca1e5c294877902ee2de2782cf030c323c12a16c1d303414b6613d95c125e61ccc10392c10cca14d4b3b427bab820f545bd827b2ce2577caee860f2c5e2ac409892d916fa57a4a1652d9abbe2ac409895dd0c1e2dcc29f962f146a57041c1831f06962db40a880e316de0e6caec95e3285909ee5bd96712b820e641ce83c907060c7caee83bb0ab2155439985f70e7a28d455895d916de07fc3a486c704f604b40df81ab29d259fca56944d25b20d5c32a8dc9063a057c5bb544d863e0d2c27a8b6d289a2dda13dd5c12ce20e74aec8ab12bba183cb17839907920e0c1dd855904f64b6432a8ff7156204e45ba427b96de0d2c5b682c916ea0afc32c81391f5906b6ae08733035a0f3c9609665040e23345bd95f92cda2ac20d6d5dd2b8259c4afc966f049a08ec12596752cf206b4597827b2cf62b4a0d6c3c90aaa06b4b3f827b1d1559e6125824d2bf20ac4b3c967d2bbd59e62ac839d073259e4332567f8e721ccc39e963111a159e6526834b14960b2413d82bf1d6159d6b37824b04760934aee96712b8257e4b3a9679165e59fc60c96092d0309ec56981311cf959fe52c81fb063e0d2c5ed827b15a6054409881651cfa1e5c16d87e3060159e61e495f907060eec2ac839d2cfe4b64b049678acff0e641a582c904f638347785675acde092c12696712bba156415896752bbe57e4b3ec27b2c4a59ee0988e7aaceb5774ae0839d07325764b3a944f0caa59e613d8ef0aceb2934afc834b14960b2413d82bf1c1a3acab37cb7b2cea59c4ae095f92cf259bab36d66d2bbd59e6399839d03821994b3bc6b1295959d65bd96712bf259d4aef96712bba183cae0962f2cee513cb1281312cf2584caec56798caa3fdab3bc60f16e614fcaef8a352c5e0e0c18f834b16da58940a8813101c62dbc1cd95d92bc63fdab3ad671038252c4ae056738c321a72b38d2f92b8159beaef96252cdb04c47fa562f946a11e45b955dfabbe2c4aaeed62f16f629641518bccab8357745bd95c114b159ae99f92d5053159a60518452accf028c21c5665807a4b04b0392a510d5598e3a793beacc30cfc5dc565fa48645dc30c9174ac8f2af41a28b96971b2af45cb832b17194c962ab855525ea4c9408453bf84024efab1bc0972c6d591693c831ca80b2af45dc84eb17614cf61e4855b0e82034497a803d2c8a0d5cb2381f5061e4cf4a02564780f24bd401e80d10c1e156c2aa87412c8e025c01383f3024e105c9388d9aac8b4bd401e80d10c1e0f242ad85550e821ce4399873d2c8a0d2c35a88c90b1e)) (q (ReplayFast.packedGroup 6 0x2074ae8861f14a6195c80255df82625782ae8c81d0c3e03c4781481da9de3f62379c74d0fae0f5418f927301f2162c39995d12bb21bccb17938b25c60ac4aef84f310391bce34792f907060f5418f95d9271652c4aef85190a5207e437995e70caa4822379cb7516f21bcca3355f58692088412f53258fae082c99280812bfd4c9639987d72c0e57d41a587330fae082c1e980f90b1615642ab85552bfa18440699324abfb1ccc3eb820b07a603e42c5855901a24c96b0f873304160f4c99288312b16187cac455f58e661f5cb0380f906ae17cc399820b07a615742ad87412bfe4c9403c807d01fe02dc05f9245004e4fdc1d355f38caa57a63a387990f3a228445895e38dda1c9434f55cf98322f6c59781512c9607e4ae755d18be603e2ae7c13102d1563602d84708f8f1ccc39e834f0d6d08763e3821ca71b08149c655578a521502a99c1e10a254a8624384d29ddf0d141958c548faf4a8477780f90b161ccc39e8bf515a61f5c27286b526c74d8c60c47d795a601a4399873d27162cbc3eb945518311f5e3a783450fad528e94b816ca5434a84ae08bcd01a203e4a13c73324694a8607c858b0e661cf493992a128aa580a950d42724e63bbc03487332c324a849c594a3295b13b4b0654a3ac320acc51387510fad509e07c858b0e661cf4a13945589f21ad2a13d2732bde183c07c858b0e663b7c527960308f217cc9c58b252bda0ea432a83972355500e2799450a5430c7cb1e825ea4e703e42ab85550e66481c30880d1246949be0ac849ea46b55bc226936ea40f083439980d3280604220c1c01d03065632777ceef2bfa570276ec24d1db941ce0f4831ca0e30544ad1504f8a2a143c0c59326845702d41154edd84963b72824d3692b053dbe33784d49ecb05440b44f0d8a561452777ceef01f2183c130858d0b161ccc39e8f0d1e293c5e99f841a9e2b0984110835504cd3c3635a841b09ee4cfa777d5fd1d2b57bc749ca591d1b573c5fa4bcda4e6585c5fa82a1179939965648ac305522b4a72cc37103e901c6038953c9063010cb0741ad817a491207cc55d01f206b404095fc8fd700b491a47d7840204c41c8942702d51ece09281f48e5b49bc3fe46e1a4d605b22cbc6e10f6909be0168da5009e4a8207cc1ad0fd652b411c855b0aae1554399873d14b209bc03d807f01f203c42cb8285054e18445fa872d04be0f3c960823703c6081c18c83f308a6116421885910e1a009c16083a68e5b0d3c3968591082a4b8a396d4b11dda4be22f0c16d24d61a7a2cbc5570aea2f3430794ef07e6114c22c85291ebe10e444680a31e2503e6569806901f2183c5e682a717ea3a541ea40f98aae155430885970aae1554308828518022b4c0ff82390aea03e412d829304422f6c1928f3920e241ca07cc0690aea17dca9980f9006656cc3df87b910221db482440f9819203e4786878d0b3620b42d984651106492c10e4597850a2b4c2ba82391eca481ca9787bb0f721f643b682b50b6616e41a2859b22ee096c827426f835a52b452c855504c2099c137860f179a0a9c5fa8349046e101c1f9841a84df15d40d682390fd652b452c82610432099c18f85570aaa1844600829304422f6c13782850b2e56cc07587b70f761ee43e4927b0eda211c74985b30a9e178a2cbc1ad0fd652b42ba826704c208642ab85550c220a14110859717ea08e452c831f18020a4c5ed826f28aa396478a8da52aae1eec3dc854f24f61db42f085b90dbe528c3d94597863e08e41dd834f0fad09be06482850bee399410b87b70f761ee43e487d90eda0ad4b05826f01d63bbc74685b30116153c138426f875e14fc78b8f6f021a16cc2dc84630a9e165c3a7882f106209bc3f3872d06c60c0aaddc15f06354ba627a86bc9ccb00b40198e64a0e356cc97488469dbf2fb41598a508fd706b476f90710fd601a41ea8ad31d2b0c7c1a4834f17b63064b0892f88fd70eec11c85750aaa099c130831f06920d3c10c8e95046e0a143ebcad314b22f6c60c82b503fe52540a887d70fd61ee43ce8217005a00dc0b25071a95a06b274ac7410e66002c00a805d00c2030c9af820724ed3a3674a82931d193b7e0d68edf295a2fd452c82a72b762f3456982390aea1ccc1f994ef111a41c4b0d938b01c941c612d82930442574483855bb8e6656eaae8c32b17b556ee52c82a7179a08e42ba83f329de4e2c072961b04b657448b054ada95a186c30c82392a6715d41f994ef239152b611c857507e652b4a77c03b2a6552b68e5861f23c53b7e0d682611dbe2fd452c82a7179a0884a5654a38706528aa56c3f329594a3694687baa95b099ca778420a8ab08e42ba888d8b86178c44688950f921f0492a8216a873194caf64edf847250e476f85750c3e3bbc01682170f7e204444e83f323c550e62ba861b0c323b7401682170f7e20441f9889d23913b7e2ba8edf240e00b440387bf10220fcc44e91ca843b167c10e537790661192976c1e309c109ee5e982b3149506b60d6827b25da082c9925371824a595a99ec7d70f72085a984c1fd072a228a976d30904f606b499e8bf505424bb45e6535390ce1ff299ed2ed2c2d4c2613d81ad24e64bb6068956ea4e7585c5bd40af806602bc801c787042d1e9e8a182d9200509ee0d685570aaa09ec93987a70c2149ce399820b01a657f42a392e30886) (q (ReplayFast.packedGroup 6 0x1d3ca1c409182a607fc07c86050166260c4c3931504561d1c3298091292203cc37043f9863e0d14b2640918ca61d1c337815303fe183c3028c01019214fc4c285f715a22f6c1d7833305723724417877b10f60444099813708ca118c04886c50d8e0fe40bf4ad18c1e181460089850bee57d45fa963f075604d2059c22b02aa02ca567c53526dd1dbe19b88c4816708ac05983710ede5862565c393149b0e5c592476f845602cc1b8960d01f2183430496050c0a1ccc39e84f90d6a197409c85f52716593a1b8c20f293109ee9359582816708ac059815581024b92059c1552c320554b0194ad0165055605984e525c502ce11580b32c32183cafa83d525f22b2c56a8a15158a0c7c3a68479019258745678acd02aa19c43078acb0e7217dc32b869f1162229c42c88330fc6134c23194a9090a121c211821915a20dc428b40b381660eec159960304f629543b7960c918b0804aa5476f82a60d143a882011dbd09ee05983bb2c0658341dd873d045603e430686092c0a13ccb12827b02a20d14399820105660eec9c58541144e14cc09995ed2b060e549b488a281673524059960317e219bc0a98a4f03fe1d34b1f94392c1902ce11586050c1e03e439c87330e7a57d41ea820f25f2523c18f95e50e9a23143b7861f25c6151c6a88a4b016622c445388590fc6568c15e864d090a528452a847917f91dbe3a692f907aa0c7ca47820f0e6617dc52583af0ce21dbc5eb47df8ce250e409c865703f21a7c51388a915ce1f7cabe8a4c857322ac15c864f29211dbe3b793990cc92f5e1c18a5317f625dc29f813518164bcc1cd8b292bbe038c5f24a4ba91e292c5eb8bd503fe3b7e3379438918b1d34a4786090c1a59dc0ff8edf0ce22314a1cc1390cae582a3b7d38b0286577c3b74edf92ca259c98a4d498c1e13cc6a492e31dbe11e45274d4989e608ac304860d0c1e03e439e961d1dbe5814b018a4f2c4a352413d86712cf658343999438acf71d34327863f0d3e136c45883f7106655e2a1cc541240614cca1c56258442057c938864b0639588e110834d2b75552e09883912a9558861a68264ac0b59dc15995d592da25bc2b9553187ce0f8c26d4d49aa623522a13c44d020d4f4610a83e70c9615ca91ac8f711f215ca462c97512f215ca418c24b1c190ae633c81550e721cf442b87e72c4908ae30282b92b821ccc106822b15a62dec5fa94ab04020d0427284f909e6151c9728c19180e3034034874f02a619bc0b687970f3a214c45884d32922121c3298c130a56306a115c6050572570410686a501a21cccb1194ab09ca13e427992e502125814034807d0e9a588441882af0b5a25bc5f89427118a597c0fc835904562c92418c2b92c421d345b88b7516ee08040a9816d0f3a22c432b94908fb709348c046a584260844aea42b98e661a9410583d301a2581c07083bb0c0a0a149e88ad316f6301c15c94ab02721f6c27c92f52962225460c88310886354432b8fed246a1f5c802928b200d4f469e886a4acf304e42d6874d09da195c0b753d18e66082c1e980d125ea52c49e88831089a3fd4b1dd5df159a04ec5505055849a4152b12c4d3288e121415e864ca0ab08ec82a55e78c7e199a352c6a52bb313e497146a58c0a58ec1ea831f2c4a513c27695d92bce29640378657027205ac3ce88b1049a1a86352871f0d41579e30295d92c760f54a27874d2bce5894276831f0cae04e4125816eabb3513c1ea831f2c4a57645bb961d89e64b8aaecca3503fe2dec3a6963b2c3a576497995df0cae3722b0ec6532c3959de46d88d90ae559d61268b7aac4b5894569544fa89e3062b1dd63b180d59ce52d82a7179d59c61c486c70ca61bbab37c6570caa2eb2b36c6572bf5207640e8b12accb294c1518b748de71bcc5bf526f89c249bc26d564b813a09fa121cf7b04864012a2dd45b060958f636281772c5f1bbc46181a0a77f054c9df4f17810213dc78b8260aaf7042c067957aabc722ac45086552bc5587e0988b16a6db14649ec85291662302460a81f902664db2081c27f013a040ab0dc24d04763a2a396c74729160e4c32a872cac2f0814a5b9486ac2307e4462504d849a08ec8265365a7424d92af4d5e902d5069609981a4ac1f2b0c1538ac8ac17371c34f43018fc60c0206fc01d002e037a180c7ef06020a1c1b35609869e21e2affc4f3262157862f78628aa47548caf08a4f05422922af0ca352a47548c15682a317854c960af831c81f303e431485ef01f14b7e5be8a5b05462f3a40eca2705462c7a3ebc24d24111bce52e82a317a103e637980f915a51f1e0aa84d281f31ccc3eb881d0de603e42c587c715aa08e42c6857527162a840a18acd0cae04eca778fe2a4e71c3ca58481da64a5894379c7d701f216342c585750e6649cca2a86f32bba08e496f881d286d1bce30786f32bc24b7e39980f90fae4e2c97c92df07aa0d24272858b28aa0c7cae755e18c1e1bcc07c858b28aa578460c55fd826204e45b155e18c1e1bcc939873301f21f5c9c58b2f02622dec52c806f25f2162c2f994cb02865a047fb80f11e0d1bce07c858b28aa1f5c1ea831f25f2083c93986f3069257943eb86f304721ccc07c92732bc11bce07c858b28aa49cc379944ea8ab1ccc39e9454abc316342c585751039574670680eb1e0e0b6c77a481da71652c40a1844d2bbe) (ReplayFast.packedGroup 6 0x4f1c513419f90a24f1c136819f06aa07e4aef81432c7e024407c88c309da0a3c3a7882f0cae0e4440e95ed0de63ebc28c851d0c7e0e7ca5d8bd8905f199c32b95ec851f024446184ed2a46577c0a1963f1a4634940fc882f0c0603e439c8bc312da25bc5f68bd3149e032c9a7865702a257b40b480e31f6e19043cb8be101e603c43bc8e6f1dee05c403f85e90701067e0fc95df028609b4b1f8851105e024407c87410e721cf49e395231186067c276828f0e9e35247d783c3073e1ffc3cd81690296054c18c831b12fa0b0c936428f8e7a09b4428963f028603e4048882f278e548c0cf887f118613b4aef873312de293c9a786572bda2b2c3208eed0632078c2a3419f83f2577c41786010bfe024407c87390e66230c276828f0e9e35241e187ff10061e6c3d4816902d6074c0a981a1033e146428e80eb14ae59dc52a84910be252ec1cf8716851f13b40fc86030bfe024407c8bc312da25bc5f68a4f01964d3c565839f27320b0c39c80912c1e2f0c2fb873d03c2078c1c0831d04d2553c13f80a30432096c14795d10fa618fc3d4851728ce2fca565c739012217fc07c896d12de4d3cb07860317da14fcb018fcd17c2038c0a984f317e12146136882f0c0217fc04880f90e722142525c5290a25230e5f78bc7054e294a428d63f0752050caef86652cda3f547e08beb06aa580c56594a8905f02cc0488bf51d1a2cbc1fc8c0714b213b43ea91f6903b08041c888c50786074c40187a925fd1f560998201072a148445187ff10061e6c3d4882e8a6f0684461931c84db4e4410795cf0f5618042ff92f907aa0eec05980910286577c332966d074e14dc1ae80e1298251c47c0824304720aec3ea87c926063fb42218f07020e09b412d82871ef5090e9b282432c663dea3d5c4e5262114de97c83a72cda1994aef81432b9e0f5418f820f012203e429b8349103a289c5998b2103fe1eaa40ecd3f1a8217fc39c873d03f220744288a5d17a2302c5ef80c702a205a43cb87990fc61de442695a302e205dc15e8381182e193413f80a30a2a121428c84ca90a307e43a386f32bfe292a40ec6010bfe52a4ad787ab8e8e1bce0a886712c1514de97c83a72cda1994aef95cf07060f5418f80910e721cf41ab881d0a6e1bcc0fc87470a4237244be926b0586193424284cb10a21eac3cf882ea4d718042ff809101f259dc935934eab9f4be41ea80b30122301c27695cf2bba4f1c05983d525f2301c27695cf041e02cc6038c1b0ca62cbc5bd80912bba04cc3a087390e66050c3328243265e4d92ae7c31f0692573ab14c1e309bd25f61f383e31b3e25f26a4d625070617fc39c96031a920e4448e4d498e821ce439e934f24da084c10a8d48ac4b0e441c28b22ac1f0e0c1c5960317c158363319230ac0b0c6418b815b0465580e16195bd86f656f41be55ed8286577c7e055e583de042aad7c96712ca4d3aaa5c1ef021152b639c873d058635266a4831ca95326344c78572a91f583c50a543dace62fdaa1bcbc1070a2f0aa16cb25054e2c7a071c38b01c54e3e0348164a6ef07841e9526bab5e2582568c5212c5d14deb328bc68167024405985372c5102ce0598733159e02cc9e38091016614dc935861301f226145668aa115aa050c332865702762b42935d4a72c6914de29b87331dbe02ca903c17507164bfa76fc4f9295535260f483808a6f02cc30980910a6e15842b3861101a635245e6820d28e9352604885370ac2184c2b386110166082c9c78d490166024429b85610c26159c3088b310262050c9038ff49a9302cc04885370ac2184c2b3861104164e3c05993c70166082c399854707a6581c2a48d511a9114de05993c70e6602cc76f80f90cc6307430989851812196409c853715a13b7e39980b3159e02cc9e380f90cc6352607c8613130a577c0a1966d15a3401c30d8ff6930b171c2fa487f8422085418b482fa85a05a23efc4ed2942132c42688548ef722e4377460b8a7a4d74362886710fd181e9f0838f02ea50f229bcacf02850ae6040826684570aa458f421d8c16181a059c0910c265774af78371012202cc39986132bba57bcb1694370e9a13b41ea92f9063e0d241c1962b02a219c43ef81ff287102ce5e382ab14a5024611581550c0a02cc52c8c0715a602cc302822b01220dc45fa82030e7a20bc07c8983130e4c543998139066e0ae4606815309d208740b442b981661814115809106e22fd439e882f01f2260c4c39315066e04e4101860f1802032439985f72c462f6c0a882b902ca03cc35a865d0c7e306c26d948b07ee4ddc40142b98e7a1ccc10ec79b0ffe533460d865d0d69024630280b315a618140598c19105e183c60080c90a7e03e44c18987262a08ac39984ed03fe0fe410e8c0d02a619bc048898518362f6c29b8ad1075e2cbc5fa874f05721dec0bb85410a52304a10ec60501660fe40ff84ed105e183c60080c901f2260c4c39315045608e414287330bee1cf4267962517b6054410e80f325c615242a08bf5041214ccb318bd7965e0e5460d421d82a219c42768bd717fa306c29b8b2f026605a43cb87e3105a08725fec7470ca61a7a5ebc8b1114e20cc3f1821d88ca0874183482f8c0a02cc56984f90c0a02cc60c84e5045607fc2798c0d02a619bc1fc8091183626144178ad198320fe497c92f32b9d2616afa882f97ea))))) (q (q (q (ReplayFast.packedGroup 6 0x24ca884eeb97de2ca41c38be49d133a241208eeaac37092cb0d564d88921c42745c57d24413a06b268e8104a208f47454e819d023af2b26c24f04a608fc81a56338afa160c2c491e2ac5f168c1194e8184823a02b16c5870b124332b15c4d90a2d584e30b8ea6ac1f43ec2648f92ac07433486284c11f1139feb018e7f1d49580e129823f204157b61288ea4abcb4d0c25a84c9218539fe12982411cfd3a0eaf28ecb04823a0aaf2c23f04a640eaaeac8210851574624381331fdd573e750823f20392b8e1968ae29e2f0a4c78b52c588d24b12773c4a5097a3b9a63bc64b18ed56be01b8e72955f0ccc6244aa5955e0d145524fdd9ff212c47ee557b8ea20f1a34acf290d2a3cb2aa5c7510c414a0e9418f90a953427c87b869521f506b605b81ac96871b140bb851f0a092abe5a1832b155d52462c595608fcb1f94ad147f7875a19c419382bf11021fb43fb948fab4652260e98368a8eb33f4b244f399e7203ac75c5471872e2a0209ac33f09d619bc0a98134a8df49e46cf53ff80a2087a370c1530dc252429c2c20927fd231629093848fe313ac46240e38262054419982bf02ea038c83887270fcb1fc43f2454583c6151256cd3470ae529c656c8a70a8cf0e2c1c68b548a6f0e5c29b41a78262069aa30c61f0c364882a1cc6550e8e080c19c94cd26c333f4a4852ed85d23fda61bc4f30a8130a66148c3718dd4a7e10081f9145530de1538c36a44f45d43499178a21345c4901869523fd307e7d782d922112b6660f82b315b101863a0806126c208da640c1390cb2132a63bc129093d310e6218a7f067e286a621c3370672288260fcc1f189930ee976854895271624a774a7194de2a4c5384a19987628641a2833314dd30eea378a7e983f0aac60f4c2f87260e445194c2b83c2151a612c8e90552238256cc2a718492a4e1548a5e951708242a44a6595162a4c5324a8b95160aac1538c76951730ac1598c3a94c7298c53b82a915152a4e53c82a91525287e50f8ad919020a9c6214ad9a44e30ba50fd439153501ce94f8072942f287c56c8a1b0552285a50fcaef143e0a9c56e528f8b824a3aa1cd22714fd2a96553832d154950b63a0873d063a07d43d99656a8170d5412f47b38e82048609087b2a6fb08349be53d18ea20f0a9d5c31904b60c729b6c74f07854c7616a913ea22b445416d91aaa60716842064e87a35218648d34c578c820b2a5a8c0d308e11dde7438c5707162d421afc35f0eed4bfe16d8faaa54700b49514eef95ca0cb45774d4d9dde3532030c061012d4876b28861f0c364872629c66f0ce2314a96fd1dd05b6448a936d23b04c13e062aa8f80a4d7006400a800b044e4914033520799062d441c78c5696930e141c88393169147de0f195e4918b054c46241a787220c04a0081a69ef704747bd4f818aae18427bdd4b70ada0b2a743c391070a2d1a04bc7410e721ccc7434095812e02540fa4045808a030a72cc74105260a5472c49638e82258cb25927e824b04941b682c69e2f174413f4e8d857e511a04fc09f03e93a1e99782369b8f168c1324d4983c2502a69fc02500464eb49a74d2582be4f4418e4d2385860d52136c33304d9305e0f1954a98070d1427687d497d317c4b094bdd8272121c3ef46f3826207e43a386550de52f660bb81de9597034ca3a45378d8a147c0bb853694b70f9ca5d8a0494ab078c18c49638ba209f2461c859100521460a9866f105f13b419f943887f3371c351426d8e8e07e427681330ca61bca0cfc21304220854a3040b387c60f8420b4091833e02cc04883f904d91f861c8946684db067c059809106e209b430086030e661cf46fa84f928aa078c2a086290c7e137c223954c87f3180c0408629020e112c78b842084db02cc30085ff01f209b4aea409187f202cc0cf80912a46083c6fa47ab9066200a059c0b307f3067c3998ede816702cc0cf80912bba29641b88e8c860307f41c883c285e3112c314428f84220972121c24b1d0d067e0cf80b315a60244121948f051e4f64550428f841a17fca3894c10a322b545668739159207f43a7963f0276195c1c883c30ffe200c3f087a905e2481c97f82bd158e05c41c04243833e02cc56993d9033e2b5414780b315a652fc1ea92f9298235445508acd01222b0c0a1813b0cae090a147c19f154202cc569820f25f22b3456a8733142a050c09d86570a8e3bb47fb80f128363c1a0cfc091033e02cc60c828f287a08343d5830127b22cc2180cbf718120cdc3ea93c718390a3e0cf8c09016630640488bcf0e660f5497c831f07060a3c9798ae7183a19945f486590d8e04e41808bdd29124b7ca6081bf04850c060a8957d057e0c043ee428f833e302459881330166306410787ab25f2180c601853f01222f3c0a1828f29823bb4121865927223072121c20f012217fca3883d50c021ccc7c0828704863deca4495532af50a3e604813307aa0c7c97c92df14b652245ee815101c62fa41cd8c1d0cca1484a21948917ba054497c838307aa0c7c9d580eb26d9067e0cf80b3051e4f641fc428f833e4f6405980910e660a3c7468acf14b120762b085670c210a3e60384ed07aa4bcc60d966d0e8e04e456795dd14b20d240ff86f317b509b630085ff012203e4b3b826d054e2582136c6010bfe024407c9677269e0a9c4b1419f90a209b4048819f285a) (ReplayFast.packedGroup 6 0x135c24c938705020bbc68f46379af618dc30f8d769af715d442f8d7b267a395401d86371c96187c6c1533d8c6e187c6c34d7b8c6e187c6bd4e5589ae15642aa8499264e005c217840c9c73135c24c4e0f90321da44128809084e000c1f6485f8a7a12f434983eb10be13ba6fbc04b0b2237dc31b861f089a33ea6fbc57500760fb499e880901e2205467384411af5339e29f853b1c71012e3b3804b19cd362e6868cf31a06537c6884d1781e6363a673c57519ce345c72384c31bce03cc6c54d178aea00bc7258e330ab2345c99d8d3909922bea68bc53f0a761424707889d1012205472984271c9e02342268d168097012c3b34afb8a7e14ec29e8c89194a100c279841687fb14ec57d404b9a5a20243b4853f0a7a0bbc69c8e550096016c1fe8df69cab15d401d8e4b1c6600fc696880f10e6202440a853b1caa391c2618525261f06549244e558aba156c2ac853f0a7600fc08f933b004e142404284271c1d392e25883ef261e37fa709ce491a32110c7084dff8a7614f431984889bcf14fc23e96c707d535060788d72908b14ec29e8633095a350442284889a8314ec37184ad0a45346e04d802699e302640134ca18c3635ca45dc53b0a7a12c431988bb07e12bee371852291774c3c24447678ece379c57d8d410a7e14ec6ff8cf1194220d441f88150f16395468d80ed117638e470948bb887622ec7254e5588963954729843f1c25394e29f853b0b8210926ffce53194220d43b487671bce39142088dfe9c8b14fc29e94f8994332847294e39811a109a089d30f0225364e0cc8524822714ec29e81130915327e40a886e95f7394c3b38de715f6384c64f8835194314fc23d861f1b25327e29f853b102a109421385c1011a39542258d1a95f71d9c6f3843b15f5319608f802695f75b7c71c842f15f52b661f083f315b12d763b494e295f7395472587671bce011c72986171c8a1394a58812d0e5614fc0e881dd0e462d74a0c938b18ca2bec3ae8c9f068a582a5aed2490282046c28981490e5e1ce43128b5d191614846504e458a8256642a1872f249254ca71cce4b0ece379c023853b0a7a5b8c72285412b32150c398924903c638e426f956aadc714fc29d853d2dc632462798c90adc75b7c72a8e530c2e14ec29e84f32dc632d2b72c7610a815b8e3b09268adc3013c1fe56df8ece10f46f3533d8a7e34b4b63847c8ecf364c2c4853f1a5a18dc405883708fa0ac4a7746378a7e4cf2247c637091d09ce3e4808f04e605e43b356dd8eb20f3a215c5c108552b2e1058acaadb7197432f821cadb30edc3408742a7d707fc03793eaadaf1814b4752298e6611d282ad229046d407682a901ca8bf0dcca2f56cb8c0a499cb65829a941f191416449ef93de27d432b8a0e93df196432a89eeadab0a6c38d80d904695b4e0378e0cada3191c3218742ad9f1d8c9b356cd81aa1c6ab65c0d505014cf669696c708f50ad699e82b4ad93120cb63c83910195b1631e863b0e854d86101874f26c20f1ab61c6d107011bae362851b0dd54c5e0659316ad8304cc2748169252f4a5c26956bf8cfa19ec2b946218bf211e431040fd840603f2b5ec66f09d61a8ab5dc40325265ae60f78474a6f7080c03782ad01fb4dec07e56b7856655eab5ac6032d671d8431656b182a619bc3a783c70ffe1e6c42b88ab2b06528425a869e9edf054c2758f6ead5f1d7cb035369a6d255eab56c6cf0d961cdc27b95710cbe49bc20492caad0f1974ab840778cfe138203ac077000201d25c2c75d09f2150251bca37170a290c1538b96985343ec88084b72199298e6148a62ad0b5a141289686ad53172c21c566f8b4a1d0a5c0d66f2d5128de5c082b3055228da5c0cb81055628eab55d4c7004e4d6402c829ead532eac32c8bbca06b08ec1249034ad4f080caa556a584060f123c3c7871a395a8e32991be999f162c66785f4ad430f941f085690ab617d4227569f8c7e1262b4ed0c121c613147c7568194a62fbc1598c0697cb2fbc1c28be4a42f485c8f2560f8a6a5662b01d6812c1e580ab3bd677218e44042648f94ad37131486156998aaa157c2fa569788f24ec2b42d685214543be87790c909663e5ab4ad0c721da12cc7ca47e587261d2c91f948a839f17242fa41cd839e07343f254898ffe1fec3f387ef29120c12313c7390e5e189ab22c15f28a249c4b2d9644ad2748bc85756918eba1522b47c75b0c5901c602786190aee095c038568d833206747c34b6987122da25ccc2932c5d2e1e5c382a917315a2e2bd95b6ac471604adb55cd8ba25732672c1bd19c94a7e0ff929e9e1b1b3c78650718d02588a199c33320e15a262c195b29dbf1d7476f55bb8d1656eab2dc5a92cb552ce0ac94b2ad0f08f481056858482403aaa0c0352a820fb2b41d4a90d2e1a648825681ac0612f425f8f9aacff2f5410d8bc69a4b34949385673a09a59cab3ec40328a1407687b8241203959ee98f8450ac5f0164b1756118a4621c440655e580a254127adc4b51eb54d0e2d69610a42f485c2599004a50757949419342acdb59b485b5677acee3e6c2618f88acef131c26290ccace743941209018acdb09048084e899d12094c11f9056ac37168c1184e7fac3639fab32cabd156a0aa4559489f913e55eaae6c5a32b99595e5b88ab1068a2df2b28d49d2c9f094c753554ba6fe227e44f954aaa23)) (q (ReplayFast.packedGroup 6 0x13cc29f94b118c213943b38c870a7a14fc2638af707f30d141fc427b8b5e13cc13d43f98e5607440ee872307f118de069847484f714f429d94b118ea1394001876709f232dc212853b0a7a1cac0ee87230ca632e49cd8b0716ce04cc1a2827b0d4516be3b3853b0a7a13cc2948533194a32e432984f9196d148e6438c950ca6325a244c01100460502240c00d2a8d041664d86531939000e3b3857909121d9c2bc883f0006378c42f8e410902130c26484b11c9234f471a852309ae37ec7228769020a202470883ed006a37da291c11f093614246728452890315e46f1885f1c820fac4048769108239146ff8dfb1c6a135c21285291af5109629d853d1949000e41f8003090210942228e54884b111422684e50ece15e4025853f0a7616bc1f58809101e202c3b4884110e620dc7228dff08f6184c2128e0b0a461b7c2fa82ef1b31109629f87670af216bc1f5880b106e11ec309880f10e6202440a804b0a76109421685bb1a2e17d46b386df0a4516be2bc84c3099212c47058d351c5e04147228df329be159c2098d1719c6359c44e88210859041629f853b1c1d000e240883f0ece15e429f853b020a114431b8835107216bc72288190ed2209440483ed000600d42138d0690731d9c2bc84b11072139429f83f709ae20ec309847b106e202c1f6889d006a36e241dc7670af212c441c84c9009620ec6f68cf31b16047c2b3849b0a5e17d241dc7670992012c6de8d2b0bea047c297849a907334346f68e048c6f20fc08284810c6e20d667f8dcf19ce208c40b88371c26334c2098e4a8c6f041424087670af20fac40487691c8a16bc6f883eb101620dc404881508265b7a2d7cd031bda37aa082c481107e1d9c2bc853f020a16bc1f5880910161da441b8e4508f6187c6bb853f0ece15e41f5880b106e11ec30f8cfb0a7e15e41f5880b106e11ec30f8de701da104c66445af8ece20fc24081050a7e14f467f8d731b9a104c6698e13106a21046ff8dd709ae347c57d4105888216bc6ed84ad1bae131c694811f19fe14fc29e8d4108fa20d43b48e451b9a135ca6f849b0ac210bc2098a83041a041402f840c8b5f15e42618d13006a0fb4404880b0ed220dc72296e3082637ca240c83f0ece16bc31b8441090220e46ec84c31c7520e62bc885f0972376a31bc57908a2330c42f8cff1b9e339c413882310c620dc41d8e130982129c6698d291bae00fc29a92488b5f15e422684451072217c6ed84b90b5e010c31b48398af214fc29d8dd91c1238ec2618afb07d64e1c4048815084e10b4042950d1ac916be2bc853f10be20ec6e78ddb10ba218440a883910e210b423e85af1ab203840ca85e8890320fc3b38579090237646888de701e2361a240c83f0ece15e442f883b19fe12044304cc39bb234446f68e08907f3464675844b087a330c6888e0919ce208c40b88371c263384208883e9987335c41a8769102a336c6738cc299b7105429e954f19b5335e20a956b1046205c6618e13081e391466b4cc3882a14f466194e3081e340aab5c4152ad55b8e6898e1319c555aeab596df9c26339c66d556b8a7e330c23e80f319f5553ea71840f1bd5384e29f8e129a2f14fc29d853d2aea553c9c39261192133ae68c8e410a7e1054675840f1bf6391440c88391a2e11f268cc7670a7e55acb6f84b91c92112421d8d191c22339c4118817106e391423e8dfb01da104467556dfaad61d9c29f883b10c220e4319847aaad7112c223843d0ece14fcab584b91a26382c6738823102e20dc722847d1be603b42088ce2aad71d9c29f883b10ba21843b488151072391423e847b0c3e33ec67380ed1bd6104466d55338eba1502a7ccd35098238ea699c4b9098e34ca99ec5cb0ae5384e076847c9bef108c7094df18a7e202c41b847b0c3e33ea6f6c03519ce20841f64dbd897a13242588d989b73340c66184131a2136662b385cb1c0a37ac70494df1a5535ce7228819090320e46b9853f0c3e03c4240442d8a7e14ec04985c50859363e3ab94aa9b1b1d5c2a045df8b82394c92685de993f394c64f83fc9b0720dc4114ca18eb6210e33f86b4907f39146f845af8a7616ba41dc53d1bd918ce30f8d8e8b5f12e429244898a7e185c23d8837107a223c44485e30bca153c32a85ae80970fcc244804b0c6620ec2208dce907737dc6f046338912012c29f8de30c6620ec41a8ca108f520ee40a8e530886373a319c04b0ece33fc319863785de34a2319c5591a8200cc29f847d107e1e2ca9082eb1ab20b6c6de8d99023a36e2277c6591b1912260258de100961d9c6ed853f0a7a12246ec8693097213bc4308839107512266ed853f0a7614f431b8dd70c6612b42448843106e20ee23d861f1ae518de6ed883b1caa156429f853d0c6e39146e684d71a3e126231bc5590c6e378c2228cff0a76206c43985250332360c6944e559b9e37de6fb8d729c9739146e64df78a7e14ec30f847b106a20f440a8889084a153c6a7483b8ab2376c263883b1a51360e2ac883ba9be37342cc8e450ed2220c6a78d728c6f14fc30b884508f6375c41a883b0ed221cc72283fd1b9a131c25c8d2929be3762025c767009637dc31b4d7b8a7e14f42278d1f885e321a31bc53f0a7634b4404880b0ed2205441b8e4508f618dc30f8423084e000c04280931aee15d4725885f1b06361c2ac855729be) (q (ReplayFast.packedGroup 6 0xdc25d85770a320c0c3f993e1256e0da41b381d503a607640bc817b0b86568c3fb87e90fda18542ca833304a60904004813d0ee21e52004c4e509d609c4004881b102e1dcc029855284e355dc3194009801221243d88053891618e2004c7cd001209c402985fd07f518ce49489cd04124c42199c0372a7d0c0e32a86c70e8e0afc19385e111721bbc28c8671114e1a74b2484e52912073445182f30d1e1f9c1818333048218cc10c9577281518ceabb8ab4839b0c9c15f81cc8bc31f8c3f7948e82fb146c0be44cb8a3a50aa13dc4870cb2146c265817d10ca212a0eec86710a907461dc860d0e85012e9a7862c800714fc001804b0a7609ec29e8c90800709ec272804b0006193c395853f03a20774391853d0a5252c427984f9190e318464a8af7068a18ccb05869f16b204b445982092b42061c0e2880519260e0c9e8427b8006178413d8529086f2bec2c785430a8207843ae94e710c109ee001804b0e4e14fc29d81d903a21c8c21b8c8925c6318c32785330a6a09ec64e45e1a5c6012c001864f0e4e14fc29d81d903a21c8c2f08c63086e14cc64e8c890a6a09ee5ad827b15f110de29f804b0a764b8c63180030c9e1c9c0e887230a8656642a0820d15f22d6c3ae87610eae2a1464d8c99193a0acc1a28395086e0f1a2f0c0031496156c2ae858b0bc22a940f081e30a52150443087310e5e1454541849309c21164210840b107517862f08aa58a52150a2f0c003009614fc615842100d24b8c5a5853d16b2193c39581d103ba1c8c0f08aa9171249c442f8aa516be17842768b56971314f4615804b0a7e2d6424985290006292c20b842100b6162c2ae855b0a821cbc28a883b08b12a0e57d92e30096000c32787270a7e07640e887230a7a318464b8af704f6321a21bc437272d292e6158afb25c6012c00187270a7e07640e887230a7a2a0c5258c6117122d62615c52d2b312e2664b8c870c9e09ec57b4a4b800618ec31f863d09be07a45254a8395062bee3ab852b0a812a0e001866110e31d74aab48618a261cbc2a0418f8a5605220c5c18f031520ee01e8d1a8c6704cc276960a8a2f13dc333404ba87e012c3b2851710c218cc2798a828c67012c3b2851710c22a4454143cd84160f3228bc8610a7a012c3b0853b107632d43b28c75086e000c28b858b0c65145e025875710c21a3c28b8661000510de001864f0e56074439186170c3610da430c04b107614ec29e875d196d20ee02584f315211bc610685428a2f012c39987310006193c320863f0a2e1d743ab876510761394378872b0a760744391853d197231d465b88711506355241dc04b0eca1d843ae851710762182438c53b0a7a0e0c1ca838916ce48e462d48638dde4f4c9b648618a7a14ec65a8cb718ea2c1c541853d0a7621842768ca490c3000c327872b03a21c8c71e869f0c3e340241dc04b000618fc39987310de3100c3784517800618fc02587330e5e10bc28b476fa7a60f1228bc46f0a2e11ca378c83b08e910961a5956c8097012c279854903c607949c1404b809650fc212404b8096218c9cd886110c614cc02586f110c621c43b74a838a7614f463a8345160d1dbea58853b03ba1c8c29e943f18ea1dbc58348718a7614f427284ed0a8214ac58346338c66393a431c0032b8e1bc2430c53b0a7a50fc5b3476783221b6c1be46f1809614ec29e87670a8250fc37885331971069e19b81a68ecf14ec29e84f9287e32da13dc39504f5148e2c586248097012c0f284f30a9110de1e38cfd0d3909ee29094331189012e27980030096505c13d863f0806218213dc73d080649ba082c3e50b164cf2025cb890e72012c0f4842f2c5611c2025c73d2525000e13d81052aae148c082827b0006012c3b3853f0e621cbca988afb185656642a181e103c61454289934709c21244205887110c610dc2448a8290e3274c4384c2b8a520412548c7330e625aea291c1050a7e14f42918a910eba50fc64a4a9184f6555c0824523820a09ec3b3853f0a7a2a4461586530a4615042a4852b03ca2e2464b45238ece30ac32981050a7e14f43ab8522985714fc29e8c8715f750fc0824a91820a09ec3999556950738f42608d388317062c0134871886615ca21bc493092214242b98437004e011c69994f890c7218c25e84b9094e376c2848dd690c7376425884c31c5a142471d451783d611ac28b486189ba136c0f7873d08e9217eb48867f2c51041613d853b0a7a041442f83f91971217e13d853d0a7604143b386f10eba32dc3298ca48de34b8c29e853b18ea1c9c391854129562a2c28c8a9116ce0e5442f87a50f521ff446088b50de20acc2ec86291969217e29d853d160e07640e888c51949041613d80030ece14fc29d81050806322442f86591939217e13d83f98eae14cc2a04105a5c614fc29d810503c6079410484e100ee1cf423a8c8918c6326c57c8b5b026613b41fc4105ad22152439887330eae1384b5c853f0a760414644483f88de11c439e883b83de138a41cc46f08e21ce4a14483583224ee2297c52f0a1d148ea1f8c9684f713e427987670a7614f413d8cb70cae109213dc4f304f61d9c36b943f0a7e14f429146d78eae1b5a082c53f0a76041236bc52b18563c32351c6d30dae15ca2d7c60308e509ee29f853d04f610bc27985af09f232522d7c5af0006391c13d842f0a7a) (ReplayFast.packedGroup 6 0x18a44468f751306009c05c813e911b186431484110b36353c4418887249649ec92f928b050e260c01e805b07c620ec013809920f100a62bb888d2a5e085c7858f590052166c6a78883110e492c93d925f25160a1c7ab8aa91e25223630c8577015f1eec62d87b8810f043420883f72c662234a7791c9208637746f091e31eba03c430d808700665a2405787bf0f76380441e87d924f611fc15b82bb0bca563c3d59308911b1044086805b07c600f465a80270426223265ac099111b32c48e4904323c6223483e4cb1ac6653ba64ac091053d043611d810c9553084c05180268b2b10342af8438821b0934826810d196a186c2088b630b12104c80e8d2d101a49ec2f185c1114a165425284bf096e12f48288f7920ae2aa482d4595849a08e4348841116c6043465a904d1a5a186c2c4880d24f64a1c8058213192a40ec2f185c1114a028c2dd8551101221040f6841300b60f8c65c8f79007e228c013859501064144087811b0232123465884fb280d32e616c8dfd205d32de36f95c6996b093411d9058996332c41ab835b05ee082cac2840c99633274206958504160d44656c6810639327633f84de99371a4c8234c998eb6012a649c29f24ce30b607c89848b2b047401f821500b60f8ca9a8083036606ec2ca410d88222d8c8268239049a08ec3488c2d021a402c109841100b60f8c64a903b19264c7c051836b08825aa481794bb05b2228c7bc4c9580b60f8c17482eb05aa3de482d902f007e4f2c920811d010654d4185961699271734048809d06d640bc16c82db1ef2416c01f858b0106507438585f526ae51dc228409d8b9a0272086cd2d101620dc409878b10121f2411d824d007632647878445114a043415282a3090530b62088b631a5a204c3c58809102a08ec126803b209a116c6499251185a229464a900b193211147874c9981e2548264ac0a328e530b6a88900b28ee30b47874c9388b6037423580d7114a5444a39900a985b03c46e54b63849a08ec82148a5849a08ec8254885914a221415182a114f9221653482ad185912561f1840902b2137c24a8572910300d42bd859b1c4920163aa862c8d23093481a445fa5c631bc58084eb04020fe46538cb10812100c6458c9308be14642a1820d2d01117e22f91850d26461a22fc53f0e9e0eac29a852916c632b41ca93090d8a200c40288630ff21a4434988851102117c8ba4c9387f232c49718c6f0e9e27ac3278c930a3214d42948b63195a0e5436288629927114422c85410a8632443989628992318fc0824c6594760cb451c4c5b8eda49ecae585b2985703c42414bd98e621cf4316409daa1a09f404e829e9783567cb554bbfa2e2187c8c04b8989d6054ca518f6e96bf3b7c04145bf8c064c0a2d7c0d1053d0ef606985ae85f31734aba42f78d164c92144d09105b23e6a10fc50918ed02261c682bf28b2527ca234087ad121eec3ec87bf0f121edc9258583006603c430d80af015a0adc15d81d9000e021c044828903fa0ef42a785bf043e0bdc17c92b2848b166c12245538aa64cfa5acd3e92a5d01c60158070968b163c3344b0d8c7e142424f45e785b60bac1778f9e88c7118c16c82e9223d118e7ea82d51f5910ae110829e81f703240fe83ab0a7e5adc927880317b2200444d880310661e441598751040618842fc80c90aee118c07d85c10152179c926842a95ef484c30b9210954b51bc93a45578aae159c334426f84a609ba423c847148e0acc5cd4847855e0ac454042ed85da38fc4238d0f1a96358c0f68e191b0a22362c1823b050e186c44648479b0a0bb471f803315ee07b41da83b904765a243db87bf0f921e244238d632a3253d470342ed85da37141da83b329ae2a947214af785da37141da83b3032a0e7a423c287108d0bb61768af71a620b5c45b8da695f32d24a338b4485db2bdc1768d3095ef0ed41db945305aa369a176c2ed1c852b3e31f8668956b130cac84aa98a125352552c3b5076e0bbc16d8d3128a6369a542c803106611e42fc80c92792032423c880310021e4444d80fb0c42029c2ec8454950703449c642cf8c8a0b3a528c0d12ade1d84a60844d0c55292e0a19676939b0acc23c954a925349640a248b39a9a2c32451c03f18c9218625d84b91f35212e06496969093032499b95788fef1a143f9c35b06351fb627c85488fc71d8c1e747dd8ec6581a3e6d61b0c591ec6048862c8f2b15542b086688ee30e3400444258ebe109239dc34b0e571a0435e47278eca2b3a391c2012d611bb622896a908b118e62c0857b0b0a4882319c61b251117862f084e709da2c2a2f0ccab09d62c120bcc45d02f11656a5b81088aa749c45c74369a8a2596cadd436787721d84302874286071a0418c427181d602b2058c031032e02c20ecc58319a25a220eac1d9076a075498f8d4b08a507566b883b5076e0ee40ea8bc1177e09c4a29830284e30edc1dc8bbf076a2f04693827106070afc6cb4271876a0edc1dc93db116e37546f284b5178d07666b883b507720ecc0ec8d4703aa50da0eccdbb1aa6379439d83b5076e514ca9541d583da0a1c6ab41cdad1a3bcc0cd8f1c80e303ac038417b88ba29420bcd5d51a5904f63a5833911461ffcaf187fc80a715f41298da527ce1f12004c327057e19c436387470caa52242f081cd0fba229c45c88a32afa592434e86ef0dda)))) (q (q (ReplayFast.packedGroup 6 0x2449bc959f0146330c530433388be02bc068808100fa0ee4683841300b60f8c0a1814527f2081408f81192b0a154c07c40af882202bc538823919e502be2098123015e016c01f808304b600a408e92e302320ccc4468a8b06aa1cc49d54333828602ba07ad20701ea2d1c1ca8c5c81eb0e1c5b440e7837a5662057c41325c602bc31482392b8102be3148123015e096c5bd40af9116117c091831f082258cc1fb828529de02bc7ef91e3006e0ad410b87bf0f7620f43ec927b056e178c2f280f501e2039c2e085bd0e963d748e1844323be1ba423d83c30f56119a057d4ef066602bc10b8001006e3dd42cd87c324b90cce82283331fc1222e091841114e208e412d8cf311150cce2cd83329117117c14284112c6653bc81f91c90b36222c2d94a7da2760b647f94a718c52287e209884da5c657023edd45f07961d0a266c1892876154a13cc2790c124de207cc45f1a0e104c02d802928920a7c39e93030c1203e424a445f899a1044678812308be043465844cd8246117c014800f0826016c3ed84cd01064b8c76f83588f331a3c1ab44cd8c52104c0408b0919c6048c04086290fb629c40a8841314fa0c7c03484cd02ca04e453144cd824602043148a1f14ca1f6c3cc884d06aa048c22f80290c520204209867f1a021d7444686b5090a298cafe85410c9e1464266810d082232c250fc0810fb6048c18f862908260fdc0348a1f069e285c5388a7d19ae13a45314cd78cf2054ca5193b2943f0204091831f0c52104c1fb8069143e2c269718a16943f29f45c492e3143d29f610081ff25c629f23edc12308be00a418f862908260fdc0348af70fb602041a4834d14ca287c50b8b89040207fc53e47db8826048c22f802915ee043418f862900b60fdc0348abd1762201c3ed8b8917712bde17b812924e1201e10092e3172d1f6e0078b5e88bf096cb2d41238c52338c09187db0102117c50b8a1f067e597c749445f8fb6097c110845f1a22597a22fc7db04be08840918ce315c21f6c11c825f04423434040812319c618a42088413100e334c56984ed08bd201e57b8807003a1f6c0408413088656640724af7900e00743ed80810822114c227853501c9201e3ed807f1a0e104402d83e3004e4d640488cfe8fb7104c3ed8403100e154c5c792750252596c6718d070c52016c1f192792b8201f4013827501224de2403c7db0246338c208841300b6043401495bb001e020c31483231a06597c5dc8cdb100d1f6e0918ce31a0e18a4208841300b60f8c3ed810d0052097c007801d15ee4eec2d2840d28922f3257bc6290646340cb2f94048fb74cfc3ed926115ee596a3edc12319c618a420884131612335c90e87db0492591c5dc47db8fb633aa66bd33f1612596c99180a308b6104466b82492cbe09348af9175231200ec23d96c725d53386386845899af2e3c02d81231a0e18a420983e3280a597c6708027248a0b8c7fa811d0632020c39894aa9613048c314823915ee08846868d112cbe335c6898b0909ce2c02689c4eb09da329a66bccd715a934460918ce315c134360918ce30822104c5708cea95ef020411c812319c618a42088413143e285c53284eb067e33aa091c12308261044688823900fe020457b8cfd19c618a4749959f01ca22363ae8a8a8247104c2088d11047201fc0408af719fa338c683862900b60f8c0918027111a3434675968109d21d7435e8d0f8cfe3032686cce3082633f468882390102104403f8af702460f8c02d8d07004e223468686291d26088468d488d8c52285c44696cc8247104c20886bb1a2201fc6868d0700b60f8c00e8d1327f2343c09481230606345c201867f09261af43a98d189a372f6c1958bf49a33155c9d34d17a9fe16a4a8092d51a2d343e67e930b1a32343ca7f4d199a0216a4a8092d51a2e078cb484d17841207d2689c41308221aec688823900fe020457b8d0d0b5233f49858ce31a0e18a41f196910eba079435e96d90cfe53fc530871b0bae33ecb408b2f17ea2b4c60d8c0d066e13a43ea4af7ac664874b2f8cf105c63fd4a6484b7094a0b7c1688143028a2e540df811f023a2bdc89c4d119a1a104c67e930b171e343e3ae96d89a1b097c014800f00b62d7a683c211004600a2681c629243a2e346754d0182b2327267fd59f2cd21c6a67ec73d0e661af267dc65d0cbe15ca679d63329de33c6678861f2ca533c68e4861b23c533ae549915a8e771d7c39d4ce1807e3384b2f4ce388264b8a670c2e31fe9336e2768ba899af32ec2748cae95df13b45314ae595ca0c941908aee99a72fdcb008c189993504c6648fc3097a3f52664c4bf0982465a661c40324e2116422985092ccd31661cb8c5899731ccc9bc4b95a45e3a1a5c1cbb117060aa45ca4c4d8cfe1a2c1ab4ae595ca0cdc626480781022af2043c03b1a5a204c3e088068053021c014857b021a53ba65ac5a50cfe1032446c411111a59a2554c57b07d500a60438411005241148e5859b155241fc4468f5f18b7353c9f3952e9553021c2088029208a166c8e5810d050e58cc6a7888b9106222c92587c124be085a446c21300b60f8c01e8cf08053021c30c8577021a00a4057821680530f8c02d8411021a021c014803d0c3215dc314888d207e166c4c185b3004e220c04c87c920f60a1c92a488d806e0f8c02d8411021a021c014803d0c32) (ReplayFast.packedGroup 6 0x13f4a7b459f8b3e4ffa2b8c9ab1b3e280223bc6912d09064e29a8b88826b0f8c1f28b9681131814528401b826a02240c9801b12dd0f5e49289450ee2248200dd3b700364de41eb8477041603441dc927f25f111de2b180d100360a7cb1883d480370344105801307721ccc1e984770c5e396439e80910416009400d85712586058427b95308ae3156c2b683e107ce198c941897888ef0f9c1f283d7106a034414c8477014e1cccb03820b0ac624744c789810a3e15c4aa9810a8ae3082c1e983832c0e0c7c2d2897d11f2262c0a984eb2be111de06882990e66581c18f86050ac64aac034825b2aa624744be894b130e263c2d2874911f24d0c4c543d7841600842b483a7050232e41e94193826a02244b7847725e20e6c01080d1278a1d64b03820b077200942b1819303ea58c412d810a826b2a0c044c96f011215c409a891d07ae081c2b682f3004a0b2c4a592f32932263c4c5877112d60e645c144618bce118a1ebc8db0ada14e41798025059615b42ad8669002608e4012933907ae0514b69445783fe01bcab244258e9a109209ac57112de04d40444425819211e42fc82b10b5a1e4a09ac13511f10f5e2b6855b0ad2158c91a413591b604d421289a72672118422b834b07ad115e009802508ae04fc48b806f067639bc17482ef1d6a1c347604461a5e62502212c13511b60f5cafa92f3122e0cfc03796cf127a59e449843d7a5e6248209ac8db01ba15b42ad84250d1e198c4c781352bea259a09ad33912ce1d1c0ff83e307ce367c09a806f12ae21444a941358caa0f8c1f28ced1db23b5c1eb897312fa118422e8134884b10944d3d5f51242269c486c2072931109646d9339084a01bc4a5442592960cec2b68025123a259c4c5834b084a06fc1cc8e6f059a0b64755457192de15c4486499f82a20ebc9d4945c921b065401080130186156c2b483e107ca5b3c2fa845291fb243441a88fc8ae314cc044c96f0112317222bc207073a4ca2044cd030a22081c2b6801b004215a42b192f3011218143b18ae725820a0436e96cb2c621c6c11a81eb1941022604492f31a061444103856d004a006c2ad85630026115c11a92c30cc2340222bc021294a156c2b492f30bea0224288856d07c20f94334857119fe06ec22b457183d6081c0128013168d0226683831f0c9e4bcc6818511004a00842b483e100260f8c1f389ef0ebe0d2c57381450ae20a04a52829b03de1cf427180912cee26cc4f4899f13ea02244f34d07a5e6081c960875f13dd340e10392f3293227bc2b6855b25e6081ca4c86610a2200940098d01828a33fe1f083e712f24d2c4c7851b1301335e4908d9f1269330e3a685ad27d532c679682db1e31328618888d0992b1d641cd93772655324e0f0949898bb00841f0801307ca030c2284ad182761964568452f89f20fe223bc3e507ce1b3c29740dd8c1e0f8c1f280dd08ed2efe0f481e303892ec690691d70962486a5cbc60308dd14460c3851097134f64b504b8787c60f9c0a8815316d12e0e91c935e96d3267c6cf89e6968f05140e2477b8d8a4d743a3865310ca1dea584c64709312bde27b8ca0855b2c941568a26929b45e416f91aa900f199cac547b1a2c60b8c7f145e59fa60bbc8dc45c785d6118a2d2c20b2585142eb68849e8143028421c42a98a161b720e8c23b049a3c3a086c20d2d2102be4ad894d0552253a014c10d00521d6c3d84029815e2f3405785a5021a00a4209805b2bba082c978870b2ae21cf457b8cb4815f04342d28753015e00a4209805b07c6512465a95712d0e162c37a870b0b8e4bc41e9808303ca00440e882788b8f00a4209810d00b602bca2495c101a2171c14f45a5815e201c2d28b092b81171e39e87330b8e33f498186b50b1617941a84b09805203446494ab38b161ad2403cbcd0b4b0434057802908260ecc3af85a5100d21361f184092a6e3272403d5dd2d32324c40392d48b4b016c014820b021a1d7c42685a507660da455945a58e7a16942068af781a64e7a559c029021a104c3af86b514e3162c2fa484d805204341d984130ebe201e33f86b50b161cb62fa83698b8e17243a1410d99c602bc086836915662e5c5598369015e04345dc8413109a2af44038bbb00521764396820d0a32150a403c413015e04344268369156601f45388069100e222e4458bcc900f2af44038bb912b60fdc1f1820b0eb2581c084966106ae52dc5c48af717612ace4268413297d2136209884d155b0244b594a7180b600f404180af01fe32542098a71297e2f32538c369015e0434530c09127ae2dea50fcab30556284a1b4c41325c602bc309888b015e04345c38a1f06b6184c057810d2cca104c1b48b8309d60cfc5df4a1f8c2602bc0869665170e00a4208841306460d645df84ed143e187cada915e943f455c8ba857d299212dc349917329d645e2445d5c10f8702442d745e5881216f63458d24815f596c05784cd8c0a5aca057c0af143d117e7ff82db1f4d0cce14893f72a1909e698a85730b9a1c6a091d5fd02762ab207cd3f9040a07d408480b5248902be040965b01a200a4209820d0a86113408440298822104c02d83e31a0e048c22f80af00fa00a419980af0102117c091841301f216a4969963104f21334095427988be02bc06883b9041a049a07cc45f015e034407c40298052009c2d4955304f2)) (q (ReplayFast.packedGroup 6 0x251c03789098ade15742b585652469241629494b0871b0854109838d072e237c4ab88d4920726341c6896891fb084473f42fd86c60bec17e92b291e75b0c1cf48ef8cda0c7246ec0c901f9235e28c8a8491330e244b4488592320e1c4b4487d891215bc0119327124e271447f89c72afe2722305c8e911c2235447688e311d6237c9c0852127a659c21c7c2031279067e1a0937a82fb2584a63873327162584a63821104260a640f287330a8e258435294c70422084c940829903ca1cf40cf821503d61ce41c087330bee152427293990a5213cc1c788ed11ba237c47388e302fa23921c7c38f0c16247c4918937125e05f44a1460b90fa26dc4cc89b1137626fc1d786790e92182a43ec97f131a25944ba817d8cf205f21c7c9e513fe26d449989fb13ee1b141c7874902ea07ec568483f868a5ac241ccf9905b2423a3e3c7a50ffa0efa3d0c6cf0e291a9e2b7855d0cd11a7e28f86ee88c7085423143e783220f9a330c2c1070117f6b5e955d1edd15c635386ad0e8515b62cd857d048216d22b4cf9310c23e522b1d0e90ab70bbc7c743c18e9648fc1e04511a46e42ea282c4bd094e474227ec4b9096e128c8ea41cd839a4102269cf49234a06647e443e7842a084c36d838087cb221451b43e384024da4ac140b38eb61ad2009c0b309f2004a1f0c7390e29077634081938eba13e435e413589f252e206ec6810635008632b833926c1004e01080b309e6004a012c4870037134c0e992ee8027006c06e81dd1316009400983e507ce04d432989c11402245441a8193140a0504ae88944826b006c06e856d0ab6198401283e100260f9c8e691fd096612ac4b792050a6a050200dc9f507ce0f940ee89b3106a27a429d801a81bb04d44bc401b832624c41f383e503ba26cc41a89e902ee1b144c5874712fa24841f083e3120a2e1c0fc80dd13aa13f44c8801b072a0d149fe966289fb0ec42fe40dd83f22e1c1f183e501ba11c44c880c50762254a09ac56d0ab619844c5869f026a064c27e85190ae2141425985290a22117448185630e9a1d1c4ce456383ba262c1f183e50ac627744fc88fd16a2235c42845638ada156c2b4856307c60f942438a0113b224d44848b5111ae0e5cb1e45118966009400983e302823f9a282c98b0a2204d41f185710ada156c33083e723d61a7c22e819309fa240c1f38025002605047fe803913161d1c1f191eb08ba38dc28c81dd0a521f1c36287a10a0a219445c86eb25d6202c41b847b0c3643ca3e3c939026623f23d0c74700060f8c1f281770d8a24b4479887d126a11bca5085f72a2d14461f185710ada156c33083e723d61a7c22e819303ba262c1f289c1128a20d450281770a2115c60c9898b0ca625141f383e503ba270441a8a0502ee04d426484b1004a004c288814112cd14464a2800307c60f9448189e3140203745a88471132e23bc06283b103f624542b887a089fb064c09a856d0ab6198401283e100260f9c27e8511095605049a54511804a004c1f39215098a05047fe44fd804a004c1f384c3096213240a08ff8826b1f1c29a87c70d3e15b42ad866107c20f8c1f283e70a2227bc8f0889923aa13f44ee81352d411f1e34f856d0ab619844c583e107c60f941f387c7107225044b58653128a296c28e91d1237a121c22e8a01107e278a4b5c3e107ce47848ea84fd1272148452d49418ada156c33081dd13160f844e089b90ca6146c8f048398ada156c33081dd13160f841f183e507ce20d441c89c1135e194c44c47c78ada156c330898b004a0f8400983e70f8e47543298945028224540998fda8f8f0f842b6855b0cc21f1c1f283e3113207744c58025002614a4481896b090e24e40a0894111f925ae1f0856d004a156c2b48563002624d40a08909128304cc7f1490387c60f941f384cf107e25044f1892d04da240a3e3c69f0ada156c33081dd1316009400983e307ca0f9c32984b5138220d45028487140220fc4f1814112d51a7e2b6855b0cc20f841f2869f13de471234fc56d0ab619841f383e513de47cc255869f0a6a009400983e507ce1f1c25884c902823fa23e3c56d0ab61984012801307ca0f9c8f984b302823fb234fc3e107ca0f9c8e091f1096247d21ebc671065a1a7a13dc7370e2907760108193131e262c4c389310ca615b42ad80210cc20d74490802507c2004c1f183e7028e0e341eb93451b3e0e8c49a88f3027209eca588529127105f63e381dd02f9263e010898e933b278c09a8a0a930f00844c3898e92a70f8c1f283e7287e20fc23789530bee4aca4c3c97907c20e3c4c586530ada156c010866107ce00940ca801302824d141ae83a693030d1410096b692fb262c1f183e712f900861f083e50a66008422847c7890e1f1a4bec66f0ce22da24b9d25b0f8925ae22e896a92df3fdc2588fd892d70f841f18fe709623f5a4b3c3e307ca0f9c7f48fef08ba3f92010c02100264e6c9e380c28eb31d64b0348d783f207fc46b49578732245a4a9c53d0a7627e247ec3e507ce23f24a5c5ad2d7925061f183e7133a367c4ec457187c60f9c0a981510ae121f61f183e70cde19c466b45fd8bfa21f249ec5f91399249654990949243139405941a183fa05dc0d046ef8d8a1d2c377491d8d020c5a48bc18506f123e617582e91ffd236e016858319a2085a1e7c75f079d090e11d82428f27) (q (ReplayFast.packedGroup 6 0x4cacb4967802652da4b1c01326292586009934e9197004c465495780264b9a4a9c0132551251600992ca9287004c92249418026491a013c013004d15ce00985729273004c03e8bc1021124de49b82151272090449ed08d05b6441249cc9370422085480682db204924de2b7855d0cce08e4008801904222d7c73f493585b24232499c52925f524c60be8285042a08442b28213062a58140f48737070105c60b884528a27144c376492d8e7218b234fc215042232b218bc203062d14161ca869e854312e428240af854202ba2e3c74f0b8d248e72c83d08cc3062433049218b0a2ad248fc2032d6d217e27a885e923b0264a2f4003800634ba484c0031afd240e0018dd291fb000c66f48ef8006388a474c0031c3d237e0018da2918b000c6da489980063582442c0031a151fd60018e268fe3000c70147ef8006385a3f0c0031c551f4e0018dee8e43000c70d46f380260a140be935881c70e2c07146c78a3e58f22f3c31f2d05171e1a287f089ff07e446241a78402069a1e8c5d112c50d8e10a8f7a864f0c9c37943618e9659c2196c38528cd01862d1806085eb07f43f04287a64659aa0b8c4590a6210e2004c32d050e05c400492f305e90bf60be82fd054e0aac4e542fd984a05f217dd0b1095642a217ac2f507a20bec0be83b1042a084410988d9130625b406385fb0556080c3a8937f20c640446b787fb06c20d8c3bc82fd0f6a052c4778964893f034c239432da7b205c218bc2a7078d0bd60b8800925e60854109800926a225a41c2896c82e305c448c42a182fa0a8415289ca82e305c446c8287a78e00220b8d2f9042a084c004935112d205c44b685c702ee14ec0be82a703f6031c1d883170ef2077c14387fb0fa61fd44b296a5077e4adc39082f511590c5e10a821102960c5c4b28315063e0efc40187a90fc225d218bc15111ed05c60b8800912fe17c436342fb80120854109935112d10a1e0be82a7018e0ec410a82110ef21fecb5283bf0e9e0c7c48e898882e305f44b682a70b8e07ec06380090eae085410993510762084414382f7093e05c44dd8a0313f605d4367852b0a7a1c5418b87790ff60bea18bc215042215bc2ae814b063a1a043334171842a084417b817d054e07ec063800904264d441d8856f00461d449bf87fb0bce4b4497b83170ef205c40ba89b70a564c9c0a4431782fa17ec10a821105ee0ec40a5831d0cda1ed418b8215042600249a8832c893f0854108828705ee05f44b682a70b8e07ec063800904264d441d8853b02ee260c2fd875126fe200c3fd81df02960c7433687b50d920cb64da815311f50beeb5283bf0e9e0c7c48e8a06850f05f44b682a70b8e07ec0638215042600249a883b10422226446f853b02ee0a1c4dd89a3140e1b243a7832d0ce25a94401948903be0bec808428782ee14ec27d817d054e07ec0638215042600249a883b10ade008c2fd875126fe200c3fd81df25a222b444287ef13320a1c17d87b5223213fc24f91168fdf05f415385fb26fe1fec96888ad25ee1fbc3a8853b018e00243ab83b10d924adc3da82fd134a19bc61b89a091bf0024299897f00121d5c2b7802315f6151c0f0814909e64c9a44cc52f0011221629980088d8f1d5c9f145e782fa0a9c6b745c7a5f2171c1c3896c8b8f0854109800926a24be444289ac88c7151c0f1831c862f0d8c1e842ff8a3e5172143c7fb25a2200c1d880c7040622b417f81de84371d2cb5288b511a9002600482150426118c4c6821b062e0e541bc81851231086e10d8463131a179c363856f0aba198c2e382868d8f0c7c108834d12ca23dc0a88393291608041e887ff05b21e6c9c782608bcf38c410d428782fa084410982868b8f0b6c1e84463801225b2143d0bb207a0a1c83b43d182fa0854108821320da420c1439026879f000c6e043c1904a544218bc89912d9086e10d800912da26344b48389042205f44a395ad2cd9086e18b895f079e26a410a821306f206144a1817d043600244e882a104220e448084317842a084c1bc818500120c5c1e08393124d0f061cb831782fa0f4418b821b128d0c5e1088215204e084c1bc818506f61b041f3800902fa56b44b6894712fe2464194851f05b60f02004c17d042a008c108821300220c5c0048947131a086c2318957123224241cb8131027e3dca231c17d00120c5c4a3821b042a08444b48903057e409a004c00907a30f3c4b2400992ca05f400485fb062e0ec410a821105ee251c4c688f712d225ec3a486c70a7a0f444c4866f10f622ac2d683472d790f4610a8211123d002600493fb13050f3e10a821104260dec1bc873720e50c5e004820b042a084c18b94a707a61cbc1bd838d92ca26344c4877112d1002600488fd062e2592004c0090ade08542ae9231079e198a004c8fd069e15742b78663042a008c10980110012171c09f89571205002647e898d069e15742b7866307a205f400482ab042a084c1c6895708c6195485d4463842a512c4de438d842a008c008813f0bce118a004c2150046084c008838d11d6002432a88df08c6255c09f43d187a223a40be80c7042a084c1e8890f140e07fc3b889bb07ce255c1bc8a03127605c429d851f072e267a1e8c02300224fb409f84630caa262218bc21504220d2418b83150e62078c1e848fd803200444a3808311f9247e1a5891c922b) (ReplayFast.packedGroup 6 0x74140487d823a559a41fc0bf1d291fb601f813e8f5b157c9d0478789a24a9a3c1c5cd0e1617d2364c67906420afca4483c28c3b0ed43ab86d10b41009646087f9117e215c01245bd85de4bfa2b2c5eb0bde15ca1f3c5ed0be625ea1cec00d25490e3601e940e85ff16f4b2d945084b3538c12c897283ef220c3e241598f5a056426e401983ee5ad400c42fd85de3e72077c7831a39007e0bb82fe803323642b2801f05fa26940778019069238c200cc019042200444ae80831cfd03be2b282fd0422085400f89a505ee27f448881ff01de00241c189cf0b7227b217ec0ef0aca0f9c10a821105fa0e741c682f706a90e361c6823901de0f9c00482150046084c008861d0d921e1c41f46c98c3a0f9c07782fd073a0c7c004838300d21b244e589fb0e9e1a9a364c74d03fe1b244e3885113891b260048383077e1ffc3cd800907061a9c36484ed13c91b260b5813913c91a9e27593be8c3b0f9c07782fd073a0c7c0be81f700120e0c1d882150426243c47f89070bf61d3410183bf0a7a19bc3fd87b5287e242c36286c9122625d447d439d8fda0ce419f88fe871b0bf4077856507ce0d6c1c6833f0fd90bf600f80ef05f90e3600c82110022020c73f88f485fb0f9c00c801112ca23dc19f87ed0692020c48a883e81df1a9c0be401f82fa1a9c2b282f307ce0bf4471838d0aca0f9c10a8023003e004409f958901de030c43e40ef8046004409f80ef073a23c449d893f02a21874338882f125d0e764c688f6871b00241ce83990719238e10a88e1a10e235616d90e885fb0bcc2b283e705fa2b841aa87ec90fb085465845658aca21f2469c75d271521f6004875d271614bc1d447878f0e0514144478780da0b6c177858720be3e0c09f81bb032a3c643c38216907f0854305456587ce002410a8023003200442b28083107e0e7409f89151c1920fe00c80110aca020c1088e7f0aca0f9c0be895b12be0aac47a8023002225440a2865902723e6a3f6c2150ef7429c16d90808d4f0aac4c14565869e38c21f3c56f0aba199c2b7855d0a5e19a21ebc75d08e607943f641f78d4e07dc46c83d70aca0f9a305d42f1d2d15969ec856503f625c22b2d3d90ec215bc011855d002204fc2b294b10a8e150449389c503c213e4279866710fa4c9ca21814913a115969ec8023002204fc2b782150032157400f856b0aca14cc29486690872269c3bd860b107e11747d0840d09e64b8c47f89c52a92273a41fc92b13c2276c4e989df027614da3bdc77b13e219544f6477b8cb2195c506460b842a3fb416c913287cf272ca5892e30a6a14cc29484f913d624ec5048a03140e048c0fd853687af23640fb817d04060a9c1eb83e7127600241c189eb0276182c29985291412280c3a586590d8d182e4f5801100460f9c0a3893b00120e0c2b7855d121e16e44fd84f307f22824334944287cf00241c182090a6a150c4f5890f09e616e44fd43d7a7b2084c10a83bb00120ea44ba839e8437052421c41f78d4e184c1eb821b11da14cc1fc93990a5e234ca5884e509e607dc47588e305fa238441f88e48437184c00483830ef60bf447088e307ce23ac3ae84f9111a150446988d50436146429481331006239c3d481a087cf1a3c3bd88e10c260bf432983e711aa14d4469959904020d1427684f32d6223921f3c8e10c260bf43a486df00120e0c0ca88b50c161ff41f388a1291a239a3bdc009070652c497185190a6a14a427c84f311c6235447388eb0ef623921ebc17d00120e0c155847912d227843a483d7138652c497185350a5213e44e9892b13b6277c48081330ca607ec36343d780120e0c10196a50ffe200c45587a912020f5c27289a113be1d744cd49a189da274a1ebc96913c200241c183d713be1d7427c899ba71615044e9892b0a3214a409981a113b50f5e4e98345042a0844b58865313ae0f5c17b899a92d314cc1fc93990a5e2404a5884e509e607dc4ef89d3138620fc4eb46a792d21a9a4b8c1ff11e125a64b4800912e20e7448c497192e205f446c80c713420aac4b485fb00120e0c9cd89270ea25a9c9d896a50bb2029c401883326ea108c299845492d325a446c496d89d619bc19f964892d325b44b48195074e00224b6c9a112d2268c9c8896c934707ec0be82ab032a00241c183bb0ea25a941d289710a662a124c6c215026225fe7cd82db1f0525a64b48215042626344bad6c303c24e624b4c9a10e920d74004838311b207ec4b481770d8a2b444ba496992d20f9c4bf49a19306268410a89a3135212244d5d08705b23e3a4d4c761001205f446c8091054e18ac939896c934726844d149a78ec2515431649a38ade157433482150912562a353c6a7042a008c00881452b1526869ec89828da71b4c24b8c4e8a6314c405c843508a1267e0319592933b261c0e149998146175c13f47ab8f56260206dc0db004d1eb626d94510d060b2a1ffc7ad07fd265e0338026906b52ec221883493231cf439986b68b7304e419b84e902a641241df45b7808e536a2a5c5b90a9616da2d0c5a12cdd263e19c94752999004e0098c9884f3004c13c40f9802603e24c5c01319f5228e00988a29077004c41d46a380261a8a0c5c0130315012e009804a9313004cb55498780264fe24bec0132d5925ee00996be92f3004cb6d41ad802606b24b7c01324d50876009821c92d7)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x24430980e112d61b6c1d3938d0a62259c45186d30512342a47bc01111ee4f6448c813f1319304611c8d2b07760d6404487611821300e5618c03178d34d61d490928f9b1d6c9b387cc9a571d6c1dd82392dae1f341a8847698231f3423b4ac586820ca45624bf3acb6106a187c153061d2b1e6958c0890b31d5440285f10e721c5a187c8590f3a52842438bf32b422c940fc830e87132b5c1c48ac6981f2cac1ca8c10980b34d41008d3d078e1ffc3cd816d02a6303c5958c111806301269ec74f0e96307269cc153282934d656b8395154134ce1c98391166534c66988251049e3b2a698d15104a63ad2697c4c9096a463a695cbf715aa2cc43ea8c1c9a531394a5f48f391e60ea2391cb7116fa2ac41a28b7116fa2ac45bb872316e92db65b88ab106562db2693c219046234960f6932e982b2fdc5988c0905ea30522dcc2010b711b6e36d8d3f0935254683190af202242ac04990ac845f08bc1608026926f24dc4a84d1f85de4412369c4410da65aa268dc75b17b21af2628ce1d259e4b7462849d3a57a274a3e3c7c7292d2e6e5de8ac117362eb45da83450e45282e3b183572c0d1a1e2bd94ed07d50cd619d8335067a2bc224bc6871415062e013818b092e052268cc6052c5d220678d90a3212a11dc440900e9a2f3e3c689c2e3213508f680c823d2135344686682db2109340e80b90151a064022686c8bd1d39342e7c68f8b1a063df2683d6c92b6d272e01d859b0482272a3bec589047e1df2681c45d08fe360ca884d0184164d92049c5c501261174a9d951e85ff1a2c17f92b52c890dd61db815f06ea49d267fd0b704a63a6a1dec3bd0c511f3e3e78106939318a41a696d7139133ee85d82ef1f0d33b64b4909282f317140bc4cdf8af615dc8654cd985c60b947fb486b8d0a0c621c6c03d254a21ac1c64cd78a524e9a668c52927a932e6342831c995b081ca624ca18ae64eb44b34495ab4e1254a594a0580f24eba36ac3810daa281264cd6c50cc505866a3816113c11b6e36d965c8a63007420a86b109ee14c424d896a871b00f4b1b838c98bb17cc2f68684984b082c1d980ff035a02dc05f8c2503e928e62b5855d0be90f4651c832514250586a3983d1002a0582628c99f081914de0988536989f0d3c1334c37886211ca616c44b156924b6397892c984b257c1d34bc18692099a5c4d6c50cce155434649fb89ae050c4fd4b8784c253fc20d4b83a65e4152383d52505951bfe37f870696d353f40f2964b0abe41525afc6850e8508d61d082c3127501761dc829b0e36017411a4b51ad3230b4b6a409f8792027a5a3c61f01e6290a55acab508352b9e0f79640959f0d4467e49ed93da3efa55ac42109ee4c0a11ad32f046905669568158956713144854a83921613249a54a5b8e6e2acc528c5c90daa15ca51bd3ef0d0e15ca508d12705b23f82506c5670501282e20485aa941350ec99f4a0793162642502c6d90ae5280e0758074940314249ea49ff896613247b549fd9df63c1c2588efe8e0f1c1c3a149fba3ee04aa4fcd48127a927de4fb84c5098e458a4fbd15d0992461a344c4c31f751a1634486850ae527d60c5851493e3517c4f049ef89da2ff24f6c2d9221d27ae36889e093d31aa43578742813b027414d49e78b9a15ca0b0c01d02c105ae276813902d5279616d8f3093c728ac53d957f14f1048eafe81231599278635586b30e85277e30e969893bb25ec35b49db9e9203c40758ec693b3255c2fa49d7846a261c4a181f493ab1cdc39786b6906b02642eb931f106a10e24e9c16103e927468aa82ef1f5d26c64d891aa939f09341258eca92af25ec4ab49cd8e025b124e5c57b1c492726a7f87ce938f082c08449c5861253fa4e1cf471e8a11747a449c1890250c24dfc11d004d26f62f780128dd31b8c37490ba93770154ac649b98b1e2b3a459c8b3027204ec50848b3943a04c45164705928a1c42250c01709411a8e382969883e7079c0f981088a1f1a8c28745bb9a9a3bbc459455198ce0cac628428985de0a222a6c9b70a9a26e2246c5510b76123427d8438936f03c40199003136d26e6078808d19b226de0198dca885310a42a68216936b170478249b3a13608ec81949b185de3f224d7c2ef236926b632282ca9353174c21c49a78d4614524d2cf9305b2422a4d1c2e905d63e6a22fc45f05de0b648a049a193420b8c1688fa493433edc16c910a933725a44bad09312e30ba47c2496985be0b448414965821256c4095896692bf062401346b98d7219ec165493f8eda152a138c02b04e10ef622283bc927756a41bd492f80de07fc1a093bd123d063613a818d27be1c6a495c58d04f12406480824b049a3bc2493c36b24f12456094864b1b41244e22e847a919f015c03c8055119d0dd61ba81f4922306a40fa4517999618fc28b490f8b36316a317c03f0c5d242e485890f1ffa130c7ed490f895612b47f1490b9fba4002187c4ed2769027e1d98311061e027c3ed46a18b5a0d1c350490783fa0cdc8f64901a20a094c75448cd8cfe4ba23e3c31f049e2334af642f583fa0e443e382f491ff1c2c1d448fb84221bd438085ed265e15ca421c75d09ea210a321c5610c860c749d593a091e358441f548ed8f721db4a9e48eb8ac2199a473c2f30f31239611f82168f07162c3c148e38f82369246cc4a52b69230608e92ba917f) (ReplayFast.packedGroup 6 0x2fd460c8ad30fee3032500c453140211625c5ccd708b12b1e255920e95072adc5c5832b172129367b890130966406a4e9d0951f0a12cc84e40af8d4a02ba1ebc75d00b633f435e8541196a11041eb44bd985212f486284c321e912f625e84b9218d21864308569098244024c6c5590be925462398cb48bcf179ca5490a30d26429a49ac10508a122064b1829e80633c7c0188f888fef1d3c35347b3a302459c2cc87b2853b534402c94cf01a20a72318d6730b8b16b4546847919191246868902121ca41a404990d887ff003c99943a5acb616a4143436786ce0ba416a8fa886cf446c16c8fd0861f24d47cb42ffa2620b647f54051949a06aca08401381120e74314892d17b20bfc3148051087a11045ec892d0bd617bc044839d00320c3c3ad80130c5a180cb5483670c061d6c044801900b6104c2df86b5092221340f4851286cf13e420b430f8c52014422094b118224a04187862900a210f430989c906b62202028cbd9125a18a4044839d00a20bfe1b3947280a318a40288415019f111cb72405198224a0418786290bde022400c80cf002618c417f841700a200ec2c483ed10122054a8d83a51f1e3e347be8f7101263e2a1d2c2e305de05e43588ab285ff338c067808900321d6c31686290bde004c3188c1125020c3c2f882ff159e104c028835108ee2a4a17fc0890032004c3ad862d25020c3ca5683a105fe2fac4a8430f811202449eb9522819f304494086290be2022430980cf061e4f5c04883570cca2204172832c80a3432485e90bf20264194860857d07b6166422e80510b8a0ffa187d52306b22a0a067cc11250218a42f885ef0112006430980cf0ec64f5c0258091295a0bfc33293d9065a0e9c175895085ff180c300805b08260bfc98140cf98224a0431485f10bde022400c80692a462634b5993d912c252b43fb83a503c6056c0af9311260627242728951158e3bac06789d3180a0c3c3378bf911622ff24c6c60308de11cc20281ef0fee1592495cf8512ea0dac4c648cf8d4a24aa00ac015119d23ee2f988fa8d4f0d14353402189ce0082012c51b004909e63528278985b080462c4b6983f230b20b5c33f02d50a461488b688c87192c32148cb8b0633a23e5c0350f9508f635288ca831b192411e40d581aa06322b2cd030ac9342e23c93749a07022400c46a58d4a0062680c07f00f6020400c802699430864692484d909a01da07dc47901f52b461cb8ad08fb70ecc3ed4c5989ce5ac2616c1532d810ad601982b498233464b594c0f93920d6c5f8cf8505de429a581d2612cb52ace86e91bf2a2241aa541c323110129363f6811b282102ee17780bb1f2d28de4598a45142657a452347dd866a1f72505c34714fd05e678d9095212e426c8309099011605e24fdc2e905d63f024e9cc0f17e1272619a9656937b3e2416c908493673e144c6c2d92101252686682ef1f1123de66c94c28da71904369453783f214da435c31910fe250a431c86b04220c523f4c4af156647523eecbab17260d1455c47d1849a3ef23e6c24d22e91ece8b891811e76316c84f46db92c25b622d8c74710c514c619f8c70877b0ce419b8b02871300a420b432da20a40944e590cc851b0cb462c413da6962a0c9aa890a819758fc56a833717ed02269e180cb0572022431485d916fe3b7c5be80cb0fba2dc455882011a5204f2144ca370e85032e065821903da0a243b1820b051a096c5e093671a9224b45c1428d84161d8c0659367043207b49b2892d265d0a2606582110512096c0838d49051a48ec1aa8227279e0ef4ace8531016e02f4210933f13f6009a146c0cb04b62724083428981960d6c3ad96d70c5a596cb178530846b04b414440cf87122b22065d3c3046a09840448ab1046a033c1468b1302622dfc08391f70c522f6418e80cb06b62df4a4893fb27ae195494d80911f35032e067834b01950a3611a9482819f08d413083510416033a134cd33149a2fe2067c10b019e4e8c314810706ae1d6c616862c846b18a42f886db046a0204134426b840204f61c9813c84d302245588b7d16fe0d6c32a93fb27ae0244a6093d90cca5074aef8f9a846b18a41a5834d0be2032e044935716d61d6c316860316e6032c04885f7156225244a38b710d1e18a4496861316fe522c1c987fb25a20a3492b8269137a18c411a94ad216e2dbc2be859b04d616c2393c7b3058d1b6e0408edf06ad1b4e31f812a847b0dbc16441099366092411e4089a786022205dc2411ee10226b5980bb0112181430082391a0239fa044d6b30c0a02ec8fb8edf011208e4084965b0a61042639e82390fe502eeb5986050bfe1ce439e8edf011208e4b17807900fa530410684772836305c084831d019a592c1ad821527f6009c3308727074d02d605a80bb004d090e12195ce8a63567420d436386de561a0b0d23321260b8c7c34089955a08e40b08a0b02c2304411c8ac917a60d645fb847704322e3ca4a92af0fd22fb43e8931701122f0a0b0c75b0c5a08e43e68477125a18a49ab8d291ad24fec1058a05203a59cc73f84f702c217c404886b106c6008c47b4363882a104c03e84f70d6235a410593fb0c06024430085ff0e8257842b2853106c60e9c9d68ca106da274a1b1d2ad26ae184c070938d019a259c1b186d3250659fc68145318c021594af0841300fa13dc35893fb0c06)) (q (ReplayFast.packedGroup 6 0xa40e895b1182e01f410589c72b0a033409494b125f21d94a0e8933135210e42e787430ace15ac1868dc312c90746028802900260744a4095dc83a30e740288357020a0ecc05d801325c652c497c8765082a33446a88529088226a421c85cf0b22159c3a195dd062208f2028c105045e01440bcc0d3138d01460bc8413045e10541ab81050176004c1ff805129624be4a0181d11aa24a0c6038c0916da347a028c3ff076600fc3f68083040e015402884750e664d7a117c179082610541ab8105076602eca5892f90eca083ca018d51283a08bc60b807d138e0334220852919ae26a42e785670ad61d0c24c830d12c908be08294b125f250741ab80bb00260ffc0e89283045e2e7451f8479175108be11a8d1f061218c41968caf0a66532a094c9c7019a4bd460b868b09c604a46028211092104a6249812908721eb417b4179a5c604161ad8edf06b613e41ad8351020a02ec1ce8179076e34fc3ae854107f2193c28c843b082e11a44f486c116e22ac43f28b7e82f313e43ae85410a5205e2082c10506b63b7c117431981224de45e6422f802657020bcc9a90b9e5b62082c35b017613e43ae854108760d6c27c83511a7e1d742a080bb021a0ffc58692712d22078c1ce8019111a546c34083b70026105c02d817908d210144f496c50ba61bdc28681050dba08bc18483631a5108be18e89a52cb60a1c1b98c2904d248ba0e8c509093500c60188039006a3bca0bcc4170b2a553428685a082d7185c87c40f5849226ea05dc16b02f208bc97a80f5082a004c05d84f929624be477684530a6607448268c8a83a314cc1eb416b82f20c6407a8415002605e405d84e500d2074427c94b125f23bb41c184530a6617645c0816b0c3e2a4c8f2416b957a2eec5dc8ba92be605aa0e8c22f02f203d420a845308a2074438792f083a303d420a801302f202ec11792f508a65a649d081d0845f03d420a822f1a2a004c22984512a3634cc66c4d15845e03d420a80bb137608bc07a841502f202ec27c94b12a364be46a883572b160c2482694b10a66322e5c08b62982b04e4b0f4b639526473251bc6b10696562c99885611b4108be0bc831902f20f5407a841508a603d420a81790176139403485d909f252c4a8d92f91dda1c3c1c183570a6a08bc5c08a3701e22a4c7b0422f83a20c24126958883a308bc07881d0959f0b8ca8d8f8e95670b8c1728f9a817705e405d8319863e0f5205dc0f5082a02ec8728f252182435c84d857b006a0fb404688130f160c6407a841521823c9401a90e50af626ae1f688092496104c86789ab06ae1ac4a8d856293570bcc23e90192ce6167a23ed34d061226aa1d1c2d9210d02ee07a841508a602ec0bc89c7019a4bd407080f5082a104c27c94b125f253aca0e94732c5a252401d83ed1012202c40a8837156611f41d1845d05de3e2a2e2d41d08a10e8e1778f8c817703d420a845302f203d405d94b12a3613e407a841529d62a4c4a440bb87460ffc1ce80f50026546c20a8451082613cc294853329d6126c94180bb1a3e17146578c8b299646fa4e9c11d246126ee8ab808722e905e600981791a0e57024c6c56d114b15f46e8422f96c6229411781d091ef0b8c7c7417981ea10540bc44278b1634aa1ebd699274105e60bc83a389f203d2191c2e9212507ce2b3898c817711bca4094732c5e02ea0bcc35b1392425478d90990076023469688130f1607cc0bc831981c202b20bcc35b1392425484d90a31a5a202c41b8809102a1da478d9099011a35b407a83ff0826425c0bc845d2a3e109c80784fb269a2e64237875708f6142c4e985c5173907ce4e4835b03e6038484a8f1b213208be01d808d284234b20f9c0f507fe0d6c279951b0cca1144294853509364a0c3ee83a912e903d61eb956f25c6034407a8013179903d647b83d7021a4b8c1ad94ab0eae1cc4ab780d1019a56c40f9820d257a583c60b80131376104402080f5045e11dc18d8323196908be10894cf045e0c6207ac35b0746272407a49bb88a623de00983d72c1e043437892e306b635042f3852913923052248c21505ed0f5e009839d07fe0f5c2488041131112461c483d78032004c1eb8041010601644dd92e32a361244b48875d03ce34fc2c783f90aae19a44bd86412d8a590c5674491a5c60d6c23b83f90cca179c5228bb9174611e447b40bb8922090405d902487af114c20b92e300b6020c01f83351a965a443ae81e30a823454384885f07ae1aa41a88d370ac219046cd8b030639352ea758450866b34fcb01835b0bce2fc419a8baa9a8334946c68cce9a7f51543ae86bb18225b641a84d3d86762b32699c58b0e1234ae2ab85f49a5309a4b3646c782621b1a68fcd1f1f2d34963848cce92ff43047c78a9305c60b64b39909b25a6421a11ac23512fd27763a989dc96bf0edc5af4197a34a3d8c0cb8ff09a331ddc5fe46a78ea21a9a5b6c5ad16e918de0f9845908a618dc3a1850d08712b165628b6c971b015c02c80dd08ee2e32683d56f01a22f32681d0a51e36425484d90a30b02185c68340f5a14a426c85180f52125338e21d86f0996b429478d909b214656e484b498981222624aee4bd388b255bc0668cd69593429484d861721452b165628bd3065e2b2207ac61701e9316616d908698532b4c60684e9180d304639b872f0d6930164b389c697fb) (q (ReplayFast.packedGroup 6 0x6b616b9080802b272401483571ada004c01e8083071a00544ba40f99f1e0ba48574029802600f424880f9064601e40d68013064603fc08080790112024401483b7007a01a44e48bcd111602bc9bc89392b3e08b44eb833502ae07d419981892cbe3462191c3b709c60dca07cc491002600f423e807901f206b6b038759079a1cc443f8c2481f3004c07f83b7007a01a407c8211001224c423b838306ea0e7a07cc013139203fc08083b7007a03e43178f8506460edc00980ff020200f407c839f016e06b49fb8026898b1c2c196447d8922004c1db803d01060e3423e8015139225d2248c3b706b613142718089092205f44a382a51305138e009803d073a0ffc1c680e527da2622262c35b076e004c23e8079020203fc26292590c5e06ec00480b4898b0d6c23e84910aba08542b78235278e198a248c35b25f20d6c23e8079002600f49e38c2488fb004c1db838d25f1114e4a084df0826138a21cc45b213603fc080803d04222e3c14e8027212e049c22e883521310fee30b90a487af49c42098d9e86eb0224add80f912ba256c47a89550d4e253a1b9c013007a020c02c80552b82499ca91413d827a242c26387e886c71d743ab8664867f1d74395433586ea2a9216ecfbd05b2443215ac58b06d21bd42fa42458afa54b20e8cc5d0dea02443a141798c32476a0b8cf8909563e42094cf8b05de4352084cf85214e0b7484040f585d2021205dc7cb20c1021616c908280b74a7c3634051ab6a42a2009c013082a004c0288ce30175014602883630025014602884150025014600980bb08760144792805b21ce1bc420890e50afa433c2cc80410106105402c90e1203259ccb4487b70f72492c3b6859f048a16d417987992135016e009843d0175004e07a808500b6014400989bb2d5e0924066cb7d067e2ac2009c37300b6004c0668cf316f503361b9808501ea4bd402d89c7019a05e4028904d299e4e842d283090aaa157c2b081710286201a07ac05b00520dcc04283bb00a2004c0e89633137603d40848a9302523d6467882850569074602d8373010a014400981d1239233c4b3a41d195264134014841707fe559c1ff81d106690e261718fd886e7021405d844129610cd651b835683a32a4c826824d061229f202dc1d100b6021497a80e100a202ec86090e70b023c9401a83ed10261e2c79295211332419a0e8c08500b605e44e380cd017624ccb54405b80a2016c567909a80b701448608f25006a16244d58051082e016c041803f12fd02c61248a92810b02c40428051005209244e4868f02132a4c8e491bb1eb215f40e840b1810a01444dd835b06a21a3c05886b10052014408491c923763d642be824d03a316645ac4109952659cc12687d706120b6c89d40b187120216058808481bb2a4c86040b180a2430487282511525021602880b1182e426c1a895b1218235f40429585040a2a4cb398309210e0b640a18f8e810b014484d835106b602c486080bb01ba042434080e11e4a430401a8d2d1526204cb39878b061202b4a909087010a419c46a85d71732280435785530c6d037602890c101760374084c6b121d2439434784131a5a433c40585990eda4c64b39830918b103762e590e5182e1a7c34790c11a5a202c3b6856d20320c2484388d50b16105c426933e816302c4028831f21822a4c47b934d021102c6028909b06b60d4402890e50d1e01448608f25006a15ec1f6880b0eda15b423e901880a3014419a81d101ba02c41b1c04100260e741ff8988866b03740288013066a0f54683433581ba02c4020841100a202ec0098083082a01643d98691087a490c52180f108763cf4a8d8ba909763bda0e8c3d51dbe272206ec0dd016202ec20a8ce281bb02c4020841100a202ec041805908ee10f465a83d50162014420880410106016423b805500ae105400989c9171a33f406e8475150611e41e84129867e0cf450f8abc816301441ea81290162004c683412981624df40e8812909f22722094c0b101c2014405d90950b1200ec1f68809102621043c583351a064f5427d80a3042642540948441007e428403c80271146047484e8d3b21010cd61b98f1a825324ac98f40b183a20144209836308b6004c094948109f2004c03489c9212a3c6c8519097006a15ec2cc83ed1012204c3b4878b10ee0feca4d8007099e403c9a693a11f0a0cd42b083d70162424a1ebd30117e10d8e00995c103a213e402889c9212a3c6c01a90a30af60fb44078873073a074405d801300d213cca8d83351f0a5aa422084fb214213146c941d1a5c607449be838903a23b7c0e880e100a202ec4e4909f212a3c6c01a8363214a4bac409878b212a3c6c01a80e12a4241842eb8bd286c73c6c01a85891a5a204c407878b10e60d8c1b9d52120c10d8e9ea844109f6428425b88f10a4a1b7c0ca819d1a6908be54989bc83a30744009822f02520ffc02880bb00d2105c02d84690806020c01f833526165a443ae81e72db226b44d98ae505a248b219ac9c9214642947c2861705d22ff20e8c0bb00a208bc22080130252105c02d8083007e0742117c39d00a202ec20b805b0052020c01f822f08b20fe466b855706690cb65598bf0845f11040e8c54107f21d744e4866517e104a6014948107c9041603e866880a30414aec805080fb2074b624051820a0ecc05d835700a2) (ReplayFast.packedGroup 6 0x14ac3d04295852a592a4a6c2212b7515162a289fb13a111de23b82e51299275e5f98e808d2f442434b9226938f004c3e3447788ee253234bc6970d3248224ddca5106fd26b620a82668a8b0b8c16f82e51fa90d0e398854486630d0c1988a6e91f323e44d6429d853a2ecc2748abe853b139c14e49b191660bbc767469188de11c43998690935f3d3c0768ec8935b26bc7e649899312131c2568fee90c338344189589168e562a2b4c8610ad243ec26390f4824b06340928b82898348ec11a44a9895213048d749ab89d619bc0a9955f09a9134e1778f708337066c26949a9931247ec25a8ff0933743b47ca84b5220126267fb91fd095e4812487c1ed1aea1e1c6c04085810a3e1a351cda10ac236aa1bbd2830d463ddc4878376930700fcab394db023a19321b7c30d06de1d0a4bfd5b5219125d6ada90c681af084c9ea802701ae30da4b8ca93219125967ef82d92249257e0f2854881030204009495d8eae4dba4adccc108f2328a463c0f3118d255676a82db1d59253e812823f1d511a460f285468aaf155c555467d8d2219f20cdc19b033a3bf2393cee909623b8a14bd527141e0a5c393494787660d2482a8260906320c411a49418de60a6249cd2d5053d24ce29a81c89263050c664492ba186433425690c682d705ac20d491dad2a242e257969a91eb09841a694fe91e30c24a9348d580fa199a464c4d70939230e5498d10917f2a4c866423d874a08f2451c4d7267d08f611e8561050d222e1ad887f8442098243bc261069a41521b6c26106b507a60f4836d0639216676e90e504a63a7a426ca93218d20d687e82531d45202eaa281451286047418e47e98fd20bac778823f20b51fa6175825304823a3a146caf916920a32308c4690835036e308874281af035c06d472b8e562a4c3f443e18e660f8213dc73104f51bee6298c550cf232ea144c28909bd1b7636e91148c8f0ba41758fe28c23328430842a98df6191c15448079936410a3f6c9450e291fa688982db232d1926a29866b0c9252123e5c2c908c11f0e3678b088f6716242c3857d23c91b1e23c8c6889fb230c7b742a1854213f43d984c30d8d1ece27e8ac723b90a865d882a123c2129490a47ad83924c84a74479988a211a4376472b85aa0bac37bca932251155e2ab8b648dbb0bac98e42898e6e1cf439f82888d8f12b48e7437586ea26c22eacb8f082d173e2e785e286ef485c8e98ffb09623f7a167c5d506ee22fc16746a784c60172351c9fd13fe3d6c7b0469f8b86170483a469193b603c40798e5e8cfb3c7485780ed1d35198e00795f684cb0994271c4f90841099613286630cfa138a344ca2d1512147c547467d8ec218a4226854101124f649e084f3083619ee2df96b2898b14cc42c40cf819e1312331c3d5139118deae98b708c632a841958b208c5f42ec85c86e32169138e74082650112138c51a45d7985e51c451545d393ee3ec43448fc08b9f49f41f645a58da20e7a2cac8a70d35164676082ef1cdd157e5d28ab909d62eaa286d6d10931033e06783411415033e50d8343144101e6946821680bb01e42ec80cf0eba3b7c2b580190842163419f8cfd26161af44bd85cd0a1a0f543e3805d2b822dc45bd8a3516d617ec5628203261a227a286cd1b019f0f544e4842100f2033c2af850d020d157e3e383d500f2570451a909b08964c3203cc7c700f21d744668b7707aa18a476f95c1067e2b14558909f09d22dd203cc4210abe01e4083455f8c520f54ae087c707aa27242af456da5ca2f322b5c44d2a65157e314909f2146429484d86171772336c55e455d8eae1c3c2a0455789d62d822a9c7612539143610685430892108221cc439221514266328a4489f713ec72e437da4660df417290ba89f7094c79f44e3a61a3ce484d431b8d0a0c6a262ca13148a0d1451d44918b36544a212c06f03fe1092244cb03267d11fe100957a88fb0b440a2811d226d11de175914e87f719f41fd443985b645e219dc21d093d0336066833b067a2b521fdc67b0ac90df6919909286f70dec1be827512bd0e368d9838d23610f3678182d91e650e3630b91a286eb0bac976437388f2237219acf2f05b63d82199d1e706470b6c89342d785ae0c8c27384eb15990c8e57884e918e10b5e63c8aeb09da31aa14ec4ed15750a0627b807681273dfc7b98fc501263f1a0dccc0b17de0e5459441b7a32e0bbc7e141af8e021bd45af41898c1e4c0a0b5d261267d049e0dc81af03e904861fd90a2820311242a340ff801206ec244401581121f0c5e64013802a3b7c00940b78c2e3e62057c1b724ed004e009839d002a234c0724029a1c205ac87b401580260054014841500f311243784029805201e41ab83d480f300540448079015e272400980ff020200a41ab803d11162f3404894d1053a4cc449c959f0aaa157c2b085a7024e04841408453031202dc995960c816f222c9988069070624745fe88c90d46597a03cc9c90026005401483571ada03fc0808079007a02dc84982d70c5e25c216bc0091ada261c05a81f5023204844cd40b780520d5c4e48013002a426c84a90a31ada03fc0808079016e02fc31783a905ae403c4e58617065a1c2c85242d780264254696880b106e35b407f81010c5e426c85180e1087213141fd847e802b00a41ab801507660e74009838d2636039200ac3730029)))) (q (q (ReplayFast.packedGroup 6 0x96c04882ab075259641d08e95271610ac14d873115cd0aae048969903e6096c1d9834929621d94346941d0a5211342208743093211bc0c6958b06ee0f82151c5f10cca017c09f96b30c0202444968bd90c26096c2b28983129227444e58d1e82af127499381572755018e3ad806285270c74113428793a2571468f416b8bde15944b082aa827f017c09f816b03d3108427b841b069a098447a9501054601940c489ea82d704fc02f834f03d20e841da842109ee106c1a6826111ea05ac143933f08620a4c4f841e980be04fc20d842109ee1aac35986b1069a08e413088f5050e54040328189059e1caa0e8c5670c7e0bdc14481e3250904fe21081e9027e333c380870b1a4a162c00c939b2962151c333946b028659640f081e70c7e0744995846d2d2a0bec48584c185aa3e0a236cbe5010907a609f805f03d21bb418ec55d25c6583c1d441e9827e017c279822703d2596418e939b0eae1c3c2a381e5028610ac2608260885702442158e94863b04fc02f84f3044e07a41d4938b0e5e082429a96992cb20e841d48185076e106c4cf840d28fa0c74a39926d12750c76110944883d352c438781e8861739ac1778ea88547106c5048b8683d35a640f983490d1a0984143841b170e05ac14987db08624cfa0d5c0911d2a0ee43a1416b970e05ac13041878a3e32920adc3a10f9504fe02f82610836108403289868187006401385510185017e00984e300bd049e26184ab21e502be0d5813e80bf02bc02f870b25f20d6a02fc05f199e02be009805f015e089c939835a815f1084279805f044e0d6c1e48357015e1cf420d81f32d32049c0c3831d02b6062496288612bf217120c3c74106164dc4a16899f08da4c0a093d63112460e92057c05f044e0d6c1e483cb06ae106c1fb969908420c7c0578e7f09e6151c28c852913562e0434240af883613ccb2d83a525aa027a02fc01900be162c057860512c21904009841b2cb60d5c39e82f7063a056c2df40af80be2014332405f8be2017a050cb1f05462c4a031c5bf0c59017e009841b08420d6c1d9876303d2081c5078bd9125a4f5c1b486030c0a0244b2d8e7f00be16fc26b8b7525065074afc81ab2a8a144a02fc06300be267c09380af030e02842284a0f86b64fb40f4468595621a145be49ab97022b045de8bad176a2f745db468596ee1d1c4d541e986b652c41ad83b306ae108420d80190bd617bc220868509e6122410792f9074e07a44cf8986941758e46034a01ab022a9a3e6c4bf1f1d10165718ae8850f1014143841a8abf480c1729170853b0a742af4249940209243e64a01a1ca094484d486190c208d24f3cee11ece03ac87449d3994208da4dfc40f08e100c601890b70b364042018c031216e507c85441ada12606b47c249b18a3628ba143c287170d261eb5984f30b7d114eaa294db08a5251687684b12201233e73882531fa122068da91ad096a3f32132c41b2cb609923d6caf5160211e450e46e1991a2a3423c8cae8aa3261c095427b84f615422b5c4f90ad51a9635288808b930d1461642a98b920aa22e8c75d11990a460f58290852b174414a46c9842a26fa2b4c21313cd12563988b8888e7156424a43858e5e296a1acc3850d9109e627586e0844f024c97187ad088e163411386ed087a0fd4049801300ba17641ac95c10a82583c1fc85430e621cbcb4c81f329f607840f181e506fe09e420f8473071e596c2b4953506391eb604986ed00261082376c9450dda10f42c681b9012617640a1822725c60fe42a1969903e617d4a7d81e103ca233c9f284731d2a15a41c746ed81264b8c4a281b901261eb44fb854107f2150c39981e5053e3a5425e86ec8f5b2514049842100fe1eb24a2c1b901265662499d3870d9e5114a8641b981264b8c0dc493197f257ac60d41b9888e08e4049960f0a6609a449881b88f5b1514a9a92308f43151433592308557104c1554405883616a413041b9ad0206e402843e197f6294c23c8c0684f70d14557419da15e3c940ce90e2844f0f844c241c79e023db425a8f68813b0a7c04e81eb2655024e97c8092838b050c2a2409381260d6cae0837c81274be4049416197aa302c60483271651024e00c81610b1a111c2258415081e10f40e29659076e071c04985ed07c209ec3ab8b5f128a08a42d54093a9f6050c134846106ea26c491d8092838f0824499923d24b24aea0e2c9ad02c106064c381c682c313cc00c81612cb2060429993990bda17cc1f0827b0eae1e849cd81e316be1b443658945045252bc166801d0cc610120c0c1810286082429a81c500864a6411c872a838b07cc11c87ad0e5506060f984f302c2596400c8181044e11343319327027a0712113c01909e60584b2c81f30302089c230849d027a1bb6b40826904720142113c01909e60584b2c81f3030214a424c846106ea48ec1bb81c584d25a0467d4181841214d49c58933177e071439880c1030206144c382cd044e0c720b0c6ed0a664e641f087570f424e6c0f3850d028604f4b4081608ddb07cc2a28143041214d4376804313a60512376c7ad24611016376840508360aae12d85aa83372c7c1558b2e832f066c0cb49ff8826099a4fed17d22c527ee048809d1d290e3e1c78a5293ef096c21042cf859e1d0a1c7cbfb17de301c775838e93b7024414d8e9493a3134c81247a18eae) (ReplayFast.packedGroup 6 0x137c3a18b230dd65b4428586d90bb200743318ad9171510be9718b25068a10ba201c4f308062a444af84748297052c590867101fa5874592834508fe1ffc45584f3085f0fe459989ef1651052e07e961d164a0d1423f880310661ffc42784f3280659f493883f7164e1214abc8a2729561d5c3788b330a322ca42768c8081fb13cc03b96b325c6034e5978b2504560acc1578a2702aa2c4a059c31f10f101de39985f71542034c593853f00ee052c597874d165210bc5998457144e52ac27980b31656146407e81d78cde1b1424394a110aa215c433887b03ae4bba22bc14b165e01dc55080d3164e17dc064847908ae2cac279861d25c60fdc59287ab08c9115e5508077029618ec597442f965214cc059414b965202cc2948b2d0a662a84059851900ee181458f83b101a62c9c29f85f716661d1c32986c502962c9410795ff165619bc243950282972ccc0448a2703fe0eec1a282690b6102ce03b8aa101221ccca588541164a13cc2e48b2a80ef2a8439e8919166201dc27c85ff0c025b9405995d90a32193c4c58b2516661f9436280fd8a522cb203bcb2f16621ccc55084f91dbe515451380d3164e11e403b8b2b165213a42a085292d3e2cb424391f880ef133c5988aa11dbe289c0698b2701922cbc23c81ff0e7a064c18f84f9012217dc217807716260d3c5928751123e227c07e88030aee20cc232897329c501de064847903fe0c7c2fb806f08ae1e3c3c6879b105a11941fb80770296577c0b2442f81a62c9c39e8193063e3b7c51384f9165e493c21740d38b8a034a217d2e31649034e5508603165e2cac048863916621d3431d8a2701a62ca42e48b2515962c4c2d683470bfa0fdc21784708c7707fc2df463996562a8404884f9170a14a45968b29090e13a4875969f28a91716201861c8b7f1d34234c851165110be2e28b31085e2cb4234809115422ca430e8b2b090e1724a508b2510aa52c443385190a6616fc599461d8e661cf42798c3a8b8b11a427c9559170916fe211842f165a1b1428145bd965e169e0448a268b3f4e942d245978026041c67a859704160ecc49481eb0b3e52f40a1410b8026042a2d2c013020d167eaad8013257d165e021803f020d00460088023028915ae16382c9003a28322aec01d28e51566ada90cc8aa3096c0094073805a01ca28ac1e10a2913de84682531d2d0ab61568b128943396c1298f2887a71d5c29985f30fd90dfe05f814280c34e9405f814300c107a60488234821b18742064061820e02fc086837f00c20f4c0f4437f80c20dfc08643d38896112438c437f84c24bc491d846080c3018408694a7073e1b443a981e9024b112cb26406184c23524086806106920c24188839f11e61b4404c8f170eae1d0a030cd4904c204341aa820b2592251c2d38d49041a257497280610dfd04362508125021a082c1a483d325924ae41308d490e5e549c148837e821b128427b8261021a48ea27bc4f7069a596227bd26d0941138e2aa85590e0d049625083a904c20c2410592c90249128623084a106920ea2250c3a907964b245c3844926dd1036279840c893320f42414497931226a2092c3cb024912565eb8bf488db3c34b4c89a6845708ac59241d1ac4a0742231c0911f0d114e37386e9220d10c687f86e5220110260448e6487d7128420643e18b064e4cb4443d7972a5a4a1c5c7570e250dde2538ed0863b0c246ca8da08633022418c422b84562cba186c5bd228e0b6480342fb892a1d0a17bc00913750bce38885a50e310b3e5f68b27070e2f8a155c55511d50a8e31c92da82f305e48ec429385aa0bac75942879dc20b6c75741d197c20e2c59241b98e6e1cbc15a416b85b6450a0b0c6150b2d04a618686be8187343445e823b1d0900c600c805f027e096c01880c3025205840b584170812109c2f6898a82d7162c667946b0cce1c2c38081d082c304a401881610cfe1d7435a4161818604a41494159a9b60a82094c4f30061030e018805f027e01fc12d82390032184c5ec80c308a613cc094858b02b205843ad804b0c7e19048778a4d139626f20b0c58b28d653ac33389a5137a18fc911415980be08e409f825b018600c400c8bd900fe114c27981290b16184c0ac868f0eb6012c320830f0a9622244088aa9137905662f88664825304a4309960312920a1c44488111abd055e86087cd21c104a62c4857d2191030e02f813f0122096c018849727ae5a3c1aa83d705ee192c2b24063a8a20562018c05f027e096c11c80c30d1e0d3c0318129082e055c2b5888d063a050c1fc8269006104a627c80c280c7030c02f813f00f6018c20b86b12d1e02445ec892d0c260d34347825b003205ac4c182351292274468f92ad0b364a0c34340c380be04fc061841302520584667829282c31d5c2a087090e1e06e20abc0911d2a27ec4ef8938825304fc061805f00f619ea061c05f027e096c20b82a30186162c667870b0e021c24a3592f90cce596431d846281870a8c02f813f082e096c11c80930f66030c9cd87570e1e050ca58854703ca5964179842b149625244e883eb1012492c2cf81288187017c09f84170546024c27281f30556030c1a494b1283a14d429484992506058456640c380fe01ec12d8019075259641d0938b0a6a0824398880b02ae267405c8d0112860b0406142ab8546017c09f84170126)) (q (ReplayFast.packedGroup 6 0x45142cd8241227e4244137c8a51a9d01d6076877c800b42448a2824d0afa09bc002914700ea424489f80f1054d001603a9091228a093415b82bb225e44fc0788ddf1e6a001418b42bb856e44fc03a909101e6104475942b7a1224514126857d04df53bc8944075a122451412686f7212245141268daf070a0d641d88eb304ce369413780610f7e1eec3dc912f0efe1f643b6840f00ea44fc8a0861f056e0aec2a5828507762bba1d8c359070a45148488081082a096c89f914122221aec30f869915350d661c29091228a09341d88eb301020d6452143b1a12245141268da504de1eec89787d92cb644fc142861f056d0e16556909086e715f412988ed1b490d962be88ed25b10d863c4889086b3187c89f43198b02173a18bc43f22650a9e2258f3482075a240ec87b90a9e538200ac0152a4503664d18cfa80bf0aa40489699054e5774ae081030e362d4414d81e501b24b0c009805f199e1f1c6d58831019b1d949c5814280bf0a9caee95c10122040c38d8b51002628d45bd932316e611e45bf81e52586513c0668ccf0caa279c8bc844b00bd040e00981f32d3215a42c682a72b82040c02f87c6854f004c08382a725ca51da153c013020e0a9c18c42af817e1692081c103055302449eb410396fe02445bd81f302060aa451a95dd0e364c8c5a881e516e64b0c23c8b7d28ca195400989e708962d8a154c013020e0a9e22694b082070a9c105801325921734a3b8102854f5a640f985690b1a017c1ea42778e8615c4a04895284572b341de8530836f191c0db40798b0601e2107c21903da1be4a0480da83bf0d544b7835a82132b8408441279256049c4a240bba14a3c6c05d9094839b097c009419b806653ccad941938472271a0bfc6b128d5052e68e93f319d104460e6806c81fb099c02e40d38b8a100a059c17726b50286302898480db01b4550407781a2042a036c06d144e4f1c0368a271dbe1994059406d80da02cc03b80a101fa034c59740fd8eca0eccb6285230ccd034e0c980a1abb201b6592836101fa2cac059864f0142052c5988edf144e1d740698b1f00ee13e4036891f062e2cbc3a596e50c4a1c24599406d81fa2cac059864f01422c940a58b3109f20abc03683610402054c3ff879b10ae4e7426a808f80d20fdc20f406d86c2034c58f80fd165602cc32780a102962cc476f8a27018e08041d881530a7a246c38f87290cee19e418b87ff10061fec3cd81df25a222b4145808f055208040a99583273a0444035806f00da1daca31414b840213ac33783451a0902860698b1f01422c9411582a70b4d028606980a1041e1d9497c92c1069e052a050cb1f1626028415285bc829702cc3b283b301fa01dc1a486650df20bea059c0d300ee05fc51380b32d66066a059c17f144e07fc07e8b2b02962cc459485c9164a09dc05985bf165d09de07e8b2b1652052c598817f144e07fc274815304ee2cb424394a110b61e7caef816884ef03f45958b2902962cc42e48905164905fe0a58b3102fe2ca4aef81430cae3e6a0bfc089165e08340698b1f04560a941d9876525822c4c04080608297052c13b835909f205fa1acc75d00ee18b20bfc31f01a605fc07e8b2b165213a40a98b2f06b20d3c59295df07c50d66589806f055b004c750427789f21aea0fbc01300b9067e35b83fb0c4905fe58f819b054e0284b048b24822b0d143a6866f09d617ec06381ff0762054c29e898128d21ffc40187fb0f36215c0ef87b502da52840478501022a0d94035806d02fd034e07e8b2b00ee067c59281f72d66034c2e48b2883ef0e1415681f7144e067c59280fd16562464598875d09f20f1c1a68b2106e65b5c59780d308fe1ffc3f39447057a0d647468c110d6a2c8c22b8277070610ba13bc277071625ec2c6813e88af03f45958b31033e5b5c0698b2504d210be2dc8b2886b3067c1568b312dae2c94597875101fa2cac1e3834d164208041dc80770c9e27a4360835916461b4459987e50a322e121b9cb2500ee01a412d96b328922cbc0698b270ea20dca1e3cb3109f20e1407e8b2b1652577c0a184e91f710e160cf8b2506c30c7c1a2863103ba2cc2156c1f7144e2c4c037819f164a0d04156820101fa2cac0a982af125e05b459787970f36214c3ff83c70e3e1d3c26a8b3107ee13e420b96e5088e154a157c0fd16560aa62748b2883ef067c59280fd16560224597875102aa2c4c1a082af08fe1ffc4558edf12962cc20cfc077041e1d94aec819f144e034497c829f0e364b0404f815506ad067eb678b2f2bb2064e598874d01fa2cac0ff846882973b7c51340fd81fa2cc427a92e302962cbc48c80fd166201dc3ae867f03260ee43a1897d16661d243608edf144e100c5938479019207fc27a8b2501a6067c58990710d6a18c4327891f11ae1f920c9c14b165e03f45988edf144e01dc2018b2708f217e4064853f03fe19fc48d8b1f03360ec41548b250ea2067c5898193063e0d3418b946911ba493c44f8b21100601ac03685770b86054441981df2af209cc0fb42a989ea4b8a0a5c0fd1662246403b84f50cfe1d747148df515ee5b94312885f03c6079c4f482a9268e0e1207ec14b165e1d8427994ab144e07fc03b840301fa246497185490a822c940f181e70a321d3c1a283c70ffe1ff445588a107f214a42178b2916662cb433683610ca6) (q (ReplayFast.packedGroup 6 0x541b44095802a0252291c0152d8911be00a947888af005492c442f802a1d0a0fac01503e910169938015103a5b42201c2d105c63ea21eec2e505e10ee600a88fa876f07e47b242c1abb23b7c024400f801e0b044354105802a04121dac24b1cf50ece11c80131cfd0726a4089990805013e7e88fc9039239c46d281c9119e013c7e98e710c2e1ee43b68cc50a9e236a1d8c52327ce5a220e4c3b11f9207247e184111f8a013c7e986172b7233bc77c8889087e20f44898fc6876309347c341c99fa2021c7c3404f9f923e1c027844d0882111c77c8fc71f8600d4078808d015a1e2c409968b1fa1013e02781c905770204acd41c9809e3e1c7e78fc9039239c42088fc50122112c21e8ef91f8e05ee23780f102f50726079844b087a07240368a530a3a148452b86d714b9013e7e1804f1f5e02c47c3404f8062020473883b11f8a013c0708fc30b120aec7c343b19f8600c40408e710b023dfc070877d1a5a3dcc4048813102a1e2c1d88ef9089a11147e78fc70f2654447e5845b114610821b1c0472a690d4e15988b485db0d8c2a3414b8066160c0a542e79526464213dc5830afa440a10cd3f5083507c6566813b153d07b6016823f1319079e1ee808d2925075613d840515f904062748cbe8093012494f8a00802b115c08081d503da08640f8873f07720ecc00a826128fe020420a84e1142e298c17684e914c904062df8101085e3642080c1e702020ed467c80331b12543c3db876905ce35b40ea81ed04320edc1d9858f29e2579c1a982ed28fe243a217c781085d0ed60f68d89020233e4347838485cf0ed41db82d11ad6350c1688d6b0f0234841738d908b7f34842df88b705de36422dfc2d91ad50c662e183188b7318fca6f45b389ae54e226fc3af0ce2575a240c629148511ce20787d288c703cc52c44079a5e4d121c7d31f13321d9c4fc437b8d1228cc28e8a98859f424c1be896905c64f2c7c342c5869a06344f040018b321f1412288830002589a0f4c56703d1066e2c1819a8167147405942b5869a004a14ec1b10202244214bc87704cd016e1cb805a84ff0a745cd42758472275a109c011101507a62b78472830300240c041c79dce1c9a0d7d529052d03d61c180f4832f00241bd413f8b1606ba095d4d30d3904360239248809307e40fd81fd143501163ab85b91a8e160427c80450e6e0ad437e8092808b4e640f0853329621d5c2dc84f30be64e6c2c085cd04261764022827d263e137c930810d071e1e0ca86801d09364e6c240931f0b9a09f493082f929621d5c6a3858102561ddc167804908f2065a024d39b2c4a0122095c67d042609dc4598462821b0e7c38a4109838e042417884af1ed5042625684c71dfd035e2568e768093278c50d4045a732078c29994b10eae16e427c85f32736351c2c085cd0426011421e813f083616842b480491922192c08496d0809317cc6a38757008a10f420d85a10ad21114051939903c60784299939b031e144c3cc84070c8a050c095804901ad01169cc81e50a6652c43ab85b909f217cc9cd8d470b0217340228451137e043413f848111aa3a542d98714821b16e42998581008a114420783f5273207940f194b109e613e4272821304ea04340138067044657041ad81930e45043629985b912664e640f181e10eae13cc27c85f32736351c0a1810d265604ac38581e90a1904362c0836b058a199c0494045a73651dc04c804527824984086841a821302444318143021116e61fc85b88b7b222c1aa45b9877a53ea2c0c58101024b922d9c36b046916c6226859e8b4f0be4b3d43eb89ae0faa2c0d4770b3d154e93992fc8a6308e4009451f9d4a03b4872450ba126094485b450185de479226fd575263e11b422a42f185e214047f1437391061da492940738c2e11749458073111d0bc6178850b1cf9066e0469689136a17040cd851f07c10bc67cd900505e23c1c22590071fee36943dd927b251614c2178d005014e03ac03482f11fee041c30f8a5885e30dcc17885011e0e3f8c7cd90050afa3fdc31489b7087a3fb2178c50105e23f8a1b9c4df200901ce41b847a80a7094c027802d00e6085c951805306e607fc3db874d1b922d72291c57d0c2e076693181d88a173e6c29182390a16220c3b490050a023f8c2088fe70b323fdc62d826f1e0e494c22e8531887e3fb2291d0050a023f8c2088fe70b323fdc7cd824d0c3e316c5bd82f11e0d142e80285011fc610447f385991fee353c7cd4501a00a2a4c26fc24d1f351356168800488eb03b49514453809e5414a714111839204420cbc19700d907ae0f581e5038510c63178453086111c623889fd230d11c6238917b09624572238d17d095a4562234c7310e6e1cf413b4101820207560ea8a9303cf08e40098cc682031cd40f3810088af1d0439a862c885f0b6c6b54015aa120edc1d98ac503da08641dc83b3002a35b220fc44b0061018e031849c86f306143248378880711bc14a8470815f046c05743fb80c20d6a1e3cec105b63aaa1dec58d08410ec60199520870b00cc1acc24113190c5e0a981f90a3a02cc099886c8577092c95142b78d265392153c58b039e26144f48cce800b0a9c01d803322523cd4002844b228d001615391450afa0014818859b048244fc30b85b3110e49ec0198f35007644a48a2913f25160c5a153c0052062) (ReplayFast.packedGroup 6 0x10fc40c87f500ae1fc212cc58b0e0217b42c485728333136c1a184dc821b04344778a93049a24220a3c1b9130a15c4667410d821a22144818003028e0964474819911d200d42c7853f0a7a2e1403394e70fde12bc5ab80d316c10966001853b0a7a14a412c80d3194a2d9c0998b0684b314fc29d8b5b027632220a3c1950006051c390853511d2105447e825910de1da418d847284b300d429d85270a4a1b7c25782f8828f1394b07410d910a04344818411081e23f44778721028e23a40a1819506c6238c43a4147888e10ec3fa87f11ca6238c415410d8fa600d429d853d120623bc722881b10321dcc4398825092e339c3fa87f10aee10ec474810d032a149c1b186df0e42199468484150d1e231412c88fc821b011c29d853d021a54d40a387ef11be043c2474363806a14ec292852709461b7c17cc9b90fdd087e2bd83ee80af2094729405580ae015414e4035806a1f84442821f05f20d8c3f78387120613246728002870f00d44428449043d0d8e258836285f3087c01a888505f20d8e224890285f3087c3f082f90fea15fc01a888500760fbc40488151ca6110c3f8421f8fc20be43fa88e9043e0d8c48183fd10e6203c6af4363806a2214474821f05f21fd43f0843f193e1fc210fc2f90fea1f84371857f006a2214261890311de10fc3f885df0c32242201ac7e105f21fd410f88e9006a0bbc0014035806a1c84371838712060d8c2394035806a1fbc25c83fd10e6224c175828305b60f3c44c892711bd0d8e01a87ef0a7e537447783f311f9087e3f082f90fea00d43f7844112060d8c10f87f086c715fc29f842d06c5110621d84410fe1087e16d821e888314fc6d9882b0f1600d43f7803305de53d42208002806b00d448184a90fe2211421d88e8895300d4481853f1b66209c4118773102e37fc253872111de103c72287d2806b00d445d4441832a0432216c57f09dd0fce6db8da485f31f8417c842d120616144428ded0fe2110447483f311dd10b617c842d081e221447787d31c8a20644128497887a339c3f8442d85f21f8429d88850e4210f422383f50fe223a467384b9104e1dcc4398dff085a14943f7930f000510b629d8d9287e7248440987c12a5e24221c3c53b1242130cb08436399ce2084ac8421f843e237a17cc7e105f21114226844b11321fc448188e9085a130c40a88091abd0be6a3b853f0a7611149308bff05f211349c3431b8a7e14f4b7042958496085a115c04f09522202114c7311515077e9cd8664811f55e40479290835b349c1d9419d888e00c20a4c081290501de0a48bc7041a01da0c5c4e51b1d05260aa8bc6824b2f541958acc82130e4403640a3940e16fa049cbc717de082c04092c680cf024c1f993c7273614cc3ab80670be2151c0f0852f098a49a4af380a302924f540ce406787f2024c1f9806702fe105435893c700324e6c9c8875707ea4e6420781e103c607940848143281259641ad81df0da632e411080272b4a01f2033c12500ce4e640f080a381264e6c9c88109260e0e7a033c067082a0fe2033c093024a1be41f993c700321d5c1fc8277024a0fe40d680930e160fcc9e38019273614cc14a83f52732103c2f481e300ce072422a93d51332028c0c586a4835b06b414a8f172b9a028c4df41ad8eae024c37c8ca10e160fcc9e3939b0a66148c9a0819d87ea17a422a41258a661d5c092819d0e2e1b343689575263e11520cec5330eae011420a8540824b0fcc9e38019273614cc9c88757024a06b438b85ed089615042a3841503c60794036825d1d020c6c06b819d146a2b1498641ad824a4f1c9cd853327221ce436886cf05363a54036825f03262dd45b78b7116f20e1c28e412581264f1c00c939b0a664e443ab81250e2e32842f683b91316148c3208143019602440d641258d96042604983f30a5e199a06dc99b098e3e4425682f081af024438d8e948127036c9cd853327221d5c9cc854103c210542798093093a1f0c38a8711008a23ca049c0930eae14cc2a084152736050c9e380d7092e042445980f3098d04269cd8093028614cc24b939903c205243ab8541082a035c297939b0126050c17880db0a664e443ab93c70cae0bac669804f04520e7c07686d1024a0422114c65705ca28c454b82f514fd036e5f48804814b3e64177910681270fcc9e38019273614cc9c88757045217b421e844b0be215042a381e103c607941158c5d07ea14bc4df840f082a024c02286fd073e029433080db132d08ae3ab8533045215042f8939b27224f1c297965904565a041b142298a664e443ab87190e2208a40c6822d0a5e08ac1aa82c385860bc417ec2d900090b0e16d82fc845b4e6c0a142298a661d5c1f993c700321c14ab993490e224e6c9c886270a5e15040a1840f0b5608b411483e5181d036e5af80db0b4657344b182c30da90d8e3bd83630659035e77282f101ae39e2263c99b095e131c879462d973a2ea45c9884b147d147628e90b4858b050c0274015802a0b12234c01508d10fee00a83fa84ef005413b42a7802a0a9a030c01500c10bee00a82fa86df00541b740db802a036a14bc015052d143600a850c8c4b005439641b9802a06e203ec01500f9187600a8c988bfb005437f45cf802a27a22e2c01513c1170600a89cc8b7f00544ab45a1802a27622c4c0150b4115c600a857086d3))))) (q (q (q (ReplayFast.packedGroup 6 0xfe4138960f012e1aec1ea81d8812f025c35381cd012f0fe407e8059012e07cc13c875d28c909e653885cb0b1626142a085490c4a111c0f28ccf12a2105a04bc58b04e200645ec96b326221d84266836912c2025c0f1864110c509c62d886f084af1a241bd852113610286018844729622e1405081d8816b11e464740a18062111c5c294b10142082c21e858d00325b942f5876127ba5acc20a840f09e6012c0f08601134e02d413e855d0936348c332896a816b0ea417b828d215e42dc8559063215a02d474d40a18062163405096b303b1082e0188447296200c42238b85155a076666783a9044d042e2848331021505ee30d846282531f5c7b380332412543c3dc876d241618642c181d882270364ab080848217291453f832914e503160858fb1018a3e12085c10b1f090436380842e8217017c083c2391525034612983b0818b03147378fb71f7a10440408fb30fa203447df844b087a3bdc7da809102f5034630f8cef00e622247da883d087e30ac77b40c5818a3ef47db80f304ae01a430f80d104ce1202068c2b900bd03167de8fb701e6187c225843d1dee3ed404682710f0a20dc24140b58b2611741e08818814f092c07987ea813f050c178405f86c2576402f40938cb20bc202fc36101220f5497c8093016a017c04f85ae80bf024c02f80a70562285204fd37901a2027c1ab40b5ac6a017a049c09300be029c30980b5289e195c50540b58026017c05382a500ee04e41b092f925f6507418d409380be029c152861306c20eec05a8093141502d6053836125f20f540488139018a19941ab83b3062202d2062c2f1019a0d82053c36107aa0c7c97c805f16fa1d340538b7f15622dd432980c5146a07fc33281391b920bc45bb941d289903165be80a716fe2dd43298ab106c24be41ea87650b2e4beca5585a51aa20704178813300d9029e9c8836080bf017c530836080bf0d8404895d9014e017c60c810707360e6460d806d067a19543a380c507962b4c29b813103f2304c6e492b1189a3032083d2f906c1017e1b095d90122041c3f1835700be04a464a405f81220d843b1805e820f0d843b180910736017a053c0a700da041c1b0876301224e6c02fc05f0c55041e1b080a700da4e6caec8c1918361d1c062831f055e2964083801315a601bc0ff8279181a3064603866509da13cc7744107a736306caec95da818b0f541b040a7814e0aa41b040a795a6029c52c81fb17ce05d41b095d9289e57740ca834700de50ec60080c917ce0eb404892f925c652c42728363021a541a053c013020e029c1b092f907061d940448ad303f22f9c0ba83ad04160654048810b26de031428c811306c705440a98bdb181a1a2c2fe83a686c30d8400980890ad90d86ae084cd2a450d7e10a85908687092c11d8e68863709341da431381da160cad992a30f7e001c1b041a382a64a82089c1a3022505f6304860d050a05f44c88a070b160282166c11d1bf10b2e5ce8b9117462adc2e48b9e846f158431e88d1046d0a6e02386412a6a14e45a2423385e2001416982c28183030405c82328533080c6ad41f1982a07c2119c00f004d086601695ae842b0b8c1ee420f89ae143a0fac81f10321f0441284288133026407241d7a4760db20c1d27d119500f6381870d26de1c2c0338ce10c824e6c33182cb0e061be410a803d0306197c36d4183807a1904af08666807b4e6c0c1866327820e6c1b5870d042a4894033803d26464e2474a8c7700ae075c10781f504c1083e1d98b7483af019c386939b0306198c1b5803d2646075c2aa864105964f0410a8309046607d4133403d83ae197c033939b0306198c912864105964f041cd836b014e1c3438186f90706085401e83090626083ca1181ab03ea01743e3862d00ae228c10c41f59076113a01ec65f0cc6489432082cb07360dac053870d0e060e0c1d9803d016a0a6c1b7868b1d2a097c99380570c5900f6331873d1f02250414c803d03de09843f941d780ce19049cd866305964f0438687030df2085433396d912f2113c41d8ab483074e6c320866305990036006818282e3097c133805913a5000e00184de8257000c09541618006075a0aec00302c1044e00187ae821b000c3bc40ff80061ed205ac7030df210ba04ac03b006e3e22042c08501ea130202bc91d02e25a5201ac72f0eaa56aa017c4a52161000e02b87d3000602d420789028007044c04a872111de00bc00180ff0fde135c24e82d911bd00be08988ef012a1c8408680350b7200bcaad87ef095623a2089c8fd012a1c8402b84130fa503fe259811307b102d63908095812a02d425f834311dd02d602b87d312060254086853d089223a425d841111fa058c278885d089610fc40a87f51ca61fc204ac003012a04340d88142812b025408684e5120611242a1409580ae043401a831b0c7e000c021932d01fe02d404a815d09b22a1c6df40b5821a010c01a863f265a02d400c811f1b62009a0aec10d006a18fc996804300ae14fc04d80992532025426c8d9d1aba0d7c6f540ff8412492205ac11f0086492407f81a9036202d44b3815d03e90c6e0018363021a14ec29e8e33094a0c6a1b1c7ef094a0d0e72889088637357c40488410916043caa8402f8af600bc1f788e310250be601688e480af015c48188ef1c8a1da44048d2c80af04344778e450896) (ReplayFast.packedGroup 6 0x67a18bc1431166013c0848a4e85e74e44179430385d648da115c29d0455007e1cb801e85731c0415c41a389d2068a0f4c68303d10a560168294843300f4ab0401d80760862007c01d001d0a760aa840881bf022406f407d80fa15ca02dc19500b50a461ed845282c3146c0b0426f849a09ba103c4e9062d072612592cc836b050c9cd803f070e5514ab39299036a046414e9555040e109c91841b5802608e401f8415070e097c02c8413036a0064013811b02321b249cd8207084e072448689d506060a441c095ab17d6027467641c9a736006402c8427007e009c08d86c90826536c1c38415044e06fc9cd83d527160e84397893b0392144a103c0df2d6506d600c802708ae1b24a6d8143273606cc0da820708a2172c1c7891717d64f64538809d024e01421c3c41500610dfe09e807686f707ccb4c893486ef1a5478d4373916a0e54a0084fe82bb193c3a4815d0cda1ad21b7c4f9012d0db67918e5b1e523c8479684a10af254f492d859286d313cc04b436387424e6c1cf433d867a56d21b0c26f186211741b9433d82f612fc0624181888e0aba04ec09d03e6109c19e818102850cf674a805f019a48c43d0811d0de610aa0c0c0cd1b62082429a841f030102762f685f327363a5402f8091019a0024a9a809d044a15cc2e083d286633b4c1bb8ed486531f1c492429782e21dea102caad1d290336066803f0652081414b84f9012216f4b598e94852f00fc02f82610652011c4fb42058652017c01f80431c3a05540308143040a4e6c3ca82970cc90ca601f826700bd0c6e0b88438862300ec0198f58833f1d6c0cf42f785e60ea2167c05f1d310afe10182b3045109560a983e281bf181430180de813f58ec04f422bac322b4a0aac15500bd08a63a5876f0ddd04c65f582ce824704c40a88671057e516c1db4103ab7e57ea07cc2d91cd502e60f292288107160c081407380be037202ac05500c7105404b405580c6020c17b80b900aa08a4091806308221054040843f00e6583ca1a407387ae15dc34f80730bc6094434c80f1927e223a05cc08300aa08a4031841122a646748d48f530afa094434c87c5087e22248d0883d08ba0f5c23d408380aa08a409180630822010405c8083233203e418880330b32091205cd15305a24a6488e408380aa018c20880810c2e18a452c80f12156142cadc40558102469c02a8f5107ae18a4ae490b680ab018c8a880410246015403d814301721b24168911a80ab0204020933500aa020a114c0630822105485991b102f609548d891b32346466c2bb8c31110e49ec945919f111220f41c6843f18563d32039d14f22a645448a580732299048e03181230a8a163ca35806302fd048e20a9533082a2234091804e80c7018c0a182288247111c091422980c658ec027412387ae18a4091406380c610544464063882210540208069012e4b8c1aa83d70c521544a288229009e048c9cd866500c61182114c1430452084a031d29900c608ac5668caf194e1fdc6374311a34e09448a742f79ea63d4479b82510afa0bdc20a84111e9a3d247a286990c2e0d94000804f099e13441728f4b19963d5217bca931e8505fe02782e3183d03e68a78699234d03760bf80f905ee43a406e858f02fe3e3c1d181578c8200f433440dd82fe3e3c1d1817f1a2e430406e815706220c6c1d995b48637096c18485d48623037421042f782fe156a124c239002621620bfc0dd01eb583c0a140dd81ba03d47c782e3213603e42b18f8f06363544b4e40f581ea0bdc84d824902fe430217bc0dd058a43a417b80472182130c871941d05d642ba0bfc2e521d2163c28b40dd82fe3e3c06e804705ef536c07a40dd81ba430442c95b482ff05fc17b812d0636158a17bc0dd083505fe1d188c901eb03d42b180dd1d3e00b487288592a1e439407a90e921be037474f87bf102205fca8590c082ff03d446088e081eb03d40bf8f8f2136092419490c082ff344c07ac2f721be0b147c784b3095e4304871858f1aa205fc07a90ae85ef037442c83111f1e0b1484d82f70653011c1689299210d0bde16282f686230c4418dc58f025a23dc16c909b02fe421a188d5b521810bde12490c0858b050c9cd8d0881bb1054009823901b909261248a92843b59dc99d812683971c2c0e5865d0589072e2f985ed003208742b981cb02190b163848691087a4e6c018828900625b7215cc5230771043637a810c855f0abc018804725320abc018858d0572073c4c294fb054e025c2e28227296256aa15cc2af28320282157c37f0b3d0aa6502840c838b14e4387870903890a96b1d814301890a260a18288851b0b6c8474289ac76032c062417b851205ec11c8cea8513017c84f417b82f60a948b8909f0c5203c42258f3a82f705ec75d8411051a4b8c14494811d2a427a144d1712302025c8c1861702f63aec208916718020fe4b07845d180e306c036916b0a420a22152c28d230245c484f80910c3e5acc52c428d82f6020475d4289887645fa0bdc28922e2025c8c1909f0c5205ea144c2b90102017213ed5fd058909e61778e8e84e314549ee41cd9db2117476b419d85d20bac178417185ca135204bd60f012e09c40b885410eae02820b8c271033a025e04b931104e25accb7281e30c0217fc39c84cd2d6a1d8400c85ef0aca111c210954d00260a243218170812f)) (q (ReplayFast.packedGroup 6 0x2849ec818b02b600c40c0c34f028100c605081c32d1e00c40ad81810112163410581138752044a0e1c03102b606042258091088e0b0a0dec9e51ecd028600880a102b7019c01840a1854e00c40338447296207cc225801903160abc04b8415081e0fd40508209038607ac4ce818512de056a050c03100ce02820dcc38302e21c520d3c09709f2089a0c8c2531f2d063e5c081f105e1062e04b84f90062111ca58835a82e30744368826882ab11e494841418cca027a09fc3b316f904f602f832c813f040c04f413b8ebe004c960807b03ca105c35e8cfd12a104a602f8e6b05b23a5a086c17706e5038610084fd19ed036eb098ea4817b033494c4031802200c2051ca190b7611e40ea402fa16600bc854407782520372030c61901c5009e013918b24420b8c178825100c1009e0408019014601dc82e825b004d028e8f3803b220e154482e92210b3609bc9054077882a104490f91ef24420174905824101460bc48838c3111061da42db80768147488420891ef0b32482c01b826f220d01de3c3921880c305c44608a9323cd01762c18e8a804702041fd40118102004403082668023004404496990102008c0e7858d08360174226807680bb008c397936e804702040448011147207ccb4c805d0b1a106c2d880230146111405e904f081627d2051c08100ee106a011c5b100ba1634030801101120dbc66781f300450176040806100ba02240088a3903e65a642fa85cb0576028c040841b0a52083c82740a381020aec044801100c20dbc66781f3284e008a03bc08106d20834628402380be020410e8077050a09d45ba401180c202042f985ed01c2004414783e713ba028c6e3810c802303843a98061119a16c402f813b004615bc0048011126e4c9c38580da82771d4c2f685f300c2020404489dd014606e42c487ce81c34e6c030875901c1048e1fa81e915b103861448061a78e0204091806100be04ec2d888350102048c2cf844b0842106c22280610b620abc09f813b00be038409e8141050a596c8638ea30efa407a09ec089147207ccb4c833b07d604f45ba414181120abc0f98123010216341de841b1c720dfa09fc089010228e40a0813f08350506044858d089610f42238e1d08d904fe0449699012e0834a1f82a88277022428c96990102025c106936f0b3e1ccc222844b093e0aa420d412382461c244ae412381120a9a08dc251049e398a084c58b027e17d2075c123183603ac60c88d32bb22e14036849517ea14a40848c1281d7048c60d8ad301d6303408d8bf50eca52c49c585190a52301c0368c130266121c32987de823703ac6068ad301c6046a091cad301d63034071852f272230645fa811b8b92301a084c74b01c62b4c0fc83c510061fe43ff885701d630340de8c0681d72b4c09180eb021212540aa410981d6306c1ea81090696306432a8665013d04265ed81092bb23062084c0eb1836050403640eb80da038c60380eb17b60c94152939117ea0d5417a84f515f6304a075c0eb02124e445fa40eba72209f43458c070eae01b40fc80e317ea0e7c19b83bf0da20bd4401842f182620cc2fb81911e1a108c9e38a59287e3004064846707ee500a071c09100be038c08d834915a62fd40758c0d0d1604ec084818b0eae10bc368839f04f9062e02f80e302360d245fa813b02122b4c0aac3a904f904ee0758c0d024713ccb0740eb80be038c08d834917ea2b4c10080eb183219bc2758154823703ac60c83d517ea046c74a829d0402048c09d8c0d0cde05562e3898f06a504ee0758c1907aa2fd419c812309e605ea091c3d502363a5414e80eb26c5046e0758c1901c6017c4a68c0d023613ac569411b80be038c1108091053e07bc18a83d517ea055452c8203284a1cdc3369423288203ac60c8339131e306c9cd810926260a64327833081d7017c071834d03b9038e075939b01c64be45fa8ad3021209f2071c0eb273601b408d831f17b6017c09d8bf506e20e6c5698c1917ce038c091818b14b104ee1c180eb273601b43ab811b063e02441dd81fd073e1b44217818f0a3214ac6038c13027606843d187a510ca1ff41e1936d0e3a30640598d0e831f0eec08d835501221714a9940eb831e03ac08d8b8506a9063e0758c1b17b6017cabb837125f213945698c19064e1dc4b0a40eb98362f6c02f80eb031e2fd41b892f918320e643b88be6831f306c075852d18261b146038ad30a3219643f240eb95a6306c036818f01d6296408d8edf06a9063e5ed805f06e230640a0c26d180d03ae0368bdb02362b4c0a8851918360c7c5fa874b26121ffc3cd81a701d6241a08dcad307aa2fd45ed832b070e01b46038133018a033492481410232046c1c684e509f213cc3ea8c0d0df6306c5b4818f2a390e36603817b09da30a464e8c18870f0f545fa8bdb15a60cac1c6838718310e361ea8bf52736306c569948b0ffe22ac195867113de301a1c3c5d109f230a40bd435380da4e6c60d43318e26071438a42c387520442119c2c305ca08ca02cc6c5040d009e1ff839d00820164013428b86a64d4c9ca4213915a1dd414541bd81661c940d141a980be0362073c24d2c9d010e07381bd2832234c9cd8d09008606a494c81bb037a4e2c398876524720d6c1aa8beb042608841eb883f0862306a0d4c1bb037a06a4a5e841e838f071c198419f9322) (q (ReplayFast.packedGroup 6 0x67e0118a7e832f008c54a414980462a0205fc0231481027e0118a7a80330064011c149278e008c05f819725c64bec6a88edf013d065e97c80239dbe02fc3328022830707541be40bf8b3e3b7c1ea80bf051104062f08b11020232ca09fc1fd13d901462f386bb027d00be017805081bf021c027818300aa037c171914881bf013c00882e3097e037a0c1c01100aa00c48ca84bf1ca242e206fce51212500ee01d86e30986037a07ec61f01d502c6171804e810f01fc00880b1010e03f476680611d35044e03f8b7a81fb160408940879d8600440438e9a816300447638e9101fa3b0c01d80b11d9a185c18c40b180623ad40588e9a81fb03f4766959b022503f67488ec70b86060c07e417f85b2013a07ec0110afa185c2f188950f8205fc66e92d91d8a013c20780fc8307273c74d4007805a03b4003847482ff15f46d295b31cbd03f60f480fc82b70d04829415789d24b5a0a2c521034904c68b0815b212904960928acd064a312a094c1510cea03fc31a83048237070404f40898c2e012e03f80ea80230044298801100aa2a4c8c94011802201fc04491b70096464c0188d31152502262ec807f0111044e038804a821f058c0274089a16e0f5c0714011802202241eb80ea81bf060c1f8407f80e218a203ec011036901ee2c7815680130dbc00881cb006a17b406f841b00fe01ec155870b00121bd49cd87090e0201c4018857300fa19040a18197296207440bf40df8026106a038c035006201c400984cd04c901c6038803113fe025a038c089006a106c20b81b50be217bc018876107aa0dbc9c58aad022500d604b8071088e10f401a40af8062099a01ac01100965064008804b0be20044025858d082a1d8401883d506de111c9ee81e3006a037c1b78031199a1874ab0809110c62b8474c4035881e00441b78447021e0da4025803107aa2e5c20a844b015e095c07680f3006a046c4d682ca806b112c207801100620f5401a82691385043e008804b125a09c2057c0af0022112c20a803107aa09a44d78316815f004401ac04b015e00c404b8035033e037e025840f172e105422586130062099c3e3805f16fa07341b680ed147a28fcb518a46806b16340ab8034815f17c4025c06707ea111c22580af06de52c41048ccf044e012caca81eb290e0e82057c44706de52c40ec404ba53200d60188035009608cc0e2810f02fd012e01a804b045a109a025c447006a163401892312962019ca7d81cf2b5500d61f48031006a012c02189a0809700c49154047838a05fa01ac031006a48c43f185f10cca34dcb4780af015a02440984035825216dc5ec892d011200642c68031008e0a5c326896b00be012c9eb825f006a15a41128204808f011c3858665028a050cb4780df08dd04a62258031038a04a40bf41c585be0ba40624129806208cc5ec80890e1619943ca875b2d1e33f405794d9012226b4b0281290f8e26cc0e280ed07a10846869949b204506f630b80ea80bb161c02e41b3880e013a0bec6532919047e2fc85fb1869039e073949c8233047c20240af806205f203cc39906f101de2bb926300f101c6018811880a7024406e4043810209240218077015e00c42a880531db648048ff857701ba487414a88db0f72153c3b68e2080a70b140a181bb081e23042a88031063e04b40388ee123d2482402e805280e3103c0188287037a0b6c89d913d225601c406e411981ba26b402f40af8102010c10e88c106360844023858f02ae11a412086ad02864aec05795451b6206cc9cd811910d608dc334424180ce199210ec08100ee08742c78157226e01dc168817a843b01dc2af413b84ce2df2087cda90e1607ca04ec7b90eda1f1420891648087010c03bc4e5283a56640a140438102027403b8043082a098c03940778086011c23e817a808700c402191ff2402087406e40438286010c01882c500ed02760408249013a011c460941d028605142378143008600c408782db2279043e2db810f05b644d2087c047028a043caa2845502760b6c816413b82760b6c89c413b8c9e06f437184ad2d120f843db82db0ed22104246845b08d6526c895409d81022304327831a8103027413a80dd00be09048e5803104ce455c8e4824f012202040da91c70d3204ec9eb8ae1044250f209dd2e319a5027613a80dd00be09048e5803104ce09bc8ab824f042208e4048968f048a16a404089ff0d76162c2d085cb027623fc04e42458d1e47248dd8599048a0b7c1688311231a4a6c89042758482472c018838922ad09be9ec82750482472c018915701ba0044137918d013a0b847ec426f849e09048e5939b042200c48ab83890062455c0dd81bf06f609ba13ad39b0482472c018915701ba017c656890d199e09be17291cc849f037402f8241239600c412f42418bb203748e4821d8c520182107d65f159102e62a080b90a8508362a085430e622952105cf1f1eba18647af41fd85c60b447d541cd882a0734018835e839b00c40e688c1078d07360fe840f087a0b9477081cd1db2153475441fd889600c473382e51cb9046e08d84fa812704e404941f19a7a2ae419b8b9283df010c91241e98086050a0eac32d25360a5a0c7c143031d071678c82d31de502b62b3863d0c8256f2003c0070159062e44d85f90315070e1f280dc83171d34311415b8c36038a050c1c50063) (ReplayFast.packedGroup 6 0x45a000c183000204b4196400183321aec0c380630072104406e80f5032600047cb80a387623bca000c07f01ba0fa40348001008202e4971960f014654d410640f5830e066406e85e707d201a400080630876066c0cc80f4833700e47cb8f8d04a202720ccc415030f061c85182e52209061e03f87c704ce2dec06e817b806a05d630b803882771f1c09d406d82ea01b41cb81cf00fe4be41708171071505d69cd92f9270a2faa074d623101a49ec409878b10121f242bf93052a8236b468e8ce901d2181a08bd105065a040601880e7807201fc0de80dc818b0c24163403b8066060c16181b105d900ce01d8531082a07a4209803100722a4c78f90c9217a00cc6ef80dc807700c40f4803a814b0c0c288808d85aa001201dc039011a193c17282eb014a396c6588f1b1e3a2304a0e8f1f1e4e130c01d95b51e2208fc1668f08814b023416d864f00720294460908d018a182a052c08d05b60b9419480a504720ecc27b830901a30d44aec8356814b023401c96890f7649ec175864f15263444854941d109a0a0c0cd90651bfa42fa046c039011a02947549105018b034406e40a5858a01fc3e3826716f600e406e831301b5023603f80391e5a0b142508f2904ce2dec30b80dc8073023401c80e71d4e00fc0529107058a42941689299211d02960738ea7007200fc052408d81ce3a9c87c81752196023420890d2811b039c75390f902ea432c1fb80c5220e040421d844901ba436c795845d0066023417290a50026154411c81f50421040687c8175219600e408085b721e104061fb8485033243e426880c5220e43fc25c91030d262e1465440c5a1f205d486580e71d4e1044869817b21e2134406290ff0946583c6c69533033210dc08081870aad03160bd90f101ce3a9c0ba90cb00721044869843b08920a6c86d8f2b211e00cc0468117018a408c2a882d1214905ee0ba90cb0b6e00e20bac0e71d4e00e400994dd0472236487840e782ea3cac13d806901ce440c6d287bf0f12001c06e4175807207a4034826701ce00e41618cf527364c6c31b90b8814b4a641464039807259440528a93219504c64738246814b3e64177910705d242e403d8838807320e401c80a528da00e4052858f0a5e499441c40398072004c11c8f9910261f0417a4039a1963e6401c910319be0fb202cc06f00b103f61498086819f070413880cf065e1a040e640ef847225c2062c3df2bca1e1a038c001212a01c403f8131010101c6038915f01fa0202000c05301de0004077804b0c2e186c851409d8c2e03c49454001882a05ec12491750aee0274021841122ca031400084cf09a211dc665916e818b1a3c34b858f28d648aa04ec175018a45d42bb809d25b105d6062868f0d2e163c0ba409d813a45d20bac9a105d2086402a417385de0312077c05300c645dc8c480ef22da10448b48599214a316c21f8f4081df014c031918922ee03bc11c857d214a51ec8b4859906c103be029806300be4292029ceb900a63adc01a8ebf1d7a185c13387c70225014e1f482cf020e3ada012c7470cde068c02980250dd6214c30a8594818f09cc07780c702ea05cc10941f387ee21220e7c14301b106161a78012808b01c4022416192b6073a070c34501c1051e1a6833e821301c408440d780e2333a011c07f0045032e4e78cfe818307e48f640538e8e0582007c2af00bd00361b7804700e207cc69b800d0062089c1ea83a8801b234c023807103e634dc0298035012e13940188227001e003403885d905520b4c10293cd04d607f2007c04700e2014c04b84e5001e0aa407584f3279a11e46438c5f2872323a007c071008e07cc69b8227006a025c018800d89e64f3429a938b04120e84398872f030a032c57089c9001e4a540609327001a144a065c5d3265a11c2023d39b02864e640f280470062154c03882330a8a051c06b832c808f00c49cd80970e161bd40a180470c82032a0a3c70f06d6019c2d3412380e2048a065c2590011014e12f8053012e01c401884f901ba0f5414482870196195c8bc4053812e051c02982b88013162c004814684bf00c412f8072828f01c42c58146862f4e6c15382c32cee015c2d98008862b049cb3b8e6105865032057c0af00bd0c46038842685932a4c7ef40b79fea02dc7cb42c7858e0b2400b8de8860b04740f7407784a636949f38076816f02dc06e42f584f64b620e1ce1511e1069ea3096548047008c0e141238046069a051c0230145006600c81228213006408442e1804624c2169c0230f590b2e01189da8133008c04c40c180320302161c02313810aee011956881af008c06b425980320962024c023009109de00c8276855f008c21541ab804606aa155c01913e90aa601186e0844f008c11342a78046198a085c02302150a9601185d6853f008c9e040cf8046033a02dc02300b50a760118e948533008c423428f803220ea144c02319a50a1e0119680850b008c621427d804657ba072c02301c909d60118a2484e3008c51d426f8046294a134c02314b909960118a1484c7008c52742578046299a127c023145109160118a488483008c52f4237804629b2116c02314e908960118a22843b008c51f420580462a3a0fec02314ed07ae0118a6a83b3008c52341cf80462a720e6c02314dd072e0118a2a838b008c53441c18046286a0dac02314f1)))) (q (q (ReplayFast.packedGroup 6 0x79c283400f8ca616b43a4866f19861a6c57688a70a36003a02cc68f05ae06d404f802504c900660fe801918e22dc4566806f000650fc06980a111a62d346358c6d02a607c400f936b01810126327805a80332b345b8868f00de0d1c1ad801a80072dc400184f9003207f462f8c71084a2b3200cc00309e613e427280a116e2098c00c8c6118f21094575401997ee0ac43a485ad198619bc3298ae90d3611e404c400380be000c0508b710092318462f822d0032319c6618ae88033583c5a5822d0d1e0064574805918c5012606e80032c1e02843a48b7108f2072c0fe80730032027c362817700922b42039c521036a1d242d6866f09ce194c34d88b10ff24d7404f852921e9000eb0780a10e92000c00c807318fa067c5a986c503f605dc5688c7080e7000c00c805f2c1e02843a48b712d2219fc02481e309c20fdc05786c500e604040648479015a2d2a064c6c500921d2405681ca815f027c6318aed08f201bc424401990e22fda001cb71000602bc294809701925144938815f0816124c0728435086600640778420815f027c0578c6281cb025c2949557089e1cbc1fa82aa8193583c0508b71019202bc0fe81cd039602845b8826d015e0992064cb4b1892317c1368ae880072fb42fc80a116e2583c057800310ca22e400681fd054a05f2001d60f039602843628b710b5a1a3c3a48b43090a49c40e6810b075e19c4001812b094e07f2057c479049102860068b71053200340a48af303fe01bc0578c850eba13e446996912aae2d5463981e318fe028463d84e902a6081c06384870e4a4a5a050c00d0292034c1408c69014207ca057c00d15e602bc06980c8804b194c01240c9830e05242128c68818f054c09984e902cd02be5798149198631ea056c17715a1026e16c8eae8133062c457408b829a0a42044c6550ca2196a033c19d03650136033804d027a0e6414f82a701120194026805f00260074045962d046a0c2c08b89490d460fb426988130f820be2045c39b1a12022602681f728ae0a9c0f780672bb2011c02681a880d7040c08b4067abb2014e0068664809b4be41cc82a7009a014c3af80672616324c03583810e76315c35c406b8132099a033c009009a099a029c04725f1013697c839907360602023c3990736050201dd5d9001a19940c7402b819217e43a882b304060eac40187fb10021e44419889b02aa1194310806b0b3217742ed95150b6a1b0c44180ff0ed219cc200400f890e003a010c8ad009a022c01580c680370224029400f90a6219400d400d87f213cc0338533008e1164227809b001a4e640f281e107f24e6c9c8875700420a9c072852f0df254e4057861105f6003c01d400d87f214cc9c887572736050c083804f001a4fc405b81c0801b14bc2f981b903a205c400680ad0ccd041e9cd963a8203012c62f847903f903be227828f08b1035e30d804a815f502410d8664811301a4038807d820e004a004c531082601f40048a9301110026004812281131054077808080fb105406b8089152601f407740899526105404480d700d201c405780ef81de012a057c0af04290386070804a81e30204077ccf12192038630f81748113004c29884150112035e5498080811300c420a8089082a14c40188cf301c502d62808fde811300e404480ee801b162c006860f04ed02be385831080ff03c46a24065882a011202bc04b04de11e45fd40218eae0bca000c02111a601949cd960f00661994000402191a64f34032939b032a14d49c5960f0e8a13cc06e807f287e008402b804b18e627cc1028cb31956038408a83f729022f1a02bd39b00ae398433281268043234c9e6806527362c14579822516220084585405780ae5a7cb3b407f82c20284057807f0332089423c8afe815f02d402540a1830e1b1c0a4407f84020d1467b85c9032e060c5428c9680eb04e419b84e904a901969cd806507aa2b5c025826900be07fc1a78349183a2f7c3a681510ce220bc6054065a7360832022c0350076017c0718239008a1124679404580760114a5881f8808b00ec02f94b109f23c5201dc033007611240c98045006a00e406e81130c2e25c201dc03b008b00cc133403b8066064c01a803301ba044c090803b05c602da01ac03106de0da405787c704ce04ec0228035062207540914035889a00d401883d5273617cc18b8b17174a2e4c2e38ab8808b0dbc057804501ae1c2c9cd80a102860442022c03107aa0dbc1b480af01ba1f1c133810100ca04ec01a841b06ee01d4329827f27361d5c2f980a1008a049c18a9677047a01fa03ad0cd204a01d47544101843a1f7498640658062099c1b480af006a106c032965b074a12245c781890b9a04240918dfd052d00ce08080331f2e0ba4008830f1a3e046601e8d0880534874014407f80fe0462030c07f00c1038e03f80e2842301fc115420d80fe0b82104c07f0595041603f8104801f01fc00741ab80fe06aa0b0c07f02c107e603f829c83eb01fc14441cf80fe0a1a0e2c07f1f01070603f8776837b01fc56e41b180fe07120cdc07f1679066603f8b0e830f01fc641418380fe32f20bdc07f188904c603f8c3e81eb03d40a1412d806258cc1d982170f6e492cada826112fe3a74809813106b103d69cd82c5111a199205ac0b5040903ae03f80dd01ea03ac0bd8d1e81eb07a400040b985de) (ReplayFast.packedGroup 6 0x1a403882d105c610540118013027e3e9c34c89a10762027477a843f1f45008e002806907d201c403d8214800b14c40048049007e00ec07a80052b6a50740ac40058012025c01e80490076013c07a82a30aa24b7c0298cf50a62008c403800505b63d848f295b30c321242002c0050d264492029c323004d008e01182db1ec247941c29046809f03d429888c2807714c45498009007a01a400d82d10092537402780970a62449c891803b057641bc2e191250d32186403f403b801200f4034801b05a20124a6e804f012e00ea027c531210a422c46c9088809300f400480970a6201245498a1100c22592024c03d0a6208ba01ec87d0a622a4c027803d0012025c034801b05c63f8402780611fbd00f6024803d0cca0ad40c286af0d5206340d540498012025c02480e2809f21f4012c5311526002404b80390b0614c404a8217004a1ee43b690c90012025c2a8901301e25712012c53115260092024c0b50c323f841778026807714c4034807105a2449c8918f2f224a1a6430c8082804b01a403882e31f11008e8928f2f070a40a2010c06900e20b7c1689112803f0b7c058401388060b72007c3b30007000c97c800f00065764006803b03be2e04a0e805f022d003ea588003804a0034ae180130092003c5588003001a007c01081130402017c9bf88011136200c3fc87ff10ae1fec3ae8751075613e45c295570a322c5c58d86c5057e39340ae802308f22c5493080d30846140c58c40238226014c3118b150e52034c0d18b1880432ac40068003001e012400f805f00261d7427c8b852aae146406e811304024dfc40187a90ffe1e6c23c8021174204345ce40218402044c93080d308460a2c5d38baf034a03b4063401f963a044c100805f26fe200c3d4875d003d004e00695c30092003c3ae805f1562000c100800d02264dfc40187a9009e004c00fc4f9170a555c5d6851900b62eda009c04f0026044c001820100be4dfc3fd92d125ee200c3d487ff0f3617ec3ae836f09f2555c01c80230b8611e400f8959174e2e841b9814501a600840638bae803f200c3d4801e809f1d740018113163a13e45c295570a322c5c58d8659057d0126007875d00be2ac40018201001a13e4012827503b2000caab821d009202fa012c8d3001d004e561800d17a200945e1804b077609f40278ac3066e0804025847f0ffe200c45587911066004c006806b049e2cfc5a0896d167213cc0698b3708f2023a035c0012c1d004e0278ac3066e012c23f88030f52004c006806b03d6264c623801f188250fc6198479005501ae0068ac307220cdc025847f100620cc3c882010b8e300c11b8c3d01a630d423c884b01f655e4948924f015202ac045404f809e1d742978adf09f22f1c025806f0566080c44695571546012456d404f80de012c19b891f0ffe1f9c3cd82b3178e01d409c84f9040601ac297801316d61a3c0a38073187a30841c98659009e0544008872502ca07b4183407389f2004c5b581470eba01bc0258337123e200444d880310661ffc3f387fb178e04e4159806b0a5e1d441d585d101a6210c082864f0aea07142e786c1009e26546138c35023e1884abc8d0b025203fc2ce928e809f0e4c3f2804f0a3252d40a1406f8a5e08dc0378659178d01be27c801316d6051c12083210eba14bc11b806f11a6093a037c04b0ea20c043fe88a10a0a01ba035c06b048901beaab825680d7234c5e3800d17a20e0c025875105665a943fe88a100262dac27c8659291a080c3ae814700d6555c59d875d09f2555c0068bd100961d441c182b32d4a1ffc3cd8203178e012456d8133065605440b2815700d230e421088431372217a035cb352aae0124611405b82660682012c04b2bb22f3cb0e8bc709da2f2401289051795004e11c801280b31184956806680272dac009824500de2b0a009c013179e2dac02f800d17a22f1c33286530a623aa2009d5d90006017c0068059036205ec10180130eba234c27c955703362f1c0248130802701640d8805f00062dac00981bd06b6056a02cc00f0046091423c8bc501a62f2400182030ea22dac02f805915862f1c18f806f09d234e202cc4f90eba077498581ac80a717e44144049916a200c3fc87a9072a14843628229034212d42654045aaee00c43ae94b505ed00d602e8216806707e401c402b8056493a000c033001a012c27c8009006a011400093cd03ea073c3298665034d011600681408067011427c800901ba012c01a803301c20f541078f290a3e0a12022c00900890066006801929620ea200ccb85003206ec9e6800d24764dcc104806a80332e14029400f86b6004c4e481f7006a083c025400380960064001943f01a6116c050874916e2003c02c81b5013e09940cf86c509d2054c46982c1039604cc059804910d21e6c0b4831f019e04d202ccb710142000c22d80d3287e0064007874900b22bb457886c511a60b040568aa680b301645b8806f003213a45b880a10006116c069943f001e017c5fb84f9055901665b880a10006116c069943f0032003c02f874918f22bac63a875d09f20dbc4698b8500de2d3c024801300b2036c01140598c1e4984286843b038d003e3a4868f0b5a194c16b80590562003c5758c7503fe01bc1a386a10d8a146c0b788b1115204dc097879d0f221fe4450816d0dd6076c0e9814f01ee)) (q (ReplayFast.packedGroup 6 0x85c3df883d003a010c30d8482803b03cc021401b952600241994007803208e4006800101ea006c0668009000a001c4aa95b529b6071a003c2390062003400c80f505462a4c0028d79042e1efc3c4801d000e010a00ec00906690066006800f047200245498964802f0024187400d802e000400c800f002e03d400e8001000a07e400683a91e2a5074a5a401d801224f200bc00f006200241878015003e160c00b82950f7610fc93d8a7d0c660bfa00bc031001e007c11c801d002d007e00487a6803b005400485832d121efc3c4800714f9005e00483cc801f003c97c800f0002005c00cd41d2aed005e000800f000a313c00c8eed2aed003e00b80310012001400780f5014a002c07e8da50dba0f5c3df80f30931003e00b82390062007c007801c803f0b540bf401d801244741748faa801f003c6d287b90eda0024042802d08c218642a58cb700ed005e0028001002e108200dc0091185005e00b83e9006203840214017800200c402580e1016e00a406e801702c6084200cc57d00620024002803d061a117c706823505e20adc14a40178012001404d8e74802b00240028eb0801f0024002808705d20b54736400b80120bac04640098012005c00488c10016001402f80188017003c004800504ce09845e08031002e005400d83050015006e1e583c9253601340d74015800a099c018801500da0f5c0254015801e00141338bc1189e09841e583c9008e06ba007c0150012006c00b812300122304007401b801201ec00488c1002a017c00a800500330c2c68f82530005005600a8009000a099c0188019060a005c005c00900ca01740758005033a23e4043800b014e0dd200cc009002e0024002826700620054025806d0022230406c86190bc90056004800504ce00c400c807b0046005200cc8c100110056002826704c20c2401882391cae00d43db87c906c600541ae8019042200341068093039d006601c80b91efa36b477940178b1e006a00ac36b0ad5002e08780868013001421080090026002c00286b125f2075a005c009000a002c06582eb1201002e0058002801f00140ce80d9019600442f286190225002e009803100160024002823910fe09849568223001e0004a2981e901aa01b436480cd005d003e02c8014801700640098009002e002c00740178032004c0048017023a03d418e8021003d005e00c805f00260024002801d01b204b4aa180172ac5008600287e90005007e0028e830005002e48a830909c6006c033811d2532002c0e1401ba8d614bc9324019802600040028261138a107200ad5b5036d0026004800100324904a2992ad06d6006c991801f063e00549cd81bf00f203441508355009608e405e8acd12ee09bc5fd805717de302c347802b08fd007e004801928a60dac95692410002025c00a8195037606fc03c82a1039e049405d401b80120064a29836b2482000400d8015037e01e402283548037002400c866b2482000400282670ac208c402f8050803300240008097000a006400d80f5061200549cd81bf00063a240618243096e02f460580390dc6253a00dc019000207da00cc009000a08e400a939b003257d4110825d2c4203d49b98209020622fa00cc005001200540dd8d79037e4e6c0ca82390002025c00c80f506920a8c10b87bd112e00cc0fc9373097a25d4ada8559011241940a58f1e8033001413340158286002600480050841002600481190027001413387c7000500260028013001200545498239004a4b4c20c40158012252401380130006006c01882a313ee0204463801e8013004c002835f042a0024196824b0679004e0108005002600544a4830b01720644549401580be02440068019002a046a013c01b04962522010c005003a004c0108a930472017c11c8031057a001401c80b9022e0c2c77980e903923df41b580c4804b00940e4824b01710096002830b047609e41a14021802600c4151801b12920a543df877f049602d4000804b02f2082c30c92e11405007e82382ef1ee9006e0028e7305de3b52009c009000a2a4c1af824b0659002610a81730f61001603480050026002400d80f500fa008403882df00a9006e004801b002600140f492308037004c002853100d2007c004800101ea537400d82df05a20154173911711b2444a00fc013000a48c4052803100da0044030802705b64472009c87d00130014004806300aa0ba40274009800a14c4004801105d20b22004c0250012025c002801f00d2006c00980610012025c2988a931fc1004eb1980050a6201a401b82e925b21efc3dc88110eda004c30c81132b8a096c81c9037097e087a009c0df23650016034800507d2018c009803b0086010407a807105a200fa020c01319ea001400983e90086010402480d7000a004c01d806302d6009a024c013000a0fa4021806301c1010600283e90026010c298803b00c600e465883b1127900ee020929880270014031803b00f6004c53e804f00c60b6401fd22d0095004e002803b002601ec024841100c600fc027c0b70095012603180e7061d00fe16c80370a6215f4a8787b90eda00fc30c811306ca571412d902a807f44f4618912c807b0bbc17e403b800a018c01d8023804603aa01dc0630076008e011804a8077018c29880391a3e02e405180dc8047069c1778ff48027001403183e90a62) (q (ReplayFast.packedGroup 2 0x1e00180070496093400a40078012001400b84f704a603e2001c00300030014133800f000200241b3801101ea002a000c0310472003400c800101ea001c00f801d0035007e004800512aa56d466a81c6803b00c4006801901ea0a8c11c802d042e1efc408889d003203d400680310472002468882a3005a) (ReplayFast.packedGroup 0 0x9800100be001c00180f50012001427b82db1201)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34179 : (runProg 6 (evenMask 217) (s34179,get4 s34179 0) p34179).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.H4 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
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
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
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
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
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
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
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
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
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
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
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
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z733 := (m.upC 14 0 [12, 30] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z745 := (m.upC 14 1 [15, 30] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z749 := (m.upC 14 1 [12, 30] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z752 := (m.upC 14 1 [10, 30] (by decide))
  have Z754 := (m.upC 14 1 [6, 30] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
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
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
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
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1307 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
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
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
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
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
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
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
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
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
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
  have Z2539 := (m.upC 48 1 [32, 16] (by decide))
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
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2608 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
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
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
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
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2930 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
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
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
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
  have Z3074 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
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
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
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
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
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
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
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
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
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
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3345 := (m.bitC 2 3 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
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
  have Z3462 := (m.bitC 14 1 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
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
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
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
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 44] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4127 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4191 := (m.poolC true [19, 21] [32] 0 0 (by decide))
  have Z4192 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4226 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4228 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4235 := (m.poolC true [19, 44] [32] 0 0 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4287 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4303 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4363 := (m.poolC true [22, 59] [32] 0 0 (by decide))
  have Z4367 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4438 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4666 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4671 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [42, 44] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4686 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4690 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 22, 44] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [19, 38, 44] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5975 := (m.poolC false [3, 23] [46] 0 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6002 := (m.poolC false [3, 39] [30] 1 0 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6025 := (m.poolC false [3, 57] [30] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6047 := (m.poolC false [5, 23] [46] 0 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6074 := (m.poolC false [5, 39] [30] 1 0 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6111 := (m.poolC false [9, 20] [46] 0 0 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6121 := (m.poolC false [9, 27] [30] 0 0 (by decide))
  have Z6123 := (m.poolC false [9, 27] [46] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6142 := (m.poolC false [9, 39] [30] 1 0 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6165 := (m.poolC false [9, 57] [30] 0 0 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6262 := (m.poolC false [18, 36] [30] 1 0 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6315 := (m.poolC false [20, 34] [46] 0 0 (by decide))
  have Z6322 := (m.poolC false [20, 39] [30] 1 0 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6331 := (m.poolC false [20, 43] [46] 0 0 (by decide))
  have Z6335 := (m.poolC false [20, 45] [46] 0 0 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6359 := (m.poolC false [23, 29] [46] 0 0 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6366 := (m.poolC false [23, 34] [30] 1 0 (by decide))
  have Z6367 := (m.poolC false [23, 34] [46] 0 0 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6371 := (m.poolC false [23, 36] [46] 0 0 (by decide))
  have Z6374 := (m.poolC false [23, 39] [30] 1 0 (by decide))
  have Z6375 := (m.poolC false [23, 39] [46] 0 0 (by decide))
  have Z6378 := (m.poolC false [23, 40] [30] 1 0 (by decide))
  have Z6379 := (m.poolC false [23, 40] [46] 0 0 (by decide))
  have Z6382 := (m.poolC false [23, 43] [30] 1 0 (by decide))
  have Z6383 := (m.poolC false [23, 43] [46] 0 0 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6391 := (m.poolC false [23, 51] [46] 0 0 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6395 := (m.poolC false [23, 53] [46] 0 0 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6415 := (m.poolC false [24, 34] [46] 0 0 (by decide))
  have Z6418 := (m.poolC false [24, 36] [30] 1 0 (by decide))
  have Z6422 := (m.poolC false [24, 39] [30] 1 0 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6467 := (m.poolC false [27, 39] [46] 0 0 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6499 := (m.poolC false [29, 34] [46] 0 0 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6510 := (m.poolC false [29, 40] [30] 1 0 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6518 := (m.poolC false [29, 45] [30] 1 0 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 39] [30] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6557 := (m.poolC false [33, 51] [30] 0 0 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6574 := (m.poolC false [34, 39] [30] 1 0 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6602 := (m.poolC false [36, 39] [30] 1 0 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6610 := (m.poolC false [36, 43] [30] 1 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6630 := (m.poolC false [39, 40] [30] 1 0 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6634 := (m.poolC false [39, 43] [30] 1 0 (by decide))
  have Z6635 := (m.poolC false [39, 43] [46] 0 0 (by decide))
  have Z6638 := (m.poolC false [39, 45] [30] 1 0 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6642 := (m.poolC false [39, 51] [30] 1 0 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6646 := (m.poolC false [39, 53] [30] 1 0 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6650 := (m.poolC false [39, 57] [30] 1 0 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6669 := (m.poolC false [40, 57] [30] 0 0 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [18, 23, 40] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [18, 24, 39] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [20, 29, 36] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [23, 24, 40] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [23, 24, 43] [] 0 0 (by decide))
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
  have Z7514 := (m.poolC false [23, 29, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [23, 29, 40] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [23, 40, 43] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [23, 40, 51] [] 0 0 (by decide))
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
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [24, 29, 40] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [24, 34, 39] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [24, 39, 40] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [24, 39, 43] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [39, 40, 43] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [40, 45, 53] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h18 h22 h26 h76 h82 h86 h88 h90 h100 h102 h104 h106 h112 h116
  have u18 := posOk (f:=f) (i:=18) ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mpr h18)
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u36 := (R u100 Z1818 100)
  have u38 := (R u102 Z1924 102)
  have u48 := (R u112 Z2454 112)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u17 := (R u49 (R u18 (R u1 Z821 1) 18) 49)
  have u111 := (R u127 (R u112 (R u79 Z2437 79) 112) 127)
  have good : Claims4 f s34179 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3617,Z7169,(R u1 Z3 1)⟩,⟨(R u15 Z764 15),Z4692,(R Z7825 u104 104),(R u15 Z764 15)⟩,⟨(R Z1789 u36 36),(R (R Z5394 u22 22) u86 86),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u127 Z2837 127),(R Z6602 u104 104),(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R u100 Z186 100),Z3774,(R Z7489 u88 88),(R u100 Z186 100)⟩,⟨(R Z1074 u86 86),Z4858,(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨(R (R Z2055 u36 36) u48 48),Z5750,(R (R Z2055 u36 36) u48 48),(R (R Z2055 u36 36) u48 48)⟩,⟨(R u127 Z3051 127),Z6767,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨Z390,(R Z4090 u76 76),(R Z7563 u88 88),Z390⟩,⟨Z1362,(R (R Z5039 u76 76) u106 106),Z1362,Z1362⟩,⟨Z2314,Z6066,Z2314,Z2314⟩,⟨Z3214,Z6897,Z3214,Z3214⟩⟩,⟨⟨(R u79 Z645 79),(R (R Z4296 u22 22) u86 86),(R Z7679 u116 116),(R u79 Z645 79)⟩,⟨Z1499,Z5211,Z1499,Z1499⟩,⟨(R u49 Z2547 49),(R Z6378 u88 88),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3359,Z7081,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3661,(R (R Z7317 u88 88) u116 116),(R u65 Z30 65)⟩,⟨Z948,(R Z4749 u76 76),(R Z7852 u116 116),Z948⟩,⟨(R (R (R u100 Z1870 100) u104 104) u116 116),Z5437,(R (R (R u100 Z1870 100) u104 104) u116 116),(R (R (R u100 Z1870 100) u104 104) u116 116)⟩,⟨Z2883,(R (R Z6642 u104 104) u116 116),Z2883,Z2883⟩⟩,⟨⟨(R u65 Z238 65),Z3841,(R Z7508 u88 88),(R u65 Z238 65)⟩,⟨Z1187,(R (R (R Z4905 u22 22) u76 76) u86 86),Z1187,Z1187⟩,⟨Z2135,Z5836,Z2135,Z2135⟩,⟨Z3095,(R Z6801 u88 88),Z3095,Z3095⟩⟩,⟨⟨(R u65 Z446 65),Z4140,(R Z7590 u104 104),(R u65 Z446 65)⟩,⟨(R u26 Z1395 26),(R (R Z5075 u22 22) u86 86),(R u26 Z1395 26),(R u26 Z1395 26)⟩,⟨Z2367,(R Z6114 u88 88),Z2367,Z2367⟩,⟨(R u63 Z3234 63),(R Z6950 u88 88),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨Z694,Z4446,Z7710,Z694⟩,⟨(R (R Z1548 u86 86) u90 90),Z5287,(R (R Z1548 u86 86) u90 90),(R (R Z1548 u86 86) u90 90)⟩,⟨(R u113 Z2632 113),(R Z6422 u104 104),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3445,Z7098,Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3697,Z7356,(R u65 Z65 65)⟩,⟨(R u18 Z974 18),Z4779,(R u18 Z974 18),(R u18 Z974 18)⟩,⟨(R u102 Z1958 102),Z5501,(R u102 Z1958 102),(R u102 Z1958 102)⟩,⟨(R u113 Z2947 113),Z6683,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u102 Z291 102),Z3878,(R (R Z7524 u88 88) u104 104),(R u102 Z291 102)⟩,⟨Z1273,(R Z4936 u76 76),Z1273,Z1273⟩,⟨Z2152,Z5872,Z2152,Z2152⟩,⟨Z3124,Z6828,Z3124,Z3124⟩⟩,⟨⟨(R (R Z507 u76 76) u106 106),Z4184,Z7626,(R (R Z507 u76 76) u106 106)⟩,⟨Z1411,Z5101,Z1411,Z1411⟩,⟨(R u112 (R (R Z2501 u104 104) u111 111) 112),Z6167,(R u112 (R (R Z2501 u104 104) u111 111) 112),(R u112 (R (R Z2501 u104 104) u111 111) 112)⟩,⟨(R u127 Z3261 127),Z6980,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨Z717,Z4512,Z7744,Z717⟩,⟨Z1628,(R (R Z5315 u22 22) u86 86),Z1628,Z1628⟩,⟨(R u49 Z2706 49),(R Z6507 u104 104),(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3496,Z7117,Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3727,(R Z7399 u88 88),(R u65 Z128 65)⟩,⟨(R (R (R Z1019 u82 82) u88 88) u116 116),Z4802,(R (R (R Z1019 u82 82) u88 88) u116 116),(R (R (R Z1019 u82 82) u88 88) u116 116)⟩,⟨Z1989,Z5726,Z1989,Z1989⟩,⟨(R Z3012 u106 106),Z6721,(R Z3012 u106 106),(R Z3012 u106 106)⟩⟩,⟨⟨Z353,Z4006,(R (R Z7547 u88 88) u104 104),Z353⟩,⟨(R u26 Z1300 26),(R Z4980 u76 76),(R u26 Z1300 26),(R u26 Z1300 26)⟩,⟨(R Z2240 u111 111),Z6011,(R Z2240 u111 111),(R Z2240 u111 111)⟩,⟨Z3182,(R Z6868 u104 104),Z3182,Z3182⟩⟩,⟨⟨(R Z562 u76 76),(R (R Z4254 u22 22) u86 86),Z7650,(R Z562 u76 76)⟩,⟨Z1464,(R Z5172 u106 106),Z1464,Z1464⟩,⟨(R u113 Z2531 113),(R Z6323 u104 104),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u127 (R u112 Z3298 112) 127),Z7000,(R u127 (R u112 Z3298 112) 127),(R u127 (R u112 Z3298 112) 127)⟩⟩,⟨⟨(R u79 Z742 79),Z4646,Z7765,(R u79 Z742 79)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5352 u22 22) u86 86),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R Z2775 u22 22),(R Z6559 u116 116),(R Z2775 u22 22),(R Z2775 u22 22)⟩,⟨Z3566,Z7135,Z3566,Z3566⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u17 17),Z3632,(R Z7293 u88 88),(R (R u1 Z18 1) u17 17)⟩,⟨(R u112 (R u79 Z788 79) 112),Z4726,(R (R Z7831 u104 104) u116 116),(R u112 (R u79 Z788 79) 112)⟩,⟨(R u100 Z1799 100),(R (R (R Z5401 u22 22) u86 86) u106 106),(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨(R u127 Z2847 127),Z6611,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u1 Z199 1),Z3799,(R Z7495 u88 88),(R u1 Z199 1)⟩,⟨Z1136,(R Z4884 u106 106),Z1136,Z1136⟩,⟨Z2104,(R Z5818 u106 106),Z2104,Z2104⟩,⟨(R u127 Z3062 127),Z6775,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R (R Z403 u88 88) u104 104),(R Z4100 u76 76),Z7567,(R (R Z403 u88 88) u104 104)⟩,⟨Z1369,(R Z5044 u76 76),Z1369,Z1369⟩,⟨Z2326,(R Z6074 u104 104),Z2326,Z2326⟩,⟨Z3220,(R Z6918 u88 88),Z3220,Z3220⟩⟩,⟨⟨(R u79 Z656 79),(R (R Z4306 u22 22) u86 86),(R Z7685 u116 116),(R u79 Z656 79)⟩,⟨Z1504,Z5236,Z1504,Z1504⟩,⟨(R u49 (R u18 Z2551 18) 49),(R (R Z6390 u88 88) u116 116),(R u49 (R u18 Z2551 18) 49),(R u49 (R u18 Z2551 18) 49)⟩,⟨Z3378,(R Z7085 u88 88),Z3378,Z3378⟩⟩⟩,⟨⟨⟨Z35,Z3668,Z7322,Z35⟩,⟨Z952,Z4753,Z952,Z952⟩,⟨(R Z1894 u38 38),(R Z5457 u106 106),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R (R (R Z2908 u88 88) u104 104) u116 116),(R Z6650 u104 104),(R (R (R Z2908 u88 88) u104 104) u116 116),(R (R (R Z2908 u88 88) u104 104) u116 116)⟩⟩,⟨⟨Z249,Z3859,(R Z7512 u88 88),Z249⟩,⟨Z1191,(R Z4913 u76 76),Z1191,Z1191⟩,⟨Z2140,(R Z5841 u106 106),Z2140,Z2140⟩,⟨Z3101,(R Z6805 u88 88),Z3101,Z3101⟩⟩,⟨⟨(R u65 Z452 65),Z4147,Z7596,(R u65 Z452 65)⟩,⟨Z1399,(R (R (R Z5081 u22 22) u86 86) u106 106),Z1399,Z1399⟩,⟨(R u112 (R u102 Z2376 102) 112),Z6131,(R u112 (R u102 Z2376 102) 112),(R u112 (R u102 Z2376 102) 112)⟩,⟨(R u63 Z3241 63),(R (R Z6956 u88 88) u116 116),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨Z702,Z4466,(R Z7716 u104 104),Z702⟩,⟨(R (R Z1552 u86 86) u90 90),(R Z5295 u106 106),(R (R Z1552 u86 86) u90 90),(R (R Z1552 u86 86) u90 90)⟩,⟨(R u113 Z2636 113),Z6434,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3456,(R Z7104 u116 116),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R Z87 u82 82),Z3706,(R Z7363 u104 104),(R Z87 u82 82)⟩,⟨(R u18 Z981 18),(R (R Z4784 u22 22) u86 86),(R u18 Z981 18),(R u18 Z981 18)⟩,⟨(R u102 Z1968 102),Z5600,(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨(R u113 Z2956 113),Z6695,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u15 Z309 15),Z3882,(R (R Z7528 u88 88) u116 116),(R u15 Z309 15)⟩,⟨(R Z1283 u90 90),(R (R (R Z4941 u22 22) u76 76) u86 86),(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨Z2156,(R Z5975 u88 88),Z2156,Z2156⟩,⟨(R u63 Z3140 63),Z6835,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R (R (R Z511 u76 76) u90 90) u106 106),(R (R Z4191 u22 22) u86 86),Z7633,(R (R (R Z511 u76 76) u90 90) u106 106)⟩,⟨Z1425,Z5137,Z1425,Z1425⟩,⟨(R u112 (R (R Z2505 u104 104) u111 111) 112),Z6250,(R u112 (R (R Z2505 u104 104) u111 111) 112),(R u112 (R (R Z2505 u104 104) u111 111) 112)⟩,⟨(R u63 Z3266 63),(R Z6985 u104 104),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨Z722,Z4534,(R (R Z7751 u104 104) u116 116),Z722⟩,⟨Z1644,(R (R Z5321 u22 22) u86 86),Z1644,Z1644⟩,⟨(R u113 Z2731 113),(R Z6522 u116 116),(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3517,(R Z7121 u104 104),Z3517,Z3517⟩⟩⟩,⟨⟨⟨Z141,Z3737,(R (R Z7408 u88 88) u116 116),Z141⟩,⟨Z1023,Z4810,Z1023,Z1023⟩,⟨Z2015,Z5731,Z2015,Z2015⟩,⟨(R (R Z3016 u90 90) u106 106),Z6732,(R (R Z3016 u90 90) u106 106),(R (R Z3016 u90 90) u106 106)⟩⟩,⟨⟨Z364,Z4038,(R (R Z7551 u88 88) u104 104),Z364⟩,⟨(R u26 (R u18 Z1305 18) 26),(R Z5004 u76 76),(R u26 (R u18 Z1305 18) 26),(R u26 (R u18 Z1305 18) 26)⟩,⟨Z2246,Z6022,Z2246,Z2246⟩,⟨Z3197,Z6877,Z3197,Z3197⟩⟩,⟨⟨Z588,(R (R Z4266 u22 22) u86 86),Z7658,Z588⟩,⟨Z1470,Z5191,Z1470,Z1470⟩,⟨(R u113 Z2535 113),(R Z6338 u116 116),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3318,Z7023,Z3318,Z3318⟩⟩,⟨⟨(R u79 Z747 79),(R Z4656 u106 106),(R Z7781 u104 104),(R u79 Z747 79)⟩,⟨Z1712,(R (R Z5361 u22 22) u86 86),Z1712,Z1712⟩,⟨(R (R Z2779 u22 22) u38 38),Z6570,(R (R Z2779 u22 22) u38 38),(R (R Z2779 u22 22) u38 38)⟩,⟨Z3577,Z7146,Z3577,Z3577⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3639,(R Z7309 u88 88),(R u65 Z22 65)⟩,⟨(R u113 (R u65 Z853 65) 113),(R Z4733 u76 76),(R Z7837 u116 116),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u100 Z1848 100),(R (R Z5407 u22 22) u86 86),(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨Z2855,Z6623,Z2855,Z2855⟩⟩,⟨⟨(R u1 Z212 1),Z3813,(R Z7500 u88 88),(R u1 Z212 1)⟩,⟨Z1167,Z4889,Z1167,Z1167⟩,⟨Z2121,Z5823,Z2121,Z2121⟩,⟨Z3074,Z6782,Z3074,Z3074⟩⟩,⟨⟨(R u1 Z411 1),(R Z4114 u76 76),Z7577,(R u1 Z411 1)⟩,⟨Z1376,(R Z5056 u76 76),Z1376,Z1376⟩,⟨(R Z2343 u111 111),Z6083,(R Z2343 u111 111),(R Z2343 u111 111)⟩,⟨Z3224,(R Z6932 u88 88),Z3224,Z3224⟩⟩,⟨⟨(R u79 Z660 79),(R Z4344 u106 106),Z7692,(R u79 Z660 79)⟩,⟨(R u26 Z1512 26),Z5260,(R u26 Z1512 26),(R u26 Z1512 26)⟩,⟨(R (R Z2593 u82 82) u116 116),(R Z6398 u88 88),(R (R Z2593 u82 82) u116 116),(R (R Z2593 u82 82) u116 116)⟩,⟨Z3397,(R Z7089 u88 88),Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3684,Z7331,(R u1 Z40 1)⟩,⟨Z965,Z4766,Z965,Z965⟩,⟨(R u102 Z1901 102),Z5485,(R u102 Z1901 102),(R u102 Z1901 102)⟩,⟨Z2912,(R Z6662 u116 116),Z2912,Z2912⟩⟩,⟨⟨(R (R Z272 u22 22) u38 38),Z3863,(R Z7516 u88 88),(R (R Z272 u22 22) u38 38)⟩,⟨Z1201,(R (R (R Z4921 u22 22) u76 76) u86 86),Z1201,Z1201⟩,⟨Z2144,(R Z5851 u106 106),Z2144,Z2144⟩,⟨Z3113,(R Z6815 u116 116),Z3113,Z3113⟩⟩,⟨⟨(R u26 Z471 26),(R Z4164 u106 106),(R Z7609 u116 116),(R u26 Z471 26)⟩,⟨Z1403,(R (R Z5086 u22 22) u86 86),Z1403,Z1403⟩,⟨(R u102 Z2383 102),Z6150,(R u102 Z2383 102),(R u102 Z2383 102)⟩,⟨(R u127 Z3249 127),(R Z6964 u104 104),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨Z708,(R Z4486 u106 106),(R Z7724 u116 116),Z708⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5300,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨Z2669,Z6450,Z2669,Z2669⟩,⟨Z3463,Z7108,Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3715,(R Z7385 u116 116),(R u1 Z104 1)⟩,⟨(R u18 Z985 18),(R (R Z4791 u22 22) u86 86),(R u18 Z985 18),(R u18 Z985 18)⟩,⟨(R (R u102 Z1972 102) u104 104),Z5630,(R (R u102 Z1972 102) u104 104),(R (R u102 Z1972 102) u104 104)⟩,⟨(R u26 Z2972 26),(R Z6706 u116 116),(R u26 Z2972 26),(R u26 Z2972 26)⟩⟩,⟨⟨(R u79 Z334 79),Z3886,(R (R Z7536 u88 88) u116 116),(R u79 Z334 79)⟩,⟨(R u26 (R u18 Z1290 18) 26),(R (R (R Z4947 u22 22) u76 76) u86 86),(R u26 (R u18 Z1290 18) 26),(R u26 (R u18 Z1290 18) 26)⟩,⟨Z2191,Z5990,Z2191,Z2191⟩,⟨(R u127 Z3154 127),Z6842,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u15 Z518 15),(R Z4226 u106 106),(R Z7640 u116 116),(R u15 Z518 15)⟩,⟨(R (R Z1441 u76 76) u90 90),Z5145,(R (R Z1441 u76 76) u90 90),(R (R Z1441 u76 76) u90 90)⟩,⟨(R u49 Z2518 49),(R Z6294 u88 88),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u63 Z3273 63),(R Z6989 u116 116),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u15 Z730 15),Z4550,Z7755,(R u15 Z730 15)⟩,⟨Z1655,(R (R Z5326 u22 22) u86 86),Z1655,Z1655⟩,⟨(R u113 Z2739 113),(R Z6542 u104 104),(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3540,(R Z7125 u116 116),Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3745,Z7424,(R Z164 u36 36)⟩,⟨(R (R Z1046 u17 17) u22 22),Z4835,(R (R Z1046 u17 17) u22 22),(R (R Z1046 u17 17) u22 22)⟩,⟨(R (R Z2025 u104 104) u111 111),(R Z5736 u106 106),(R (R Z2025 u104 104) u111 111),(R (R Z2025 u104 104) u111 111)⟩,⟨(R u63 Z3025 63),Z6737,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨Z369,(R Z4050 u76 76),(R Z7555 u88 88),Z369⟩,⟨(R u26 Z1311 26),(R Z5010 u76 76),(R u26 Z1311 26),(R u26 Z1311 26)⟩,⟨(R (R Z2264 u36 36) u48 48),Z6027,(R (R Z2264 u36 36) u48 48),(R (R Z2264 u36 36) u48 48)⟩,⟨Z3201,(R Z6882 u116 116),Z3201,Z3201⟩⟩,⟨⟨Z618,(R (R Z4282 u22 22) u86 86),(R Z7668 u104 104),Z618⟩,⟨Z1481,(R (R Z5197 u22 22) u86 86),Z1481,Z1481⟩,⟨(R u113 Z2539 113),(R Z6362 u88 88),(R u113 Z2539 113),(R u113 Z2539 113)⟩,⟨Z3322,(R Z7054 u88 88),Z3322,Z3322⟩⟩,⟨⟨(R u79 Z752 79),(R Z4670 u106 106),Z7804,(R u79 Z752 79)⟩,⟨(R Z1737 u38 38),(R (R Z5367 u22 22) u86 86),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u102 Z2793 102),Z6583,(R u102 Z2793 102),(R u102 Z2793 102)⟩,⟨Z3591,(R Z7154 u104 104),Z3591,Z3591⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3645,(R (R Z7313 u88 88) u104 104),(R u65 Z26 65)⟩,⟨Z917,(R Z4738 u76 76),Z7842,Z917⟩,⟨(R (R u100 Z1866 100) u104 104),(R (R Z5415 u22 22) u86 86),(R (R u100 Z1866 100) u104 104),(R (R u100 Z1866 100) u104 104)⟩,⟨Z2872,(R Z6634 u104 104),Z2872,Z2872⟩⟩,⟨⟨(R u65 Z226 65),Z3826,(R Z7504 u88 88),(R u65 Z226 65)⟩,⟨(R Z1176 u88 88),Z4897,(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨(R Z2130 u106 106),Z5829,(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨Z3091,(R Z6794 u88 88),Z3091,Z3091⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4126 u22 22) u86 86),Z7584,(R u65 Z434 65)⟩,⟨Z1390,Z5067,Z1390,Z1390⟩,⟨Z2348,Z6095,Z2348,Z2348⟩,⟨Z3228,(R Z6946 u88 88),Z3228,Z3228⟩⟩,⟨⟨Z689,Z4422,(R Z7698 u104 104),Z689⟩,⟨Z1529,Z5266,Z1529,Z1529⟩,⟨(R u49 Z2597 49),Z6411,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3433,(R Z7093 u88 88),Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3691,Z7348,(R u1 Z44 1)⟩,⟨Z970,Z4771,Z970,Z970⟩,⟨Z1923,Z5494,Z1923,Z1923⟩,⟨Z2935,Z6671,Z2935,Z2935⟩⟩,⟨⟨(R u102 Z282 102),Z3873,(R Z7520 u88 88),(R u102 Z282 102)⟩,⟨(R Z1206 u22 22),(R (R Z4930 u76 76) u106 106),(R Z1206 u22 22),(R Z1206 u22 22)⟩,⟨Z2148,Z5856,Z2148,Z2148⟩,⟨Z3120,(R Z6822 u104 104),Z3120,Z3120⟩⟩,⟨⟨(R u26 Z475 26),Z4172,(R Z7614 u104 104),(R u26 Z475 26)⟩,⟨(R u26 Z1407 26),Z5096,(R u26 Z1407 26),(R u26 Z1407 26)⟩,⟨(R u102 Z2394 102),(R Z6159 u116 116),(R u102 Z2394 102),(R u102 Z2394 102)⟩,⟨(R u127 Z3254 127),(R Z6975 u104 104),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z713,Z4496,Z7732,Z713⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5310,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R Z2673 u36 36),Z6490,(R Z2673 u36 36),(R Z2673 u36 36)⟩,⟨Z3489,Z7113,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3722,(R Z7395 u116 116),(R u65 Z117 65)⟩,⟨Z990,(R (R Z4796 u22 22) u86 86),Z990,Z990⟩,⟨(R (R u102 Z1976 102) u104 104),Z5662,(R (R u102 Z1976 102) u104 104),(R (R u102 Z1976 102) u104 104)⟩,⟨(R u26 Z2984 26),Z6716,(R u26 Z2984 26),(R u26 Z2984 26)⟩⟩,⟨⟨(R u79 Z343 79),(R (R Z3986 u22 22) u86 86),(R (R Z7543 u88 88) u116 116),(R u79 Z343 79)⟩,⟨(R u26 (R u18 Z1296 18) 26),(R Z4955 u76 76),(R u26 (R u18 Z1296 18) 26),(R u26 (R u18 Z1296 18) 26)⟩,⟨Z2230,Z5998,Z2230,Z2230⟩,⟨(R u127 Z3165 127),Z6862,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u79 Z551 79),Z4235,Z7646,(R u79 Z551 79)⟩,⟨(R Z1445 u76 76),Z5166,(R Z1445 u76 76),(R Z1445 u76 76)⟩,⟨(R u113 Z2527 113),Z6311,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u127 Z3294 127),(R Z6994 u104 104),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨(R u15 Z734 15),Z4628,(R Z7760 u116 116),(R u15 Z734 15)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5347 u22 22) u86 86),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2753,Z6551,Z2753,Z2753⟩,⟨Z3547,(R Z7130 u104 104),Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u100 Z174 100),Z3763,Z7445,(R u100 Z174 100)⟩,⟨Z1065,Z4853,Z1065,Z1065⟩,⟨Z2040,Z5741,Z2040,Z2040⟩,⟨(R u63 Z3037 63),Z6744,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨Z375,(R (R (R Z4060 u22 22) u76 76) u86 86),(R Z7559 u88 88),Z375⟩,⟨Z1350,(R Z5031 u76 76),Z1350,Z1350⟩,⟨(R u112 (R u100 Z2285 100) 112),(R Z6046 u88 88),(R u112 (R u100 Z2285 100) 112),(R u112 (R u100 Z2285 100) 112)⟩,⟨Z3210,Z6890,Z3210,Z3210⟩⟩,⟨⟨(R u15 Z630 15),(R (R (R Z4288 u22 22) u86 86) u106 106),(R Z7672 u104 104),(R u15 Z630 15)⟩,⟨Z1494,(R (R Z5203 u22 22) u86 86),Z1494,Z1494⟩,⟨(R u49 Z2543 49),(R Z6370 u88 88),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3327,(R Z7065 u116 116),Z3327,Z3327⟩⟩,⟨⟨(R u15 Z759 15),Z4676,(R Z7818 u104 104),(R u15 Z759 15)⟩,⟨Z1783,(R (R Z5372 u22 22) u86 86),Z1783,Z1783⟩,⟨(R u63 Z2814 63),Z6594,(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3613,Z7159,Z3613,Z3613⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3618,(R Z7170 u116 116),(R u1 Z4 1)⟩,⟨(R u15 Z766 15),Z4698,(R Z7826 u104 104),(R u15 Z766 15)⟩,⟨(R u100 Z1796 100),(R (R Z5395 u22 22) u86 86),(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨(R u127 Z2840 127),(R Z6603 u104 104),(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R Z188 u76 76),Z3793,(R Z7490 u88 88),(R Z188 u76 76)⟩,⟨Z1075,Z4877,Z1075,Z1075⟩,⟨(R (R (R Z2056 u36 36) u38 38) u48 48),Z5751,(R (R (R Z2056 u36 36) u38 38) u48 48),(R (R (R Z2056 u36 36) u38 38) u48 48)⟩,⟨(R u127 Z3056 127),Z6768,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R Z400 u88 88),(R Z4092 u76 76),(R (R Z7564 u88 88) u116 116),(R Z400 u88 88)⟩,⟨Z1363,(R (R Z5040 u76 76) u106 106),Z1363,Z1363⟩,⟨Z2316,Z6067,Z2316,Z2316⟩,⟨Z3216,(R Z6898 u116 116),Z3216,Z3216⟩⟩,⟨⟨(R u79 Z646 79),(R (R Z4302 u22 22) u86 86),Z7680,(R u79 Z646 79)⟩,⟨Z1500,Z5216,Z1500,Z1500⟩,⟨(R u49 (R u18 Z2548 18) 49),(R Z6379 u88 88),(R u49 (R u18 Z2548 18) 49),(R u49 (R u18 Z2548 18) 49)⟩,⟨Z3372,(R Z7082 u88 88),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3663,(R Z7318 u88 88),(R u65 Z31 65)⟩,⟨Z949,(R Z4750 u76 76),Z949,Z949⟩,⟨Z1871,Z5438,Z1871,Z1871⟩,⟨Z2884,(R (R Z6643 u104 104) u116 116),Z2884,Z2884⟩⟩,⟨⟨(R u65 Z239 65),Z3847,(R (R Z7509 u88 88) u116 116),(R u65 Z239 65)⟩,⟨Z1188,(R Z4906 u76 76),Z1188,Z1188⟩,⟨Z2137,Z5837,Z2137,Z2137⟩,⟨Z3096,(R Z6802 u88 88),Z3096,Z3096⟩⟩,⟨⟨(R u65 Z447 65),Z4142,Z7592,(R u65 Z447 65)⟩,⟨(R u26 Z1396 26),(R (R Z5076 u22 22) u86 86),(R u26 Z1396 26),(R u26 Z1396 26)⟩,⟨(R (R Z2369 u38 38) u48 48),Z6121,(R (R Z2369 u38 38) u48 48),(R (R Z2369 u38 38) u48 48)⟩,⟨(R u63 Z3235 63),(R Z6951 u88 88),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨Z695,Z4458,(R Z7713 u104 104),Z695⟩,⟨(R Z1549 u90 90),Z5290,(R Z1549 u90 90),(R Z1549 u90 90)⟩,⟨(R u113 Z2633 113),(R Z6423 u104 104),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3451,Z7099,Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3699,(R Z7359 u116 116),(R u65 Z66 65)⟩,⟨Z977,Z4781,Z977,Z977⟩,⟨(R u102 Z1959 102),Z5506,(R u102 Z1959 102),(R u102 Z1959 102)⟩,⟨(R u113 Z2952 113),Z6686,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R Z294 u86 86),Z3879,(R Z7525 u88 88),(R Z294 u86 86)⟩,⟨Z1274,(R (R (R Z4937 u22 22) u76 76) u86 86),Z1274,Z1274⟩,⟨Z2153,Z5955,Z2153,Z2153⟩,⟨(R u63 Z3125 63),Z6829,(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨(R (R (R Z508 u76 76) u90 90) u106 106),Z4186,(R Z7630 u116 116),(R (R (R Z508 u76 76) u90 90) u106 106)⟩,⟨Z1412,Z5125,Z1412,Z1412⟩,⟨(R u112 (R (R Z2502 u104 104) u111 111) 112),Z6234,(R u112 (R (R Z2502 u104 104) u111 111) 112),(R u112 (R (R Z2502 u104 104) u111 111) 112)⟩,⟨(R u127 (R Z3263 u111 111) 127),Z6982,(R u127 (R Z3263 u111 111) 127),(R u127 (R Z3263 u111 111) 127)⟩⟩,⟨⟨Z719,Z4522,(R Z7745 u116 116),Z719⟩,⟨Z1629,(R (R Z5316 u22 22) u86 86),Z1629,Z1629⟩,⟨(R u49 Z2707 49),Z6510,(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3498,Z7118,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3729,(R Z7400 u88 88),(R u65 Z129 65)⟩,⟨(R (R Z1020 u82 82) u116 116),(R Z4806 u106 106),(R (R Z1020 u82 82) u116 116),(R (R Z1020 u82 82) u116 116)⟩,⟨Z2001,Z5727,Z2001,Z2001⟩,⟨(R Z3013 u90 90),(R Z6728 u116 116),(R Z3013 u90 90),(R Z3013 u90 90)⟩⟩,⟨⟨Z356,(R Z4022 u106 106),(R (R Z7548 u88 88) u104 104),Z356⟩,⟨(R u26 (R u18 Z1302 18) 26),(R Z4983 u76 76),(R u26 (R u18 Z1302 18) 26),(R u26 (R u18 Z1302 18) 26)⟩,⟨(R Z2241 u111 111),Z6015,(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨Z3194,Z6869,Z3194,Z3194⟩⟩,⟨⟨Z580,(R (R Z4256 u22 22) u86 86),Z7651,Z580⟩,⟨Z1465,(R Z5175 u106 106),Z1465,Z1465⟩,⟨(R u113 Z2532 113),Z6330,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨(R u127 Z3299 127),(R Z7018 u104 104),(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩,⟨⟨(R u79 Z743 79),Z4648,(R Z7766 u116 116),(R u79 Z743 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5355 u22 22) u86 86),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R (R Z2776 u22 22) u38 38),Z6563,(R (R Z2776 u22 22) u38 38),(R (R Z2776 u22 22) u38 38)⟩,⟨Z3572,Z7136,Z3572,Z3572⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3633,(R Z7304 u116 116),(R u65 Z19 65)⟩,⟨(R u79 Z792 79),Z4728,(R Z7832 u104 104),(R u79 Z792 79)⟩,⟨(R u100 Z1800 100),(R (R (R Z5402 u22 22) u86 86) u106 106),(R u100 Z1800 100),(R u100 Z1800 100)⟩,⟨(R u127 Z2849 127),Z6615,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u1 Z200 1),Z3800,(R Z7496 u88 88),(R u1 Z200 1)⟩,⟨Z1153,(R Z4886 u106 106),Z1153,Z1153⟩,⟨Z2105,(R Z5820 u106 106),Z2105,Z2105⟩,⟨(R u127 Z3063 127),(R Z6776 u116 116),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R (R Z404 u88 88) u104 104),(R Z4102 u76 76),(R Z7571 u104 104),(R (R Z404 u88 88) u104 104)⟩,⟨Z1370,(R Z5046 u76 76),Z1370,Z1370⟩,⟨Z2327,(R Z6075 u104 104),Z2327,Z2327⟩,⟨Z3221,Z6922,Z3221,Z3221⟩⟩,⟨⟨(R u79 Z657 79),(R (R Z4308 u22 22) u86 86),Z7687,(R u79 Z657 79)⟩,⟨(R u26 Z1506 26),Z5239,(R u26 Z1506 26),(R u26 Z1506 26)⟩,⟨(R u113 Z2572 113),(R (R Z6391 u88 88) u116 116),(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3380,(R Z7086 u88 88),Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3670,Z7323,(R u1 Z36 1)⟩,⟨Z960,Z4757,Z960,Z960⟩,⟨(R Z1896 u38 38),Z5458,(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R (R Z2909 u88 88) u104 104),(R Z6651 u104 104),(R (R Z2909 u88 88) u104 104),(R (R Z2909 u88 88) u104 104)⟩⟩,⟨⟨Z258,Z3860,(R Z7513 u88 88),Z258⟩,⟨Z1192,(R (R Z4914 u76 76) u106 106),Z1192,Z1192⟩,⟨Z2141,(R Z5842 u106 106),Z2141,Z2141⟩,⟨Z3107,Z6806,Z3107,Z3107⟩⟩,⟨⟨Z455,Z4158,(R Z7598 u104 104),Z455⟩,⟨Z1400,(R (R Z5082 u22 22) u86 86),Z1400,Z1400⟩,⟨(R u112 Z2377 112),Z6139,(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨(R u63 Z3242 63),(R Z6957 u88 88),(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨Z703,Z4468,(R Z7717 u104 104),Z703⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z5296 u106 106),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R Z2645 u116 116),(R Z6438 u116 116),(R Z2645 u116 116),(R Z2645 u116 116)⟩,⟨Z3458,Z7105,Z3458,Z3458⟩⟩⟩,⟨⟨⟨Z88,Z3707,(R Z7374 u116 116),Z88⟩,⟨(R u18 Z982 18),(R (R Z4786 u22 22) u86 86),(R u18 Z982 18),(R u18 Z982 18)⟩,⟨(R u102 Z1969 102),(R Z5601 u106 106),(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨(R u113 Z2958 113),Z6699,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u15 Z320 15),Z3883,(R Z7529 u88 88),(R u15 Z320 15)⟩,⟨(R Z1285 u90 90),(R (R (R Z4944 u22 22) u76 76) u86 86),(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨Z2159,Z5978,Z2159,Z2159⟩,⟨(R u127 Z3151 127),(R Z6836 u116 116),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨Z512,(R (R Z4192 u22 22) u86 86),Z7634,Z512⟩,⟨Z1427,Z5140,Z1427,Z1427⟩,⟨(R u49 Z2509 49),Z6262,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u63 Z3268 63),Z6986,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨Z723,Z4542,(R Z7752 u104 104),Z723⟩,⟨Z1645,(R (R Z5322 u22 22) u86 86),Z1645,Z1645⟩,⟨(R u113 Z2732 113),Z6534,(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3524,Z7122,Z3524,Z3524⟩⟩⟩,⟨⟨⟨Z146,Z3739,(R Z7410 u88 88),Z146⟩,⟨Z1038,Z4811,Z1038,Z1038⟩,⟨Z2016,(R Z5732 u106 106),Z2016,Z2016⟩,⟨(R (R Z3017 u90 90) u106 106),(R Z6734 u88 88),(R (R Z3017 u90 90) u106 106),(R (R Z3017 u90 90) u106 106)⟩⟩,⟨⟨Z365,Z4042,(R Z7552 u88 88),Z365⟩,⟨(R u26 (R u18 Z1306 18) 26),(R Z5006 u76 76),(R u26 (R u18 Z1306 18) 26),(R u26 (R u18 Z1306 18) 26)⟩,⟨Z2252,Z6023,Z2252,Z2252⟩,⟨Z3198,(R Z6878 u116 116),Z3198,Z3198⟩⟩,⟨⟨Z589,(R (R Z4268 u22 22) u86 86),Z7662,Z589⟩,⟨Z1478,(R (R Z5193 u22 22) u86 86),Z1478,Z1478⟩,⟨(R u113 Z2536 113),(R Z6350 u88 88),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3319,Z7026,Z3319,Z3319⟩⟩,⟨⟨(R u79 Z748 79),(R Z4662 u106 106),Z7786,(R u79 Z748 79)⟩,⟨(R (R Z1733 u36 36) u38 38),(R (R Z5362 u22 22) u86 86),(R (R Z1733 u36 36) u38 38),(R (R Z1733 u36 36) u38 38)⟩,⟨(R u102 Z2782 102),Z6571,(R u102 Z2782 102),(R u102 Z2782 102)⟩,⟨Z3578,(R Z7149 u116 116),Z3578,Z3578⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3641,(R Z7310 u88 88),(R u65 Z23 65)⟩,⟨(R u113 (R u65 Z856 65) 113),(R Z4734 u76 76),Z7838,(R u113 (R u65 Z856 65) 113)⟩,⟨(R u100 Z1853 100),(R (R Z5409 u22 22) u86 86),(R u100 Z1853 100),(R u100 Z1853 100)⟩,⟨Z2859,Z6627,Z2859,Z2859⟩⟩,⟨⟨(R u1 Z213 1),Z3814,(R Z7501 u88 88),(R u1 Z213 1)⟩,⟨Z1168,Z4891,Z1168,Z1168⟩,⟨Z2122,Z5825,Z2122,Z2122⟩,⟨Z3085,(R Z6790 u116 116),Z3085,Z3085⟩⟩,⟨⟨(R u1 Z415 1),(R Z4118 u76 76),Z7578,(R u1 Z415 1)⟩,⟨Z1382,(R (R Z5057 u22 22) u86 86),Z1382,Z1382⟩,⟨(R Z2344 u111 111),Z6087,(R Z2344 u111 111),(R Z2344 u111 111)⟩,⟨Z3225,Z6936,Z3225,Z3225⟩⟩,⟨⟨Z669,Z4363,(R Z7694 u116 116),Z669⟩,⟨(R u26 Z1513 26),(R Z5261 u106 106),(R u26 Z1513 26),(R u26 Z1513 26)⟩,⟨Z2594,(R Z6399 u88 88),Z2594,Z2594⟩,⟨Z3399,(R Z7090 u88 88),Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z41 1) 18),Z3686,(R Z7336 u104 104),(R u18 (R u1 Z41 1) 18)⟩,⟨Z966,Z4767,Z966,Z966⟩,⟨(R u102 Z1905 102),Z5486,(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R u49 Z2920 49),(R Z6663 u116 116),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R (R Z273 u22 22) u38 38),Z3864,(R Z7517 u88 88),(R (R Z273 u22 22) u38 38)⟩,⟨Z1202,(R Z4922 u76 76),Z1202,Z1202⟩,⟨Z2145,(R Z5852 u106 106),Z2145,Z2145⟩,⟨Z3116,Z6817,Z3116,Z3116⟩⟩,⟨⟨Z472,Z4166,Z7611,Z472⟩,⟨Z1404,(R (R Z5087 u22 22) u86 86),Z1404,Z1404⟩,⟨(R u112 (R u102 Z2388 102) 112),Z6151,(R u112 (R u102 Z2388 102) 112),(R u112 (R u102 Z2388 102) 112)⟩,⟨(R u127 Z3250 127),(R Z6968 u116 116),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨Z709,(R Z4488 u106 106),Z7725,Z709⟩,⟨(R u127 (R u79 Z1589 79) 127),Z5301,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R Z2670 u36 36),Z6454,(R Z2670 u36 36),(R Z2670 u36 36)⟩,⟨Z3465,Z7109,Z3465,Z3465⟩⟩⟩,⟨⟨⟨Z113,Z3716,Z7387,Z113⟩,⟨(R u18 Z986 18),(R (R (R Z4792 u22 22) u86 86) u106 106),(R u18 Z986 18),(R u18 Z986 18)⟩,⟨(R (R u102 Z1973 102) u104 104),Z5640,(R (R u102 Z1973 102) u104 104),(R (R u102 Z1973 102) u104 104)⟩,⟨Z2977,(R Z6707 u116 116),Z2977,Z2977⟩⟩,⟨⟨(R u79 Z335 79),(R Z3974 u76 76),(R Z7537 u88 88),(R u79 Z335 79)⟩,⟨(R u26 Z1291 26),(R (R (R Z4949 u22 22) u76 76) u86 86),(R u26 Z1291 26),(R u26 Z1291 26)⟩,⟨Z2212,Z5991,Z2212,Z2212⟩,⟨(R u127 Z3162 127),Z6843,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u15 Z519 15),(R Z4228 u106 106),Z7641,(R u15 Z519 15)⟩,⟨(R Z1442 u90 90),Z5146,(R Z1442 u90 90),(R Z1442 u90 90)⟩,⟨(R u49 (R Z2524 u17 17) 49),Z6298,(R u49 (R Z2524 u17 17) 49),(R u49 (R Z2524 u17 17) 49)⟩,⟨(R u127 Z3291 127),Z6990,(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R u15 Z731 15),(R Z4622 u106 106),(R Z7756 u116 116),(R u15 Z731 15)⟩,⟨(R Z1656 u88 88),(R (R Z5341 u22 22) u86 86),(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨(R u113 Z2743 113),(R Z6543 u104 104),(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3542,Z7126,Z3542,Z3542⟩⟩⟩,⟨⟨⟨(R Z165 u36 36),Z3746,(R Z7427 u104 104),(R Z165 u36 36)⟩,⟨(R (R Z1048 u17 17) u22 22),Z4836,(R (R Z1048 u17 17) u22 22),(R (R Z1048 u17 17) u22 22)⟩,⟨(R (R Z2027 u104 104) u111 111),(R Z5737 u106 106),(R (R Z2027 u104 104) u111 111),(R (R Z2027 u104 104) u111 111)⟩,⟨(R u63 Z3030 63),Z6738,(R u63 Z3030 63),(R u63 Z3030 63)⟩⟩,⟨⟨Z372,(R Z4052 u76 76),(R Z7556 u88 88),Z372⟩,⟨Z1341,(R Z5011 u76 76),Z1341,Z1341⟩,⟨(R u112 (R u100 Z2273 100) 112),Z6031,(R u112 (R u100 Z2273 100) 112),(R u112 (R u100 Z2273 100) 112)⟩,⟨Z3203,(R Z6887 u88 88),Z3203,Z3203⟩⟩,⟨⟨(R u15 Z619 15),(R (R Z4284 u22 22) u86 86),(R Z7669 u104 104),(R u15 Z619 15)⟩,⟨Z1482,(R (R Z5200 u22 22) u86 86),Z1482,Z1482⟩,⟨(R u113 Z2540 113),(R Z6363 u88 88),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3324,Z7057,Z3324,Z3324⟩⟩,⟨⟨(R u79 Z754 79),(R Z4671 u106 106),Z7807,(R u79 Z754 79)⟩,⟨(R u102 (R u100 Z1750 100) 102),(R (R Z5368 u22 22) u86 86),(R u102 (R u100 Z1750 100) 102),(R u102 (R u100 Z1750 100) 102)⟩,⟨(R u102 Z2796 102),Z6587,(R u102 Z2796 102),(R u102 Z2796 102)⟩,⟨Z3593,(R (R Z7155 u104 104) u116 116),Z3593,Z3593⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3647,(R Z7314 u88 88),(R u65 Z27 65)⟩,⟨Z922,(R Z4740 u76 76),Z7845,Z922⟩,⟨(R (R (R u100 Z1867 100) u104 104) u116 116),(R (R Z5416 u22 22) u86 86),(R (R (R u100 Z1867 100) u104 104) u116 116),(R (R (R u100 Z1867 100) u104 104) u116 116)⟩,⟨Z2875,(R Z6635 u104 104),Z2875,Z2875⟩⟩,⟨⟨(R u65 Z227 65),Z3829,(R (R Z7505 u88 88) u104 104),(R u65 Z227 65)⟩,⟨(R Z1177 u88 88),Z4901,(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨(R Z2131 u106 106),Z5830,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨Z3092,(R Z6795 u88 88),Z3092,Z3092⟩⟩,⟨⟨(R u65 Z437 65),(R (R Z4127 u22 22) u86 86),(R Z7585 u116 116),(R u65 Z437 65)⟩,⟨Z1392,Z5068,Z1392,Z1392⟩,⟨Z2354,Z6099,Z2354,Z2354⟩,⟨Z3229,(R Z6947 u88 88),Z3229,Z3229⟩⟩,⟨⟨Z690,Z4438,Z7700,Z690⟩,⟨Z1530,Z5267,Z1530,Z1530⟩,⟨(R u49 Z2598 49),Z6414,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3434,(R Z7094 u88 88),Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z45 1) 18),Z3692,(R Z7350 u116 116),(R u18 (R u1 Z45 1) 18)⟩,⟨(R u18 Z971 18),Z4773,(R u18 Z971 18),(R u18 Z971 18)⟩,⟨(R u102 Z1955 102),Z5496,(R u102 Z1955 102),(R u102 Z1955 102)⟩,⟨(R u113 Z2940 113),Z6675,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨Z284,Z3874,(R Z7521 u88 88),Z284⟩,⟨(R Z1208 u22 22),(R Z4931 u76 76),(R Z1208 u22 22),(R Z1208 u22 22)⟩,⟨Z2149,Z5860,Z2149,Z2149⟩,⟨(R Z3121 u116 116),Z6824,(R Z3121 u116 116),(R Z3121 u116 116)⟩⟩,⟨⟨(R u26 Z478 26),Z4178,(R (R Z7615 u104 104) u116 116),(R u26 Z478 26)⟩,⟨(R u26 Z1408 26),Z5097,(R u26 Z1408 26),(R u26 Z1408 26)⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6162,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u127 Z3256 127),Z6977,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨Z714,Z4502,(R Z7734 u104 104),Z714⟩,⟨Z1606,Z5311,Z1606,Z1606⟩,⟨Z2700,Z6494,Z2700,Z2700⟩,⟨Z3491,Z7114,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3724,(R Z7396 u116 116),(R u65 Z118 65)⟩,⟨Z1004,(R (R Z4797 u22 22) u86 86),Z1004,Z1004⟩,⟨Z1977,Z5693,Z1977,Z1977⟩,⟨Z2986,(R Z6717 u88 88),Z2986,Z2986⟩⟩,⟨⟨(R u79 Z344 79),(R (R Z3988 u22 22) u86 86),(R Z7544 u88 88),(R u79 Z344 79)⟩,⟨(R u26 (R u18 Z1297 18) 26),(R Z4961 u76 76),(R u26 (R u18 Z1297 18) 26),(R u26 (R u18 Z1297 18) 26)⟩,⟨(R Z2236 u111 111),Z5999,(R Z2236 u111 111),(R Z2236 u111 111)⟩,⟨(R u127 Z3166 127),(R Z6864 u104 104),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u79 Z555 79),Z4242,Z7647,(R u79 Z555 79)⟩,⟨(R (R Z1446 u76 76) u90 90),Z5167,(R (R Z1446 u76 76) u90 90),(R (R Z1446 u76 76) u90 90)⟩,⟨(R u113 Z2528 113),Z6314,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u127 Z3295 127),Z6995,(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨(R u15 Z735 15),Z4630,Z7761,(R u15 Z735 15)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5349 u22 22) u86 86),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2755,Z6555,Z2755,Z2755⟩,⟨Z3551,Z7131,Z3551,Z3551⟩⟩⟩,⟨⟨⟨(R u100 Z177 100),Z3765,(R Z7446 u104 104),(R u100 Z177 100)⟩,⟨(R Z1070 u86 86),Z4854,(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨(R (R (R Z2051 u36 36) u38 38) u48 48),Z5742,(R (R (R Z2051 u36 36) u38 38) u48 48),(R (R (R Z2051 u36 36) u38 38) u48 48)⟩,⟨(R u127 Z3045 127),(R Z6745 u116 116),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨Z377,(R Z4074 u76 76),(R Z7560 u88 88),Z377⟩,⟨Z1355,(R Z5033 u76 76),Z1355,Z1355⟩,⟨Z2295,(R Z6047 u88 88),Z2295,Z2295⟩,⟨Z3211,Z6891,Z3211,Z3211⟩⟩,⟨⟨(R u15 Z632 15),(R (R Z4290 u22 22) u86 86),Z7674,(R u15 Z632 15)⟩,⟨Z1495,(R (R Z5205 u22 22) u86 86),Z1495,Z1495⟩,⟨(R u49 Z2544 49),(R Z6371 u88 88),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3345,Z7067,Z3345,Z3345⟩⟩,⟨⟨(R u15 Z760 15),Z4682,(R Z7819 u104 104),(R u15 Z760 15)⟩,⟨(R Z1786 u36 36),(R (R (R Z5390 u22 22) u86 86) u106 106),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u63 Z2815 63),Z6595,(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3614,(R Z7160 u116 116),Z3614,Z3614⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3619,(R Z7171 u116 116),(R u1 Z7 1)⟩,⟨(R u79 Z786 79),Z4708,(R Z7829 u104 104),(R u79 Z786 79)⟩,⟨(R u100 Z1797 100),(R (R (R Z5397 u22 22) u86 86) u106 106),(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨(R u127 Z2841 127),Z6607,(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨Z194,Z3794,(R Z7491 u88 88),Z194⟩,⟨Z1129,Z4878,Z1129,Z1129⟩,⟨Z2083,Z5752,Z2083,Z2083⟩,⟨(R u127 Z3057 127),Z6769,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R Z401 u104 104),(R (R Z4096 u76 76) u106 106),(R (R Z7565 u88 88) u116 116),(R Z401 u104 104)⟩,⟨Z1364,(R (R Z5041 u76 76) u106 106),Z1364,Z1364⟩,⟨Z2318,Z6070,Z2318,Z2318⟩,⟨Z3218,Z6899,Z3218,Z3218⟩⟩,⟨⟨(R u79 Z647 79),(R (R Z4303 u22 22) u86 86),(R Z7682 u116 116),(R u79 Z647 79)⟩,⟨(R u26 Z1501 26),Z5219,(R u26 Z1501 26),(R u26 Z1501 26)⟩,⟨(R u49 Z2549 49),(R Z6382 u88 88),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3373,(R Z7083 u88 88),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3665,(R Z7319 u88 88),(R u65 Z32 65)⟩,⟨Z950,Z4751,Z950,Z950⟩,⟨(R Z1892 u38 38),Z5440,(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R (R Z2906 u104 104) u116 116),(R Z6646 u104 104),(R (R Z2906 u104 104) u116 116),(R (R Z2906 u104 104) u116 116)⟩⟩,⟨⟨Z244,Z3854,(R Z7510 u88 88),Z244⟩,⟨Z1189,(R Z4908 u76 76),Z1189,Z1189⟩,⟨Z2138,(R Z5838 u106 106),Z2138,Z2138⟩,⟨Z3097,(R (R Z6803 u88 88) u116 116),Z3097,Z3097⟩⟩,⟨⟨(R u65 Z449 65),Z4144,(R Z7594 u116 116),(R u65 Z449 65)⟩,⟨(R u26 Z1397 26),(R (R Z5077 u22 22) u86 86),(R u26 Z1397 26),(R u26 Z1397 26)⟩,⟨(R (R Z2370 u38 38) u48 48),Z6123,(R (R Z2370 u38 38) u48 48),(R (R Z2370 u38 38) u48 48)⟩,⟨(R u63 Z3237 63),(R (R Z6952 u88 88) u104 104),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨Z696,Z4462,(R Z7714 u104 104),Z696⟩,⟨(R Z1550 u86 86),(R Z5292 u106 106),(R Z1550 u86 86),(R Z1550 u86 86)⟩,⟨(R u113 Z2634 113),Z6426,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3452,(R Z7100 u104 104),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3701,Z7360,(R u65 Z68 65)⟩,⟨Z979,Z4782,Z979,Z979⟩,⟨(R u102 Z1960 102),Z5507,(R u102 Z1960 102),(R u102 Z1960 102)⟩,⟨(R u113 Z2953 113),Z6687,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨Z300,Z3880,(R Z7526 u88 88),Z300⟩,⟨Z1280,(R (R (R Z4939 u22 22) u76 76) u86 86),Z1280,Z1280⟩,⟨Z2154,Z5970,Z2154,Z2154⟩,⟨(R u63 Z3127 63),Z6830,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R (R (R Z509 u76 76) u90 90) u106 106),Z4188,(R Z7631 u116 116),(R (R (R Z509 u76 76) u90 90) u106 106)⟩,⟨Z1413,Z5127,Z1413,Z1413⟩,⟨(R u112 (R Z2503 u111 111) 112),Z6242,(R u112 (R Z2503 u111 111) 112),(R u112 (R Z2503 u111 111) 112)⟩,⟨Z3264,Z6983,Z3264,Z3264⟩⟩,⟨⟨Z720,(R Z4526 u106 106),Z7747,Z720⟩,⟨Z1630,(R (R Z5319 u22 22) u86 86),Z1630,Z1630⟩,⟨(R u49 Z2719 49),Z6514,(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3500,Z7119,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3733,(R Z7401 u88 88),(R u65 Z130 65)⟩,⟨(R (R Z1021 u88 88) u116 116),Z4807,(R (R Z1021 u88 88) u116 116),(R (R Z1021 u88 88) u116 116)⟩,⟨Z2002,Z5729,Z2002,Z2002⟩,⟨(R (R Z3014 u90 90) u106 106),Z6729,(R (R Z3014 u90 90) u106 106),(R (R Z3014 u90 90) u106 106)⟩⟩,⟨⟨Z359,Z4026,(R (R (R Z7549 u88 88) u104 104) u116 116),Z359⟩,⟨(R u26 (R u18 Z1303 18) 26),(R Z4988 u76 76),(R u26 (R u18 Z1303 18) 26),(R u26 (R u18 Z1303 18) 26)⟩,⟨Z2242,(R Z6018 u116 116),Z2242,Z2242⟩,⟨Z3195,Z6870,Z3195,Z3195⟩⟩,⟨⟨Z586,(R (R Z4262 u22 22) u86 86),(R Z7653 u104 104),Z586⟩,⟨Z1467,(R Z5176 u106 106),Z1467,Z1467⟩,⟨(R u113 Z2533 113),Z6331,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨(R u127 (R u112 Z3300 112) 127),(R Z7020 u104 104),(R u127 (R u112 Z3300 112) 127),(R u127 (R u112 Z3300 112) 127)⟩⟩,⟨⟨(R u79 Z744 79),(R Z4650 u106 106),(R Z7767 u116 116),(R u79 Z744 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R (R Z5356 u22 22) u86 86) u106 106),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R (R Z2777 u22 22) u38 38),Z6566,(R (R Z2777 u22 22) u38 38),(R (R Z2777 u22 22) u38 38)⟩,⟨Z3574,Z7139,Z3574,Z3574⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3635,(R Z7307 u88 88),(R u65 Z20 65)⟩,⟨(R u112 (R u79 Z793 79) 112),Z4730,Z7833,(R u112 (R u79 Z793 79) 112)⟩,⟨Z1817,(R (R Z5405 u22 22) u86 86),Z1817,Z1817⟩,⟨(R u127 Z2850 127),(R Z6618 u116 116),(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u1 Z201 1),Z3810,(R (R Z7498 u88 88) u116 116),(R u1 Z201 1)⟩,⟨Z1154,(R Z4887 u106 106),Z1154,Z1154⟩,⟨Z2108,(R Z5821 u106 106),Z2108,Z2108⟩,⟨Z3068,Z6777,Z3068,Z3068⟩⟩,⟨⟨(R (R Z405 u88 88) u104 104),(R Z4104 u76 76),(R Z7575 u116 116),(R (R Z405 u88 88) u104 104)⟩,⟨Z1371,(R Z5054 u76 76),Z1371,Z1371⟩,⟨Z2329,Z6079,Z2329,Z2329⟩,⟨Z3222,(R Z6925 u104 104),Z3222,Z3222⟩⟩,⟨⟨(R u79 Z658 79),(R (R Z4310 u22 22) u86 86),(R Z7690 u104 104),(R u79 Z658 79)⟩,⟨(R u26 Z1507 26),Z5244,(R u26 Z1507 26),(R u26 Z1507 26)⟩,⟨(R u113 Z2573 113),(R Z6394 u88 88),(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3392,(R Z7087 u88 88),Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z38 1) 18),Z3680,(R Z7325 u104 104),(R u18 (R u1 Z38 1) 18)⟩,⟨Z961,(R Z4761 u106 106),Z961,Z961⟩,⟨Z1897,Z5461,Z1897,Z1897⟩,⟨(R (R (R Z2910 u88 88) u104 104) u116 116),Z6655,(R (R (R Z2910 u88 88) u104 104) u116 116),(R (R (R Z2910 u88 88) u104 104) u116 116)⟩⟩,⟨⟨(R (R Z270 u22 22) u38 38),Z3861,(R Z7514 u88 88),(R (R Z270 u22 22) u38 38)⟩,⟨Z1199,(R Z4918 u76 76),Z1199,Z1199⟩,⟨Z2142,(R Z5844 u106 106),Z2142,Z2142⟩,⟨Z3109,Z6808,Z3109,Z3109⟩⟩,⟨⟨Z459,Z4160,Z7603,Z459⟩,⟨Z1401,(R (R Z5083 u22 22) u86 86),Z1401,Z1401⟩,⟨(R u112 Z2378 112),(R Z6142 u104 104),(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨(R u63 Z3247 63),(R Z6958 u88 88),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨Z705,Z4470,Z7718,Z705⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5297 u106 106),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨Z2665,Z6442,Z2665,Z2665⟩,⟨Z3460,Z7106,Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3708,(R (R Z7380 u104 104) u116 116),(R u1 Z91 1)⟩,⟨(R u18 Z983 18),(R (R Z4787 u22 22) u86 86),(R u18 Z983 18),(R u18 Z983 18)⟩,⟨(R u102 Z1970 102),Z5605,(R u102 Z1970 102),(R u102 Z1970 102)⟩,⟨Z2961,(R Z6702 u116 116),Z2961,Z2961⟩⟩,⟨⟨(R u79 Z328 79),Z3884,(R Z7530 u88 88),(R u79 Z328 79)⟩,⟨(R Z1286 u90 90),(R (R (R (R Z4945 u22 22) u76 76) u86 86) u106 106),(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨Z2161,Z5982,Z2161,Z2161⟩,⟨(R u127 Z3152 127),Z6837,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u15 Z513 15),Z4194,Z7635,(R u15 Z513 15)⟩,⟨Z1429,(R Z5141 u106 106),Z1429,Z1429⟩,⟨(R u49 Z2510 49),(R Z6282 u116 116),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u63 Z3269 63),Z6987,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u15 Z726 15),Z4543,(R Z7753 u104 104),(R u15 Z726 15)⟩,⟨(R Z1653 u88 88),(R (R Z5324 u22 22) u86 86),(R Z1653 u88 88),(R Z1653 u88 88)⟩,⟨(R u113 Z2733 113),Z6535,(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3525,Z7123,Z3525,Z3525⟩⟩⟩,⟨⟨⟨Z152,Z3741,Z7412,Z152⟩,⟨(R (R Z1044 u17 17) u22 22),Z4812,(R (R Z1044 u17 17) u22 22),(R (R Z1044 u17 17) u22 22)⟩,⟨Z2022,(R Z5733 u106 106),Z2022,Z2022⟩,⟨Z3018,Z6735,Z3018,Z3018⟩⟩,⟨⟨Z366,Z4046,(R Z7553 u88 88),Z366⟩,⟨(R u26 Z1307 26),(R Z5007 u76 76),(R u26 Z1307 26),(R u26 Z1307 26)⟩,⟨Z2258,Z6025,Z2258,Z2258⟩,⟨Z3199,Z6880,Z3199,Z3199⟩⟩,⟨⟨Z590,(R (R Z4270 u22 22) u86 86),Z7665,Z590⟩,⟨Z1479,(R (R Z5195 u22 22) u86 86),Z1479,Z1479⟩,⟨(R u113 Z2537 113),(R Z6354 u88 88),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3320,Z7033,Z3320,Z3320⟩⟩,⟨⟨(R u79 Z749 79),(R Z4666 u106 106),(R Z7794 u116 116),(R u79 Z749 79)⟩,⟨(R (R Z1735 u36 36) u38 38),(R (R Z5365 u22 22) u86 86),(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨(R u102 Z2787 102),(R Z6574 u104 104),(R u102 Z2787 102),(R u102 Z2787 102)⟩,⟨Z3579,Z7151,Z3579,Z3579⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3642,(R Z7311 u88 88),(R u65 Z24 65)⟩,⟨(R u113 (R u65 Z857 65) 113),(R (R (R Z4735 u22 22) u76 76) u86 86),Z7839,(R u113 (R u65 Z857 65) 113)⟩,⟨(R u100 Z1859 100),(R (R Z5410 u22 22) u86 86),(R u100 Z1859 100),(R u100 Z1859 100)⟩,⟨Z2860,(R Z6630 u104 104),Z2860,Z2860⟩⟩,⟨⟨(R u65 Z221 65),Z3817,(R Z7502 u88 88),(R u65 Z221 65)⟩,⟨Z1171,Z4893,Z1171,Z1171⟩,⟨Z2125,Z5826,Z2125,Z2125⟩,⟨Z3086,Z6791,Z3086,Z3086⟩⟩,⟨⟨(R u1 Z424 1),(R Z4120 u76 76),(R Z7581 u104 104),(R u1 Z424 1)⟩,⟨Z1388,Z5065,Z1388,Z1388⟩,⟨(R Z2345 u111 111),(R Z6090 u116 116),(R Z2345 u111 111),(R Z2345 u111 111)⟩,⟨Z3226,(R Z6943 u116 116),Z3226,Z3226⟩⟩,⟨⟨Z671,Z4367,Z7695,Z671⟩,⟨Z1516,Z5262,Z1516,Z1516⟩,⟨(R u49 Z2595 49),Z6402,(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3415,(R Z7091 u88 88),Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3689,(R Z7340 u116 116),(R u1 Z42 1)⟩,⟨Z967,(R (R Z4768 u22 22) u86 86),Z967,Z967⟩,⟨(R u102 Z1906 102),Z5487,(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨(R u49 Z2930 49),Z6667,(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨Z275,Z3866,(R Z7518 u88 88),Z275⟩,⟨(R Z1204 u22 22),(R Z4926 u76 76),(R Z1204 u22 22),(R Z1204 u22 22)⟩,⟨Z2146,Z5854,Z2146,Z2146⟩,⟨(R Z3118 u116 116),Z6818,(R Z3118 u116 116),(R Z3118 u116 116)⟩⟩,⟨⟨(R u26 Z473 26),Z4168,(R Z7612 u104 104),(R u26 Z473 26)⟩,⟨(R u26 Z1405 26),Z5089,(R u26 Z1405 26),(R u26 Z1405 26)⟩,⟨(R u112 (R u102 Z2389 102) 112),Z6155,(R u112 (R u102 Z2389 102) 112),(R u112 (R u102 Z2389 102) 112)⟩,⟨(R u127 Z3252 127),Z6970,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨Z710,Z4490,Z7726,Z710⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5302,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R Z2671 u36 36),(R Z6467 u104 104),(R Z2671 u36 36),(R Z2671 u36 36)⟩,⟨Z3467,Z7110,Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3718,(R Z7389 u116 116),(R u65 Z115 65)⟩,⟨Z988,(R (R Z4793 u22 22) u86 86),Z988,Z988⟩,⟨(R (R u102 Z1974 102) u104 104),Z5650,(R (R u102 Z1974 102) u104 104),(R (R u102 Z1974 102) u104 104)⟩,⟨(R u26 Z2978 26),Z6711,(R u26 Z2978 26),(R u26 Z2978 26)⟩⟩,⟨⟨(R u79 Z340 79),Z3978,(R Z7538 u88 88),(R u79 Z340 79)⟩,⟨(R u26 (R u18 Z1293 18) 26),(R (R (R Z4950 u22 22) u76 76) u86 86),(R u26 (R u18 Z1293 18) 26),(R u26 (R u18 Z1293 18) 26)⟩,⟨Z2214,Z5994,Z2214,Z2214⟩,⟨(R u127 Z3163 127),Z6847,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u15 Z531 15),Z4230,Z7642,(R u15 Z531 15)⟩,⟨(R (R Z1443 u76 76) u90 90),Z5147,(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,⟨(R u113 Z2525 113),Z6302,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u127 Z3292 127),Z6991,(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R u15 Z732 15),(R Z4624 u106 106),Z7758,(R u15 Z732 15)⟩,⟨(R Z1657 u88 88),(R (R (R Z5345 u22 22) u86 86) u106 106),(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨(R u113 Z2744 113),Z6546,(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3545,Z7127,Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R Z166 u36 36),Z3749,Z7436,(R Z166 u36 36)⟩,⟨Z1063,Z4851,Z1063,Z1063⟩,⟨(R (R Z2028 u104 104) u111 111),Z5738,(R (R Z2028 u104 104) u111 111),(R (R Z2028 u104 104) u111 111)⟩,⟨(R u63 Z3031 63),(R Z6741 u104 104),(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨Z373,(R Z4054 u76 76),(R Z7557 u88 88),Z373⟩,⟨Z1343,(R (R Z5029 u76 76) u106 106),Z1343,Z1343⟩,⟨(R u112 Z2274 112),Z6038,(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3208,Z6888,Z3208,Z3208⟩⟩,⟨⟨(R u15 Z621 15),(R (R (R Z4286 u22 22) u86 86) u106 106),(R (R Z7670 u104 104) u116 116),(R u15 Z621 15)⟩,⟨Z1490,(R (R (R Z5201 u22 22) u86 86) u106 106),Z1490,Z1490⟩,⟨Z2541,(R Z6366 u88 88),Z2541,Z2541⟩,⟨Z3325,Z7058,Z3325,Z3325⟩⟩,⟨⟨(R (R u79 Z757 79) u111 111),(R Z4672 u106 106),Z7814,(R (R u79 Z757 79) u111 111)⟩,⟨(R u102 (R u100 Z1751 100) 102),(R (R Z5370 u22 22) u86 86),(R u102 (R u100 Z1751 100) 102),(R u102 (R u100 Z1751 100) 102)⟩,⟨(R Z2801 u86 86),(R Z6590 u116 116),(R Z2801 u86 86),(R Z2801 u86 86)⟩,⟨Z3595,(R Z7156 u104 104),Z3595,Z3595⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3649,(R Z7315 u88 88),(R u65 Z28 65)⟩,⟨(R Z940 u17 17),(R (R Z4744 u76 76) u106 106),(R Z7846 u116 116),(R Z940 u17 17)⟩,⟨(R (R u100 Z1868 100) u116 116),(R (R Z5417 u22 22) u86 86),(R (R u100 Z1868 100) u116 116),(R (R u100 Z1868 100) u116 116)⟩,⟨Z2876,(R Z6638 u104 104),Z2876,Z2876⟩⟩,⟨⟨(R u65 Z232 65),Z3830,(R Z7506 u88 88),(R u65 Z232 65)⟩,⟨(R Z1179 u88 88),Z4903,(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨(R Z2133 u106 106),Z5831,(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨Z3093,(R Z6796 u88 88),Z3093,Z3093⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z4128 u22 22) u86 86),Z7586,(R u65 Z440 65)⟩,⟨Z1393,Z5072,Z1393,Z1393⟩,⟨Z2355,Z6106,Z2355,Z2355⟩,⟨(R u63 Z3232 63),(R Z6948 u88 88),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨Z691,Z4440,Z7703,Z691⟩,⟨Z1542,(R Z5285 u106 106),Z1542,Z1542⟩,⟨(R u49 Z2608 49),Z6415,(R u49 Z2608 49),(R u49 Z2608 49)⟩,⟨Z3437,Z7095,Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3694,Z7352,(R u65 Z62 65)⟩,⟨(R u18 Z972 18),Z4776,(R u18 Z972 18),(R u18 Z972 18)⟩,⟨(R u102 Z1956 102),Z5498,(R u102 Z1956 102),(R u102 Z1956 102)⟩,⟨(R u113 Z2943 113),(R Z6679 u116 116),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u102 Z286 102),Z3875,(R Z7522 u88 88),(R u102 Z286 102)⟩,⟨Z1235,(R Z4934 u76 76),Z1235,Z1235⟩,⟨Z2150,Z5861,Z2150,Z2150⟩,⟨(R Z3122 u116 116),(R Z6826 u116 116),(R Z3122 u116 116),(R Z3122 u116 116)⟩⟩,⟨⟨Z481,Z4180,(R Z7616 u104 104),Z481⟩,⟨(R u26 Z1409 26),Z5099,(R u26 Z1409 26),(R u26 Z1409 26)⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6163,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u127 Z3257 127),Z6978,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z715,Z4506,Z7737,Z715⟩,⟨Z1624,Z5312,Z1624,Z1624⟩,⟨(R u49 Z2701 49),Z6495,(R u49 Z2701 49),(R u49 Z2701 49)⟩,⟨Z3493,(R Z7115 u116 116),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3725,Z7397,(R u65 Z126 65)⟩,⟨(R (R Z1017 u82 82) u88 88),(R (R Z4798 u22 22) u86 86),(R (R Z1017 u82 82) u88 88),(R (R Z1017 u82 82) u88 88)⟩,⟨Z1978,Z5706,Z1978,Z1978⟩,⟨Z2992,Z6719,Z2992,Z2992⟩⟩,⟨⟨(R u79 Z346 79),Z3998,(R Z7545 u88 88),(R u79 Z346 79)⟩,⟨(R u26 Z1298 26),(R Z4963 u76 76),(R u26 Z1298 26),(R u26 Z1298 26)⟩,⟨(R Z2237 u111 111),(R Z6002 u104 104),(R Z2237 u111 111),(R Z2237 u111 111)⟩,⟨Z3175,(R (R Z6866 u104 104) u116 116),Z3175,Z3175⟩⟩,⟨⟨(R u79 Z556 79),Z4246,Z7648,(R u79 Z556 79)⟩,⟨Z1447,Z5169,Z1447,Z1447⟩,⟨(R u113 Z2529 113),Z6315,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R u127 (R u112 Z3296 112) 127),(R Z6998 u116 116),(R u127 (R u112 Z3296 112) 127),(R u127 (R u112 Z3296 112) 127)⟩⟩,⟨⟨(R u15 Z737 15),Z4632,Z7762,(R u15 Z737 15)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5350 u22 22) u86 86),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2764,(R Z6557 u116 116),Z2764,Z2764⟩,⟨Z3563,Z7133,Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u100 Z180 100),Z3767,(R Z7450 u116 116),(R u100 Z180 100)⟩,⟨(R Z1071 u86 86),Z4856,(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨(R (R (R Z2052 u36 36) u38 38) u48 48),Z5745,(R (R (R Z2052 u36 36) u38 38) u48 48),(R (R (R Z2052 u36 36) u38 38) u48 48)⟩,⟨(R u127 Z3049 127),Z6747,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨Z378,(R Z4076 u76 76),(R (R Z7561 u88 88) u116 116),Z378⟩,⟨Z1356,(R Z5034 u76 76),Z1356,Z1356⟩,⟨Z2300,Z6050,Z2300,Z2300⟩,⟨Z3212,(R Z6894 u104 104),Z3212,Z3212⟩⟩,⟨⟨(R u15 Z634 15),(R (R Z4292 u22 22) u86 86),Z7677,(R u15 Z634 15)⟩,⟨Z1496,(R (R Z5206 u22 22) u86 86),Z1496,Z1496⟩,⟨(R u49 (R u18 Z2545 18) 49),(R (R Z6374 u88 88) u104 104),(R u49 (R u18 Z2545 18) 49),(R u49 (R u18 Z2545 18) 49)⟩,⟨Z3352,(R Z7068 u88 88),Z3352,Z3352⟩⟩,⟨⟨(R u15 Z761 15),Z4686,(R Z7822 u104 104),(R u15 Z761 15)⟩,⟨(R Z1787 u36 36),(R (R Z5391 u22 22) u86 86),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u63 Z2826 63),Z6598,(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3615,Z7162,Z3615,Z3615⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3620,Z7172,(R u1 Z8 1)⟩,⟨(R u79 Z787 79),Z4722,(R (R Z7830 u104 104) u116 116),(R u79 Z787 79)⟩,⟨(R u100 Z1798 100),(R (R (R Z5400 u22 22) u86 86) u106 106),(R u100 Z1798 100),(R u100 Z1798 100)⟩,⟨(R u127 Z2846 127),Z6610,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u1 Z195 1),Z3795,(R (R Z7494 u88 88) u104 104),(R u1 Z195 1)⟩,⟨Z1130,Z4880,Z1130,Z1130⟩,⟨Z2084,(R Z5817 u106 106),Z2084,Z2084⟩,⟨(R u127 Z3061 127),Z6774,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R (R Z402 u88 88) u104 104),(R Z4098 u76 76),(R Z7566 u88 88),(R (R Z402 u88 88) u104 104)⟩,⟨Z1366,(R Z5042 u76 76),Z1366,Z1366⟩,⟨Z2319,Z6071,Z2319,Z2319⟩,⟨Z3219,Z6900,Z3219,Z3219⟩⟩,⟨⟨(R u79 Z648 79),(R (R Z4304 u22 22) u86 86),Z7684,(R u79 Z648 79)⟩,⟨Z1503,Z5220,Z1503,Z1503⟩,⟨(R u49 (R u18 Z2550 18) 49),(R Z6383 u88 88),(R u49 (R u18 Z2550 18) 49),(R u49 (R u18 Z2550 18) 49)⟩,⟨Z3375,(R Z7084 u88 88),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3666,Z7321,(R u65 Z34 65)⟩,⟨Z951,(R (R Z4752 u22 22) u86 86),Z951,Z951⟩,⟨(R Z1893 u38 38),Z5442,(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R (R Z2907 u88 88) u116 116),(R Z6647 u104 104),(R (R Z2907 u88 88) u116 116),(R (R Z2907 u88 88) u116 116)⟩⟩,⟨⟨Z247,Z3858,(R Z7511 u88 88),Z247⟩,⟨Z1190,(R Z4910 u76 76),Z1190,Z1190⟩,⟨Z2139,(R Z5840 u106 106),Z2139,Z2139⟩,⟨Z3100,(R Z6804 u88 88),Z3100,Z3100⟩⟩,⟨⟨(R u65 Z450 65),Z4146,Z7595,(R u65 Z450 65)⟩,⟨(R u26 Z1398 26),(R (R Z5080 u22 22) u86 86),(R u26 Z1398 26),(R u26 Z1398 26)⟩,⟨(R (R Z2372 u38 38) u48 48),Z6130,(R (R Z2372 u38 38) u48 48),(R (R Z2372 u38 38) u48 48)⟩,⟨(R u63 Z3239 63),(R Z6955 u88 88),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨Z697,Z4464,(R (R Z7715 u104 104) u116 116),Z697⟩,⟨(R (R Z1551 u86 86) u90 90),(R Z5293 u106 106),(R (R Z1551 u86 86) u90 90),(R (R Z1551 u86 86) u90 90)⟩,⟨(R u113 Z2635 113),Z6430,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3454,Z7102,Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3703,Z7361,(R u65 Z70 65)⟩,⟨Z980,Z4783,Z980,Z980⟩,⟨(R u102 Z1967 102),Z5508,(R u102 Z1967 102),(R u102 Z1967 102)⟩,⟨(R u113 Z2955 113),(R Z6691 u116 116),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u15 Z308 15),Z3881,(R Z7527 u88 88),(R u15 Z308 15)⟩,⟨(R Z1282 u90 90),(R (R (R Z4940 u22 22) u76 76) u86 86),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2155,(R Z5974 u88 88),Z2155,Z2155⟩,⟨(R u63 Z3128 63),(R Z6832 u104 104),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R (R Z510 u90 90) u106 106),(R (R Z4190 u22 22) u86 86),Z7632,(R (R Z510 u90 90) u106 106)⟩,⟨Z1414,Z5135,Z1414,Z1414⟩,⟨(R u112 (R (R Z2504 u104 104) u111 111) 112),Z6246,(R u112 (R (R Z2504 u104 104) u111 111) 112),(R u112 (R (R Z2504 u104 104) u111 111) 112)⟩,⟨(R u63 Z3265 63),Z6984,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨Z721,Z4530,(R Z7749 u104 104),Z721⟩,⟨Z1631,(R (R (R Z5320 u22 22) u86 86) u106 106),Z1631,Z1631⟩,⟨(R u113 Z2727 113),Z6518,(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3505,Z7120,Z3505,Z3505⟩⟩⟩,⟨⟨⟨Z139,Z3735,(R (R Z7404 u88 88) u104 104),Z139⟩,⟨(R (R (R Z1022 u82 82) u88 88) u116 116),Z4808,(R (R (R Z1022 u82 82) u88 88) u116 116),(R (R (R Z1022 u82 82) u88 88) u116 116)⟩,⟨Z2003,Z5730,Z2003,Z2003⟩,⟨(R (R Z3015 u90 90) u106 106),Z6730,(R (R Z3015 u90 90) u106 106),(R (R Z3015 u90 90) u106 106)⟩⟩,⟨⟨Z363,Z4030,(R (R Z7550 u88 88) u104 104),Z363⟩,⟨(R u26 Z1304 26),(R Z4989 u76 76),(R u26 Z1304 26),(R u26 Z1304 26)⟩,⟨Z2245,(R Z6019 u116 116),Z2245,Z2245⟩,⟨Z3196,Z6873,Z3196,Z3196⟩⟩,⟨⟨Z587,(R (R Z4264 u22 22) u86 86),Z7655,Z587⟩,⟨Z1469,Z5178,Z1469,Z1469⟩,⟨(R u113 Z2534 113),Z6335,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3317,(R Z7021 u104 104),Z3317,Z3317⟩⟩,⟨⟨(R u79 Z745 79),(R Z4652 u106 106),Z7768,(R u79 Z745 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5360 u22 22) u86 86),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R (R Z2778 u22 22) u38 38),Z6567,(R (R Z2778 u22 22) u38 38),(R (R Z2778 u22 22) u38 38)⟩,⟨Z3575,Z7144,Z3575,Z3575⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3637,(R Z7308 u88 88),(R u65 Z21 65)⟩,⟨(R u112 (R u79 Z794 79) 112),Z4732,Z7836,(R u112 (R u79 Z794 79) 112)⟩,⟨(R u100 Z1846 100),(R (R Z5406 u22 22) u86 86),(R u100 Z1846 100),(R u100 Z1846 100)⟩,⟨(R u127 Z2852 127),(R Z6619 u116 116),(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u1 Z211 1),Z3811,(R Z7499 u88 88),(R u1 Z211 1)⟩,⟨Z1155,(R Z4888 u106 106),Z1155,Z1155⟩,⟨Z2109,(R Z5822 u106 106),Z2109,Z2109⟩,⟨Z3071,Z6778,Z3071,Z3071⟩⟩,⟨⟨Z406,(R Z4110 u76 76),Z7576,Z406⟩,⟨Z1375,(R Z5055 u76 76),Z1375,Z1375⟩,⟨(R Z2342 u111 111),Z6082,(R Z2342 u111 111),(R Z2342 u111 111)⟩,⟨Z3223,(R Z6929 u116 116),Z3223,Z3223⟩⟩,⟨⟨(R u79 Z659 79),(R (R Z4312 u22 22) u86 86),Z7691,(R u79 Z659 79)⟩,⟨Z1510,Z5245,Z1510,Z1510⟩,⟨(R u113 Z2575 113),(R Z6395 u88 88),(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3394,(R (R Z7088 u88 88) u104 104),Z3394,Z3394⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3683,(R Z7329 u116 116),(R u1 Z39 1)⟩,⟨Z964,Z4763,Z964,Z964⟩,⟨(R u102 Z1899 102),Z5462,(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R (R (R Z2911 u88 88) u104 104) u116 116),Z6659,(R (R (R Z2911 u88 88) u104 104) u116 116),(R (R (R Z2911 u88 88) u104 104) u116 116)⟩⟩,⟨⟨(R (R Z271 u22 22) u38 38),Z3862,(R (R Z7515 u88 88) u104 104),(R (R Z271 u22 22) u38 38)⟩,⟨Z1200,(R Z4919 u76 76),Z1200,Z1200⟩,⟨Z2143,(R Z5850 u106 106),Z2143,Z2143⟩,⟨Z3110,(R Z6811 u104 104),Z3110,Z3110⟩⟩,⟨⟨Z463,(R Z4162 u106 106),Z7604,Z463⟩,⟨Z1402,(R (R Z5085 u22 22) u86 86),Z1402,Z1402⟩,⟨(R u102 Z2382 102),(R Z6143 u104 104),(R u102 Z2382 102),(R u102 Z2382 102)⟩,⟨(R u127 Z3248 127),Z6961,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨Z707,Z4484,Z7722,Z707⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5298,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R Z2668 u36 36),Z6446,(R Z2668 u36 36),(R Z2668 u36 36)⟩,⟨Z3462,Z7107,Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3710,(R Z7381 u104 104),(R u1 Z92 1)⟩,⟨(R u18 Z984 18),(R (R Z4788 u22 22) u86 86),(R u18 Z984 18),(R u18 Z984 18)⟩,⟨(R (R u102 Z1971 102) u104 104),Z5606,(R (R u102 Z1971 102) u104 104),(R (R u102 Z1971 102) u104 104)⟩,⟨Z2965,(R Z6703 u116 116),Z2965,Z2965⟩⟩,⟨⟨(R u79 Z331 79),Z3885,(R (R Z7532 u88 88) u104 104),(R u79 Z331 79)⟩,⟨Z1287,(R (R (R Z4946 u22 22) u76 76) u86 86),Z1287,Z1287⟩,⟨Z2189,Z5986,Z2189,Z2189⟩,⟨(R u127 Z3153 127),Z6838,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u15 Z517 15),Z4210,(R Z7636 u104 104),(R u15 Z517 15)⟩,⟨Z1438,Z5142,Z1438,Z1438⟩,⟨(R u49 Z2514 49),Z6290,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u63 Z3271 63),Z6988,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u15 Z727 15),Z4546,Z7754,(R u15 Z727 15)⟩,⟨(R Z1654 u88 88),(R (R Z5325 u22 22) u86 86),(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u113 Z2738 113),Z6539,(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3536,Z7124,Z3536,Z3536⟩⟩⟩,⟨⟨⟨Z158,Z3742,Z7413,Z158⟩,⟨(R (R Z1045 u17 17) u22 22),Z4827,(R (R Z1045 u17 17) u22 22),(R (R Z1045 u17 17) u22 22)⟩,⟨(R (R Z2024 u104 104) u111 111),(R Z5735 u106 106),(R (R Z2024 u104 104) u111 111),(R (R Z2024 u104 104) u111 111)⟩,⟨(R u63 Z3024 63),Z6736,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨Z368,Z4048,(R (R Z7554 u88 88) u116 116),Z368⟩,⟨(R u26 (R u18 Z1308 18) 26),(R Z5009 u76 76),(R u26 (R u18 Z1308 18) 26),(R u26 (R u18 Z1308 18) 26)⟩,⟨(R (R Z2263 u36 36) u48 48),Z6026,(R (R Z2263 u36 36) u48 48),(R (R Z2263 u36 36) u48 48)⟩,⟨Z3200,(R Z6881 u116 116),Z3200,Z3200⟩⟩,⟨⟨Z591,(R (R Z4272 u22 22) u86 86),(R Z7667 u104 104),Z591⟩,⟨Z1480,(R (R Z5196 u22 22) u86 86),Z1480,Z1480⟩,⟨(R u113 Z2538 113),(R Z6359 u88 88),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3321,(R Z7034 u116 116),Z3321,Z3321⟩⟩,⟨⟨(R u79 Z751 79),(R Z4668 u106 106),Z7796,(R u79 Z751 79)⟩,⟨(R Z1736 u36 36),(R (R (R Z5366 u22 22) u86 86) u106 106),(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R u102 Z2791 102),(R Z6575 u104 104),(R u102 Z2791 102),(R u102 Z2791 102)⟩,⟨Z3589,(R Z7152 u104 104),Z3589,Z3589⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3644,(R Z7312 u88 88),(R u65 Z25 65)⟩,⟨(R (R u18 (R Z887 u17 17) 18) u22 22),(R Z4736 u76 76),(R Z7841 u116 116),(R (R u18 (R Z887 u17 17) 18) u22 22)⟩,⟨(R (R (R u100 Z1865 100) u104 104) u116 116),(R (R Z5411 u22 22) u86 86),(R (R (R u100 Z1865 100) u104 104) u116 116),(R (R (R u100 Z1865 100) u104 104) u116 116)⟩,⟨Z2871,(R Z6631 u104 104),Z2871,Z2871⟩⟩,⟨⟨(R u65 Z225 65),Z3823,(R Z7503 u88 88),(R u65 Z225 65)⟩,⟨Z1174,Z4896,Z1174,Z1174⟩,⟨Z2128,Z5827,Z2128,Z2128⟩,⟨Z3087,(R Z6793 u88 88),Z3087,Z3087⟩⟩,⟨⟨(R u1 Z426 1),Z4124,Z7582,(R u1 Z426 1)⟩,⟨Z1389,(R Z5066 u106 106),Z1389,Z1389⟩,⟨(R Z2347 u111 111),(R Z6091 u116 116),(R Z2347 u111 111),(R Z2347 u111 111)⟩,⟨Z3227,Z6944,Z3227,Z3227⟩⟩,⟨⟨Z688,Z4368,Z7696,Z688⟩,⟨(R u26 Z1519 26),Z5265,(R u26 Z1519 26),(R u26 Z1519 26)⟩,⟨(R u49 Z2596 49),Z6410,(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3432,(R (R Z7092 u88 88) u116 116),Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z43 1) 18),Z3690,Z7343,(R u18 (R u1 Z43 1) 18)⟩,⟨Z969,Z4769,Z969,Z969⟩,⟨Z1917,(R Z5491 u106 106),Z1917,Z1917⟩,⟨(R u49 Z2932 49),Z6669,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u102 Z277 102),Z3868,(R (R Z7519 u88 88) u116 116),(R u102 Z277 102)⟩,⟨(R Z1205 u22 22),(R Z4929 u76 76),(R Z1205 u22 22),(R Z1205 u22 22)⟩,⟨Z2147,Z5855,Z2147,Z2147⟩,⟨(R Z3119 u116 116),Z6819,(R Z3119 u116 116),(R Z3119 u116 116)⟩⟩,⟨⟨Z474,Z4170,(R Z7613 u104 104),Z474⟩,⟨(R u26 Z1406 26),Z5094,(R u26 Z1406 26),(R u26 Z1406 26)⟩,⟨(R u112 Z2390 112),(R Z6158 u116 116),(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨(R u127 Z3253 127),Z6971,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨Z711,Z4494,(R Z7730 u116 116),Z711⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5306,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R Z2672 u36 36),(R Z6482 u116 116),(R Z2672 u36 36),(R Z2672 u36 36)⟩,⟨Z3488,(R Z7111 u104 104),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3719,(R Z7392 u116 116),(R u65 Z116 65)⟩,⟨Z989,(R (R Z4794 u22 22) u86 86),Z989,Z989⟩,⟨(R u102 Z1975 102),Z5660,(R u102 Z1975 102),(R u102 Z1975 102)⟩,⟨(R u26 Z2981 26),Z6713,(R u26 Z2981 26),(R u26 Z2981 26)⟩⟩,⟨⟨(R u79 Z341 79),Z3980,(R (R Z7539 u88 88) u104 104),(R u79 Z341 79)⟩,⟨(R u26 Z1294 26),(R (R (R Z4951 u22 22) u76 76) u86 86),(R u26 Z1294 26),(R u26 Z1294 26)⟩,⟨Z2217,Z5995,Z2217,Z2217⟩,⟨(R u127 Z3164 127),Z6855,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u79 Z550 79),Z4232,(R Z7645 u104 104),(R u79 Z550 79)⟩,⟨(R (R Z1444 u76 76) u90 90),(R Z5165 u106 106),(R (R Z1444 u76 76) u90 90),(R (R Z1444 u76 76) u90 90)⟩,⟨(R u113 Z2526 113),Z6310,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u127 (R u112 Z3293 112) 127),Z6993,(R u127 (R u112 Z3293 112) 127),(R u127 (R u112 Z3293 112) 127)⟩⟩,⟨⟨(R u15 Z733 15),Z4626,Z7759,(R u15 Z733 15)⟩,⟨Z1659,(R (R Z5346 u22 22) u86 86),Z1659,Z1659⟩,⟨(R u113 Z2745 113),Z6547,(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3546,Z7128,Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R Z167 u36 36),Z3756,Z7443,(R Z167 u36 36)⟩,⟨Z1064,(R Z4852 u106 106),Z1064,Z1064⟩,⟨(R Z2029 u111 111),Z5740,(R Z2029 u111 111),(R Z2029 u111 111)⟩,⟨(R u63 Z3035 63),Z6742,(R u63 Z3035 63),(R u63 Z3035 63)⟩⟩,⟨⟨Z374,(R (R (R Z4058 u22 22) u76 76) u86 86),(R (R Z7558 u88 88) u116 116),Z374⟩,⟨Z1349,(R Z5030 u76 76),Z1349,Z1349⟩,⟨(R u100 Z2276 100),Z6042,(R u100 Z2276 100),(R u100 Z2276 100)⟩,⟨Z3209,Z6889,Z3209,Z3209⟩⟩,⟨⟨(R u15 Z622 15),(R (R (R Z4287 u22 22) u86 86) u106 106),(R Z7671 u104 104),(R u15 Z622 15)⟩,⟨Z1491,(R (R Z5202 u22 22) u86 86),Z1491,Z1491⟩,⟨(R u49 Z2542 49),(R Z6367 u88 88),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3326,Z7062,Z3326,Z3326⟩⟩,⟨⟨Z758,Z4674,(R Z7815 u116 116),Z758⟩,⟨Z1765,(R (R Z5371 u22 22) u86 86),Z1765,Z1765⟩,⟨Z2806,(R Z6591 u116 116),Z2806,Z2806⟩,⟨Z3596,(R Z7157 u104 104),Z3596,Z3596⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3651,(R Z7316 u88 88),(R u65 Z29 65)⟩,⟨(R Z941 u17 17),(R Z4748 u76 76),Z7848,(R Z941 u17 17)⟩,⟨(R (R (R u100 Z1869 100) u104 104) u116 116),Z5432,(R (R (R u100 Z1869 100) u104 104) u116 116),(R (R (R u100 Z1869 100) u104 104) u116 116)⟩,⟨Z2878,(R Z6639 u104 104),Z2878,Z2878⟩⟩,⟨⟨(R u65 Z237 65),Z3832,(R Z7507 u88 88),(R u65 Z237 65)⟩,⟨(R Z1180 u88 88),(R Z4904 u76 76),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨(R Z2134 u106 106),Z5835,(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨Z3094,(R (R Z6799 u88 88) u104 104),Z3094,Z3094⟩⟩,⟨⟨(R u65 Z441 65),Z4138,Z7587,(R u65 Z441 65)⟩,⟨Z1394,(R (R Z5073 u22 22) u86 86),Z1394,Z1394⟩,⟨Z2358,Z6111,Z2358,Z2358⟩,⟨(R u63 Z3233 63),(R Z6949 u88 88),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨Z692,(R Z4444 u106 106),Z7707,Z692⟩,⟨(R (R Z1547 u86 86) u90 90),Z5286,(R (R Z1547 u86 86) u90 90),(R (R Z1547 u86 86) u90 90)⟩,⟨(R u49 Z2610 49),Z6418,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3439,Z7096,Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3696,(R Z7355 u104 104),(R u65 Z63 65)⟩,⟨(R u18 Z973 18),(R Z4777 u106 106),(R u18 Z973 18),(R u18 Z973 18)⟩,⟨(R u102 Z1957 102),Z5500,(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R u113 Z2946 113),Z6682,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u102 Z288 102),Z3876,(R Z7523 u88 88),(R u102 Z288 102)⟩,⟨(R u26 Z1236 26),(R Z4935 u76 76),(R u26 Z1236 26),(R u26 Z1236 26)⟩,⟨Z2151,Z5862,Z2151,Z2151⟩,⟨(R Z3123 u116 116),Z6827,(R Z3123 u116 116),(R Z3123 u116 116)⟩⟩,⟨⟨(R (R Z506 u76 76) u90 90),Z4182,(R Z7617 u104 104),(R (R Z506 u76 76) u90 90)⟩,⟨(R u26 Z1410 26),Z5100,(R u26 Z1410 26),(R u26 Z1410 26)⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6165,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u127 Z3259 127),(R Z6979 u116 116),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨Z716,Z4510,Z7740,Z716⟩,⟨Z1627,(R (R Z5314 u22 22) u86 86),Z1627,Z1627⟩,⟨(R u49 Z2705 49),Z6499,(R u49 Z2705 49),(R u49 Z2705 49)⟩,⟨Z3495,Z7116,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3726,(R Z7398 u88 88),(R u65 Z127 65)⟩,⟨(R (R (R Z1018 u82 82) u88 88) u116 116),Z4800,(R (R (R Z1018 u82 82) u88 88) u116 116),(R (R (R Z1018 u82 82) u88 88) u116 116)⟩,⟨Z1980,(R Z5725 u106 106),Z1980,Z1980⟩,⟨Z3002,Z6720,Z3002,Z3002⟩⟩,⟨⟨Z349,Z4002,(R (R Z7546 u88 88) u104 104),Z349⟩,⟨(R u26 (R u18 Z1299 18) 26),(R Z4965 u76 76),(R u26 (R u18 Z1299 18) 26),(R u26 (R u18 Z1299 18) 26)⟩,⟨(R Z2238 u111 111),(R Z6003 u104 104),(R Z2238 u111 111),(R Z2238 u111 111)⟩,⟨Z3177,(R Z6867 u104 104),Z3177,Z3177⟩⟩,⟨⟨(R u79 Z557 79),Z4250,(R Z7649 u116 116),(R u79 Z557 79)⟩,⟨Z1452,Z5170,Z1452,Z1452⟩,⟨(R u113 Z2530 113),(R Z6322 u104 104),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u127 Z3297 127),Z6999,(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨(R u15 Z741 15),Z4642,(R Z7763 u116 116),(R u15 Z741 15)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5351 u22 22) u86 86),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R Z2774 u38 38),(R Z6558 u116 116),(R Z2774 u38 38),(R Z2774 u38 38)⟩,⟨Z3564,(R Z7134 u116 116),Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u100 Z183 100),Z3773,Z7451,(R u100 Z183 100)⟩,⟨(R Z1072 u86 86),Z4857,(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨(R (R Z2053 u36 36) u38 38),Z5746,(R (R Z2053 u36 36) u38 38),(R (R Z2053 u36 36) u38 38)⟩,⟨(R u127 Z3050 127),(R Z6765 u88 88),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨Z380,(R Z4078 u76 76),(R Z7562 u88 88),Z380⟩,⟨Z1361,(R Z5035 u76 76),Z1361,Z1361⟩,⟨Z2301,Z6063,Z2301,Z2301⟩,⟨Z3213,Z6895,Z3213,Z3213⟩⟩,⟨⟨Z643,(R (R Z4294 u22 22) u86 86),Z7678,Z643⟩,⟨Z1497,(R (R Z5207 u22 22) u86 86),Z1497,Z1497⟩,⟨(R u49 Z2546 49),(R (R Z6375 u88 88) u104 104),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3357,Z7071,Z3357,Z3357⟩⟩,⟨⟨(R u15 Z763 15),Z4690,(R (R Z7824 u104 104) u116 116),(R u15 Z763 15)⟩,⟨(R Z1788 u36 36),(R (R Z5392 u22 22) u86 86),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u127 Z2834 127),Z6599,(R u127 Z2834 127),(R u127 Z2834 127)⟩,⟨Z3616,Z7166,Z3616,Z3616⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34179 ok34179)
