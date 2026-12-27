import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
private def s29566 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3244381) (lf 57349) (lf 57349)) (node (lf 1564815) (lf 1080981565829988376) (lf 1564815) (lf 1564815)) (node (lf 13960265864) (lf 990896933730746424) (lf 13960265864) (lf 13960265864)) (node (lf 7584211023) (lf 1062942977796112426) (lf 7584211023) (lf 7584211023))) (node (node (lf 9731907717) (lf 1597464) (lf 9731907717) (lf 9731907717)) (node (lf 10994736881380117200906) (lf 1080966176425508922) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 1974481) (lf 114358336749576) (lf 1974481) (lf 1974481)) (node (lf 13872528070710259286072) (lf 1062950674377670712) (lf 13872528070710259286072) (lf 13872528070710259286072))) (node (node (lf 79724190736521) (lf 927843788759089210) (lf 79724190736521) (lf 79724190736521)) (node (lf 31339772698647) (lf 131956428636256) (lf 31339772698647) (lf 31339772698647)) (node (lf 68725987057755) (lf 97866467393556) (lf 68725987057755) (lf 68725987057755)) (lf 8658067521)) (node (node (lf 6107389979) (lf 8855256889685120040976) (lf 6107389979) (lf 6107389979)) (node (lf 4362575931) (lf 860288693293219852) (lf 4362575931) (lf 4362575931)) (node (lf 7315726437) (lf 11006410788) (lf 7315726437) (lf 7315726437)) (lf 3359023))) (node (node (node (lf 1204363) (lf 3178857) (lf 1204363) (lf 1204363)) (node (lf 15100813469) (lf 105563585773596) (lf 15100813469) (lf 15100813469)) (node (lf 8634058124478159274122) (lf 990906280049344592) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 70926084186217) (lf 101162049536048) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 11476787339) (lf 100066833752118) (lf 11476787339) (lf 11476787339)) (node (lf 91277957943850287122169870) (lf 1135030262674980960) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 14430134419) (lf 6936723446222775697420) (lf 14430134419) (lf 14430134419)) (node (lf 8255135803) (lf 12617187388) (lf 8255135803) (lf 8255135803))) (node (node (lf 12013707411) (lf 1117015863829921888) (lf 12013707411) (lf 12013707411)) (node (lf 7010591510958326464662) (lf 8855301942174068244526) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1843421) (lf 8707800032884510294036) (lf 1843421) (lf 1843421)) (lf 3350935)) (node (node (lf 51131384569877) (lf 9150566924451595370512) (lf 51131384569877) (lf 51131384569877)) (node (lf 1135012671898730652) (lf 122606552743972) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 16040911047) (lf 120957285662756) (lf 16040911047) (lf 16040911047)) (lf 3522871))) (node (node (node (lf 9463472261) (lf 3539313) (lf 9463472261) (lf 9463472261)) (node (lf 125355601207458) (lf 9297996768450533867548) (lf 125355601207458) (lf 125355601207458)) (node (lf 129757137731724) (lf 6051198663690790535176) (lf 129757137731724) (lf 129757137731724)) (node (lf 7986896947) (lf 13959299120) (lf 7986896947) (lf 7986896947))) (node (node (lf 9731940485) (lf 12885450816) (lf 9731940485) (lf 9731940485)) (node (lf 1369155863667154990) (lf 117659958689846) (lf 1369155863667154990) (lf 1369155863667154990)) (node (lf 103366625961301253300994070) (lf 8707709956493916209164) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 14020102025499227553852) (lf 129749620555844) (lf 14020102025499227553852) (lf 14020102025499227553852))) (node (node (lf 85771907383428) (lf 7084252365015470014480) (lf 85771907383428) (lf 85771907383428)) (node (lf 106115288719529) (lf 9150666024534118629430) (lf 106115288719529) (lf 106115288719529)) (node (lf 1827031) (lf 8707628904894762926116) (lf 1827031) (lf 1827031)) (lf 3326229)) (node (node (lf 103914654638221) (lf 105564391079960) (lf 103914654638221) (lf 103914654638221)) (node (lf 96718788228421268288241696) (lf 11006631972) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 8255283307) (lf 7674692302657953431590) (lf 8255283307) (lf 8255283307)) (lf 3227973))) (node (node (node (lf 11208302727) (lf 3383707) (lf 11208302727) (lf 11208302727)) (node (lf 6715398561535624495238) (lf 13825802318) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 62128917192783) (lf 801715505026449416) (lf 62128917192783) (lf 62128917192783)) (node (lf 7986667575) (lf 120958225186866) (lf 7986667575) (lf 7986667575))) (node (node (lf 13892706439) (lf 16643981347) (lf 13892706439) (lf 13892706439)) (node (lf 4094107699) (lf 136352327729216) (lf 4094107699) (lf 4094107699)) (node (lf 51133398278219) (lf 738671709728833556) (lf 51133398278219) (lf 51133398278219)) (node (lf 1007727) (lf 129756331606096) (lf 1007727) (lf 1007727))) (node (node (lf 48929945346057) (lf 105562780467216) (lf 48929945346057) (lf 48929945346057)) (node (lf 94905178124558541550665770) (lf 8855446079352376918102) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 876647) (lf 8707691955289546227748) (lf 876647) (lf 876647)) (lf 3490079)) (node (node (lf 778267) (lf 864786790262095896) (lf 778267) (lf 778267)) (node (lf 178125514752004) (lf 103360468844592) (lf 178125514752004) (lf 178125514752004)) (node (lf 68727060930667) (lf 129753513033766) (lf 68727060930667) (lf 68727060930667)) (lf 3440975)))) (node (node (node (node (lf 548869) (lf 3375457) (lf 548869) (lf 548869)) (node (lf 2214830105) (lf 1080987063388209176) (lf 2214830105) (lf 2214830105)) (node (lf 1663051) (lf 122609505796164) (lf 1663051) (lf 1663051)) (node (lf 16175194343) (lf 1062942977796407338) (lf 16175194343) (lf 16175194343))) (node (node (lf 1138699) (lf 113260637044760) (lf 1138699) (lf 1138699)) (node (lf 837765199679471754) (lf 1116998271979421760) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 16174948497) (lf 6789068428839538032652) (lf 16174948497) (lf 16174948497)) (node (lf 2040054) (lf 129754720993336) (lf 2040054) (lf 2040054))) (node (node (lf 114909770817677) (lf 1080966176089964602) (lf 114909770817677) (lf 114909770817677)) (node (lf 65424633159703) (lf 138554572243056) (lf 65424633159703) (lf 65424633159703)) (node (lf 1567320846489067610) (lf 7674674278363839266836) (lf 1567320846489067610) (lf 1567320846489067610)) (lf 8657969249)) (node (node (lf 12550643867) (lf 9150422809263519252496) (lf 12550643867) (lf 12550643867)) (node (lf 8389107771) (lf 14966423564) (lf 8389107771) (lf 8389107771)) (node (lf 7315693605) (lf 8117477209723059650596) (lf 7315693605) (lf 7315693605)) (lf 3178801))) (node (node (node (lf 1597587) (lf 3342697) (lf 1597587) (lf 1597587)) (node (lf 1335331) (lf 123155772080156) (lf 1335331) (lf 1335331)) (node (lf 15906611403) (lf 1826904) (lf 15906611403) (lf 15906611403)) (node (lf 62129722499121) (lf 936852081955274800) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 7453250302387237781643) (lf 117659019796566) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 131403384971407) (lf 102266258800686) (lf 131403384971407) (lf 131403384971407)) (node (lf 133605092909203) (lf 801717702841729036) (lf 133605092909203) (lf 133605092909203)) (node (lf 16980599003) (lf 12617318460) (lf 16980599003) (lf 16980599003))) (node (node (lf 12013756563) (lf 92368640606224) (lf 12013756563) (lf 12013756563)) (node (lf 9076653868811560468630) (lf 9150512897748741242926) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 15101304989) (lf 1062930883168501780) (lf 15101304989) (lf 15101304989)) (lf 3293449)) (node (node (lf 85837127663781805736280084) (lf 9298239956233342550032) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 516155) (lf 860290893927120932) (lf 516155) (lf 516155)) (node (lf 15503777959) (lf 828753594659766310) (lf 15503777959) (lf 15503777959)) (lf 3506491))) (node (node (node (lf 11074117765) (lf 3449251) (lf 11074117765) (lf 11074117765)) (node (lf 1368103) (lf 9298023790048298139676) (lf 1368103) (lf 1368103)) (node (lf 100949364644900102929432590) (lf 6789140484234552836104) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 16577880243) (lf 129749620686896) (lf 16577880243) (lf 16577880243))) (node (node (lf 1171471) (lf 13826023502) (lf 1171471) (lf 1171471)) (node (lf 3959873587) (lf 136351656640566) (lf 3959873587) (lf 3959873587)) (node (lf 118211661586583) (lf 990868890010025996) (lf 118211661586583) (lf 118211661586583)) (node (lf 139105067180253) (lf 129749620686916) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 3691192343) (lf 9150287701274697891856) (lf 3691192343) (lf 3691192343)) (node (lf 105565532897448) (lf 9150666026733141884986) (lf 105565532897448) (lf 105565532897448)) (node (lf 70925010280529) (lf 936838887815643172) (lf 70925010280529) (lf 70925010280529)) (lf 3473689)) (node (node (lf 121508719730837) (lf 136350717116440) (lf 121508719730837) (lf 121508719730837)) (node (lf 869299194305118368) (lf 860285396771553322) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 7181262891) (lf 91266444984358) (lf 7181262891) (lf 7181262891)) (lf 3162439))) (node (node (node (lf 11208417415) (lf 3506559) (lf 11208417415) (lf 11208417415)) (node (lf 101716168335525) (lf 16107503728) (lf 101716168335525) (lf 101716168335525)) (node (lf 1513271053890756686) (lf 8707691939896383438856) (lf 1513271053890756686) (lf 1513271053890756686)) (node (lf 16712130743) (lf 103366441533496) (lf 16712130743) (lf 16712130743))) (node (node (lf 9346855575561) (lf 16912769148) (lf 9346855575561) (lf 9346855575561)) (node (lf 4094058517) (lf 131955220676686) (lf 4094058517) (lf 4094058517)) (node (lf 50033349713947) (lf 747678906567671828) (lf 50033349713947) (lf 50033349713947)) (node (lf 2056431) (lf 14764802140) (lf 2056431) (lf 2056431))) (node (node (lf 84626873552489231146975240) (lf 123154966773776) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 103916399648923) (lf 9298240000213807661152) (lf 103916399648923) (lf 103916399648923)) (node (lf 1990885) (lf 7453331372673524531236) (lf 1990885) (lf 1990885)) (lf 3227941)) (node (node (lf 1319067) (lf 1008901980485435416) (lf 1319067) (lf 1319067)) (node (lf 56630687948871) (lf 516144) (lf 56630687948871) (lf 56630687948871)) (node (lf 1639378441600868458) (lf 909820588183650346) (lf 1639378441600868458) (lf 1639378441600868458)) (lf 3178833)))) (node (node (node (node (lf 1106053) (lf 3490145) (lf 1106053) (lf 1106053)) (node (lf 2214797329) (lf 963862689703706652) (lf 2214797329) (lf 2214797329)) (node (lf 12175328513094792527882) (lf 129757338239044) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 16040943791) (lf 11945787440) (lf 16040943791) (lf 16040943791))) (node (node (lf 5033271307) (lf 10469531676) (lf 5033271307) (lf 5033271307)) (node (lf 8633913991695749628042) (lf 1080981569588297814) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 1728595) (lf 6936714439023520940044) (lf 1728595) (lf 1728595)) (node (lf 2039992) (lf 103361072889916) (lf 2039992) (lf 2039992))) (node (node (lf 936836693155233932) (lf 1008911880586788928) (lf 936836693155233932) (lf 936836693155233932)) (node (lf 93696104730989123407757334) (lf 9150404811357684154414) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 15101305051) (lf 846758099712180244) (lf 15101305051) (lf 15101305051)) (lf 3187075)) (node (node (lf 12550627467) (lf 8855301925681393827856) (lf 12550627467) (lf 12550627467)) (node (lf 68723839311901) (lf 122605479002132) (lf 68723839311901) (lf 68723839311901)) (node (lf 1892455) (lf 8117504231320823922724) (lf 1892455) (lf 1892455)) (lf 3326257))) (node (node (node (lf 1409359877) (lf 3309933) (lf 1409359877) (lf 1409359877)) (node (lf 1351843) (lf 7084333436405832597532) (lf 1351843) (lf 1351843)) (node (lf 14832771213) (lf 852063) (lf 14832771213) (lf 14832771213)) (node (lf 111225898279995991998988336) (lf 114354578554928) (lf 111225898279995991998988336) (lf 111225898279995991998988336))) (node (node (lf 1206973497100812292) (lf 11678277678) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 1071961176664260750) (lf 119858445107246) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 14765670548) (lf 9395634188) (lf 14765670548) (lf 14765670548)) (node (lf 16846250203) (lf 111056580591684) (lf 16846250203) (lf 16846250203))) (node (node (lf 1220629) (lf 864770297587499024) (lf 1220629) (lf 1220629)) (node (lf 8120639543) (lf 8855419035764380090414) (lf 8120639543) (lf 8120639543)) (node (lf 16980353181) (lf 747687702660694052) (lf 16980353181) (lf 16980353181)) (lf 3244301)) (node (node (lf 86322065875085) (lf 864776894657298456) (lf 86322065875085) (lf 86322065875085)) (node (lf 1564859) (lf 909832139095752740) (lf 1564859) (lf 1564859)) (node (lf 13282196226605860044900) (lf 6936777503711955402790) (lf 13282196226605860044900) (lf 13282196226605860044900)) (lf 3408193))) (node (node (node (lf 1543577607) (lf 3219847) (lf 1543577607) (lf 1543577607)) (node (lf 10847144912192639614982) (lf 9150548916650155622428) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 131405666967751) (lf 738665111585325064) (lf 131405666967751) (lf 131405666967751)) (node (lf 1126035163082014898) (lf 103366038880306) (lf 1126035163082014898) (lf 1126035163082014898))) (node (node (lf 5301985295) (lf 14631067738) (lf 5301985295) (lf 5301985295)) (node (lf 102816619585683) (lf 131953878499386) (lf 102816619585683) (lf 102816619585683)) (node (lf 1108007568553853078) (lf 990868890010189836) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 139105000063164) (lf 13288407110) (lf 139105000063164) (lf 139105000063164))) (node (node (lf 5838921751) (lf 864783497096069136) (lf 5838921751) (lf 5838921751)) (node (lf 136352328261800) (lf 8855401031261475225664) (lf 136352328261800) (lf 136352328261800)) (node (lf 106390194929471084095471648) (lf 7674647265562168016932) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (lf 3391773)) (node (node (lf 8117414157133615939724) (lf 12885426200) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 565315) (lf 122606955561002) (lf 565315) (lf 565315)) (node (lf 15906726059) (lf 8707773021182350671910) (lf 15906726059) (lf 15906726059)) (lf 3342663))) (node (node (node (lf 13745036271623) (lf 13087408144) (lf 13745036271623) (lf 13745036271623)) (node (lf 828755251310133384) (lf 963865989043896366) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 1712335) (lf 7674692286165279014920) (lf 1712335) (lf 1712335)) (node (lf 16577781943) (lf 1062950674377506872) (lf 16577781943) (lf 16577781943))) (node (node (lf 26939175837705) (lf 837769597188259894) (lf 26939175837705) (lf 26939175837705)) (node (lf 3825508373) (lf 123159664394326) (lf 3825508373) (lf 3825508373)) (node (lf 121510733439179) (lf 6936741465019331723284) (lf 121510733439179) (lf 121510733439179)) (lf 2023647)) (node (node (lf 84628054252200188107194376) (lf 6715398548333900709904) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 102816351084699) (lf 860285394489851912) (lf 102816351084699) (lf 102816351084699)) (node (lf 1990887) (lf 8707709969688055742500) (lf 1990887) (lf 1990887)) (lf 3211559)) (node (node (lf 1826977) (lf 1080963973643681816) (lf 1826977) (lf 1826977)) (node (lf 14430101703) (lf 860288695843356722) (lf 14430101703) (lf 14430101703)) (node (lf 16175177963) (lf 6936777505910978658346) (lf 16175177963) (lf 16175177963)) (lf 3162451)))) (node (node (node (node (lf 1597573) (lf 3195235) (lf 1597573) (lf 1597573)) (node (lf 6509830161) (lf 1134999475544096796) (lf 6509830161) (lf 6509830161)) (node (lf 13893197963) (lf 13288333382) (lf 13893197963) (lf 13893197963)) (node (lf 8855513644349823500462) (lf 909828284765110320) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 9597722763) (lf 1376419) (lf 9597722763) (lf 9597722763)) (node (lf 26941189316623) (lf 1080983768611553370) (lf 26941189316623) (lf 26941189316623)) (node (lf 12470404365078690807826) (lf 8117306059743079727116) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 8389615675) (lf 936852083566051388) (lf 8389615675) (lf 8389615675))) (node (node (lf 1812111379) (lf 1117005968225271886) (lf 1812111379) (lf 1812111379)) (node (lf 101717107859607) (lf 7600923345159537033262) (lf 101717107859607) (lf 101717107859607)) (node (lf 14832853149) (lf 1062930883168206868) (lf 14832853149) (lf 14832853149)) (lf 3260675)) (node (node (lf 15944730714125) (lf 8265105194513416765456) (lf 15944730714125) (lf 15944730714125)) (node (lf 139100906021021) (lf 9932890132) (lf 139100906021021) (lf 139100906021021)) (node (lf 7047274535) (lf 90166933520420) (lf 7047274535) (lf 7047274535)) (lf 3359031))) (node (node (node (lf 4630618117) (lf 3441009) (lf 4630618117) (lf 4630618117)) (node (lf 1351717) (lf 9150404801462079504412) (lf 1351717) (lf 1351717)) (node (lf 120960239353996) (lf 6789032397843495747592) (lf 120960239353996) (lf 120960239353996)) (node (lf 132507124990160) (lf 557104) (lf 132507124990160) (lf 132507124990160))) (node (node (lf 86321394720907) (lf 12483584058) (lf 86321394720907) (lf 86321394720907)) (node (lf 62126769446959) (lf 138550143057966) (lf 62126769446959) (lf 62126769446959)) (node (lf 1802388) (lf 101164465455116) (lf 1802388) (lf 1802388)) (node (lf 2072701) (lf 114356189265988) (lf 2072701) (lf 2072701))) (node (node (lf 1677893637) (lf 1080943082922508304) (lf 1677893637) (lf 1677893637)) (node (lf 4362543129) (lf 9150666020136072118318) (lf 4362543129) (lf 4362543129)) (node (lf 778327) (lf 6936741473815424745508) (lf 778327) (lf 778327)) (lf 3457297)) (node (node (lf 121506572230797) (lf 1116978477548142616) (lf 121506572230797) (lf 121506572230797)) (node (lf 35738222010417) (lf 122606553071652) (lf 35738222010417) (lf 35738222010417)) (node (lf 1621361844068098150) (lf 8707691956389057855526) (lf 1621361844068098150) (lf 1621361844068098150)) (lf 3522881))) (node (node (node (lf 4764917767) (lf 3416479) (lf 4764917767) (lf 4764917767)) (node (lf 100616656707719) (lf 11678318638) (lf 100616656707719) (lf 100616656707719)) (node (lf 8781650092566125297806) (lf 8707610875103090622472) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 8121147447) (lf 936846586007912498) (lf 8121147447) (lf 8121147447))) (node (node (lf 13892722831) (lf 15033172035) (lf 13892722831) (lf 13892722831)) (node (lf 837769598262853778) (lf 117660629778496) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 66526426882073) (lf 9396092940) (lf 66526426882073) (lf 66526426882073)) (node (lf 1056891) (lf 114356189331536) (lf 1056891) (lf 1056891))) (node (node (lf 14429642887) (lf 1134999474738790416) (lf 14429642887) (lf 14429642887)) (node (lf 67623924949035) (lf 9150666030031676768320) (lf 67623924949035) (lf 67623924949035)) (node (lf 1013431976714698912) (lf 7305739405685070168100) (lf 1013431976714698912) (lf 1013431976714698912)) (lf 3359007)) (node (node (lf 270359) (lf 15033171992) (lf 270359) (lf 270359)) (node (lf 1630403) (lf 14966669354) (lf 1630403) (lf 1630403)) (node (lf 16846250155) (lf 91266445148198) (lf 16846250155) (lf 16846250155)) (lf 3293515))) (node (node (node (lf 1188963496839159814) (lf 11275624472) (lf 1188963496839159814) (lf 1188963496839159814)) (node (lf 101166412497032) (lf 864791195288076342) (lf 101166412497032) (lf 101166412497032)) (node (lf 14027448465) (lf 990866690986770440) (lf 14027448465) (lf 14027448465)) (node (lf 66528440295513) (lf 936849884542795832) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 44533509529617) (lf 1008906383028650038) (lf 44533509529617) (lf 44533509529617)) (node (lf 1387141674337452052) (lf 123159932829786) (lf 1387141674337452052) (lf 1387141674337452052)) (node (lf 9224371956933029675162) (lf 846758097833033748) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 1126035162746568894)) (node (node (lf 6107144219) (lf 8855220860888101011472) (lf 6107144219) (lf 6107144219)) (node (lf 9224227824150620029082) (lf 9127583752) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1990851) (lf 90165859614756) (lf 1990851) (lf 1990851)) (lf 3162411)) (node (node (lf 1826971) (lf 1080969471201902616) (lf 1826971) (lf 1826971)) (node (lf 14430036103) (lf 14966734898) (lf 14430036103) (lf 14430036103)) (node (lf 16980517101) (lf 909820588183814186) (lf 16980517101) (lf 16980517101)) (lf 3277145))))) (node (node (node (node (node (lf 90117) (lf 3277149) (lf 90117) (lf 90117)) (node (lf 1826959) (lf 1008926169741606936) (lf 1826959) (lf 1826959)) (node (lf 13960265864) (lf 14966784056) (lf 13960265864) (lf 13960265864)) (node (lf 7584210991) (lf 11409063978) (lf 7584210991) (lf 7584210991))) (node (node (lf 11342520453) (lf 100066497314840) (lf 11342520453) (lf 11342520453)) (node (lf 102816082649227) (lf 963875884648546368) (lf 102816082649227) (lf 102816082649227)) (node (lf 1712273) (lf 120955406614536) (lf 1712273) (lf 1712273)) (node (lf 13872496543862660726840) (lf 12348751928) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 114908697059469) (lf 963872585778118714) (lf 114908697059469) (lf 114908697059469)) (node (lf 65424767508519) (lf 136354475212896) (lf 65424767508519) (lf 65424767508519)) (node (lf 53332555816989) (lf 828743699860488212) (lf 53332555816989) (lf 53332555816989)) (lf 8658034801)) (node (node (lf 85232590957988797898440714) (lf 9150404794865009737744) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 35738222026781) (lf 860290892316508172) (lf 35738222026781) (lf 35738222026781)) (node (lf 7047258181) (lf 8117459195324550135844) (lf 7047258181) (lf 7047258181)) (lf 3440943))) (node (node (node (lf 1335435) (lf 3211625) (lf 1335435) (lf 1335435)) (node (lf 12953329809) (lf 113260167282716) (lf 12953329809) (lf 12953329809)) (node (lf 14832771275) (lf 13959422032) (lf 14832771275) (lf 14832771275)) (node (lf 62129722695761) (lf 1062950674377408560) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 13624270987) (lf 102265857007674) (lf 13624270987) (lf 13624270987)) (node (lf 91277957943850287122137102) (lf 1117024660258488432) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 16309248211) (lf 747674508521160716) (lf 16309248211) (lf 16309248211)) (node (lf 114248065300118170422165562) (lf 8707854098070271393852) (lf 114248065300118170422165562) (lf 114248065300118170422165562))) (node (node (lf 14161191059) (lf 1117024657037197347) (lf 14161191059) (lf 14161191059)) (node (lf 9076653869361651925158) (lf 9150449847353957941294) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 16980386013) (lf 114359142055956) (lf 16980386013) (lf 16980386013)) (lf 3178761)) (node (node (lf 51131384569869) (lf 8855446040869469945872) (lf 51131384569869) (lf 51131384569869)) (node (lf 138551150198940) (lf 860285396368900132) (lf 138551150198940) (lf 138551150198940)) (node (lf 16040911015) (lf 1062939679261524004) (lf 16040911015) (lf 16040911015)) (lf 3359035))) (node (node (node (lf 10000343173) (lf 3252619) (lf 10000343173) (lf 10000343173)) (node (lf 1026913085091496068) (lf 8265006121918684200988) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 1695823) (lf 6789068426640514777096) (lf 1695823) (lf 1695823)) (node (lf 8255332403) (lf 6980042800) (lf 8255332403) (lf 8255332403))) (node (node (lf 10537279629) (lf 13087801408) (lf 10537279629) (lf 10537279629)) (node (lf 1369155862660497424) (lf 119858981978166) (lf 1369155862660497424) (lf 1369155862660497424)) (node (lf 103367511432038939215151126) (lf 909804095509397516) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 14020102025499227422780) (lf 720964) (lf 14020102025499227422780) (lf 14020102025499227422780))) (node (node (lf 1237015) (lf 7600761199080276983824) (lf 1237015) (lf 1237015)) (node (lf 136902151184567) (lf 8855301948771138011194) (lf 136902151184567) (lf 136902151184567)) (node (lf 1827023) (lf 828752495148138532) (lf 1827023) (lf 1827023)) (lf 3375385)) (node (node (lf 121506840682637) (lf 117659019165720) (lf 121506840682637) (lf 121506840682637)) (node (lf 96718788228421268288176160) (lf 14966620196) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (node (lf 7315742795) (lf 8707709970787567370278) (lf 7315742795) (lf 7315742795)) (lf 3260741))) (node (node (node (lf 13355786375) (lf 3408255) (lf 13355786375) (lf 13355786375)) (node (lf 8486285992611741450374) (lf 14362673238) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 53331750412305) (lf 97865662087176) (lf 53331750412305) (lf 53331750412305)) (node (lf 16712130803) (lf 11946229810) (lf 16712130803) (lf 16712130803))) (node (node (lf 13892968591) (lf 16644333688) (lf 13892968591) (lf 13892968591)) (node (lf 3825623077) (lf 138551351017536) (lf 3825623077) (lf 3825623077)) (node (lf 67626206978123) (lf 90169885884436) (lf 67626206978123) (lf 67626206978123)) (node (lf 974959) (lf 129749620686936) (lf 974959) (lf 974959))) (node (node (lf 31337759285257) (lf 113259361976336) (lf 31337759285257) (lf 31337759285257)) (node (lf 94905178124558541550665754) (lf 9150666042126304673878) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 106994141370981130044981282) (lf 101166076067876) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3522847)) (node (node (lf 188431) (lf 927837185984806936) (lf 188431) (lf 188431)) (node (lf 1459221259480481796) (lf 14965833776) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 68727060930661) (lf 828755793683021866) (lf 68727060930661) (lf 68727060930661)) (lf 3457359)))) (node (node (node (node (lf 90119) (lf 3408225) (lf 90119) (lf 90119)) (node (lf 2214830097) (lf 1135030259721961496) (lf 2214830097) (lf 2214830097)) (node (lf 58829979639883) (lf 6979878975) (lf 58829979639883) (lf 58829979639883)) (node (lf 16175194319) (lf 846774590507466800) (lf 16175194319) (lf 16175194319))) (node (node (lf 1006739467) (lf 123156241842200) (lf 1006739467) (lf 1006739467)) (node (lf 1053944579064422562) (lf 1008919577503727694) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 16175079633) (lf 666609716570521612) (lf 16175079633) (lf 16175079633)) (node (lf 16712122552) (lf 909830483788464188) (lf 16712122552) (lf 16712122552))) (node (node (lf 720655664502898824) (lf 1116994973108994106) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 93694038668630720082395158) (lf 138555109113976) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 1567305453124927516) (lf 828743702276407316) (lf 1567305453124927516) (lf 1567305453124927516)) (lf 8657969217)) (node (node (lf 14698127515) (lf 7600923328666862616592) (lf 14698127515) (lf 14698127515)) (node (lf 68723570860061) (lf 860277698713649172) (lf 68723570860061) (lf 68723570860061)) (node (lf 6778560549) (lf 909817291662245924) (lf 6778560549) (lf 6778560549)) (lf 3211569))) (node (node (node (lf 7158066364012550996100) (lf 3178861) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 303139) (lf 131951865233436) (lf 303139) (lf 303139)) (node (lf 14832722061) (lf 120959097700444) (lf 14832722061) (lf 14832722061)) (node (lf 70926084153393) (lf 103361072824368) (lf 70926084153393) (lf 70926084153393))) (node (node (lf 1155085) (lf 123156577935456) (lf 1155085) (lf 1155085)) (node (lf 131403384938639) (lf 105564793733166) (lf 131403384938639) (lf 131403384938639)) (node (lf 8929206034056095482002) (lf 828739301008605196) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16980598971) (lf 129754989428796) (lf 16980598971) (lf 16980598971))) (node (node (lf 14161240211) (lf 9663873040) (lf 14161240211) (lf 14161240211)) (node (lf 1515577) (lf 8265105211006091182126) (lf 1515577) (lf 1515577)) (node (lf 139103322218653) (lf 9932963860) (lf 139103322218653) (lf 139103322218653)) (lf 3326217)) (node (node (lf 85837127663781805736280076) (lf 92369445945368) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 516151) (lf 105014366863396) (lf 516151) (lf 516151)) (node (lf 1108016365720617126) (lf 846767993437683750) (lf 1108016365720617126) (lf 1108016365720617126)) (lf 3522875))) (node (node (node (lf 11074183301) (lf 3506553) (lf 11074183301) (lf 11074183301)) (node (lf 56628540203047) (lf 8265069172313467502620) (lf 56628540203047) (lf 56628540203047)) (node (lf 100949364644899552838074382) (lf 6936714436824497684488) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 16846315731) (lf 852016) (lf 16846315731) (lf 16846315731))) (node (node (lf 1140973579) (lf 14362632278) (lf 1140973579) (lf 1140973579)) (node (lf 7717969971) (lf 138550679928886) (lf 7717969971) (lf 7717969971)) (node (lf 1108007568553951430) (lf 76972793823244) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 139105067180221) (lf 852036) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 5838675991) (lf 9297861653864642740240) (lf 5838675991) (lf 5838675991)) (node (lf 136352328261814) (lf 8265069192104676802624) (lf 136352328261814) (lf 136352328261814)) (node (lf 106390194929471084095537232) (lf 90165859450916) (lf 106390194929471084095537232) (lf 106390194929471084095537232)) (lf 3490073)) (node (node (lf 121508719730829) (lf 11677319192) (lf 121508719730829) (lf 121508719730829)) (node (lf 106115624304824) (lf 860288695306485802) (lf 106115624304824) (lf 106115624304824)) (node (lf 16040960235) (lf 1062940778772856870) (lf 16040960235) (lf 16040960235)) (lf 3211591))) (node (node (node (lf 13355901063) (lf 3539327) (lf 13355901063) (lf 13355901063)) (node (lf 92919941079177) (lf 16644374648) (lf 92919941079177) (lf 92919941079177)) (node (lf 1513262256791076880) (lf 101164197019656) (lf 1513262256791076880) (lf 1513262256791076880)) (node (lf 16577880279) (lf 936849882932084792) (lf 16577880279) (lf 16577880279))) (node (node (lf 26939175854093) (lf 16913031292) (lf 26939175854093) (lf 26939175854093)) (node (lf 3422855189) (lf 136353267253326) (lf 3422855189) (lf 3422855189)) (node (lf 67626072629275) (lf 747678907909849108) (lf 67626072629275) (lf 67626072629275)) (node (lf 2056415) (lf 15838576744) (lf 2056415) (lf 2056415))) (node (node (lf 84628054252200188107210772) (lf 131951059927056) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 138001394393267) (lf 9298276037806919712880) (lf 138001394393267) (lf 138001394393267)) (node (lf 1876163) (lf 7674692301558441803812) (lf 1876163) (lf 1876163)) (lf 3309861)) (node (node (lf 1319063) (lf 1080959575597105176) (lf 1319063) (lf 1319063)) (node (lf 47834057990151) (lf 1564720) (lf 47834057990151) (lf 47834057990151)) (node (lf 1639378441399517284) (lf 936842186350526506) (lf 1639378441399517284) (lf 1639378441399517284)) (lf 3211601)))) (node (node (node (node (lf 1138821) (lf 3514795) (lf 1138821) (lf 1138821)) (node (lf 4362346521) (lf 981877088213221404) (lf 4362346521) (lf 4362346521)) (node (lf 12175328519691862294538) (lf 1564740) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 16040911055) (lf 846777889042399280) (lf 16040911055) (lf 16040911055))) (node (node (lf 2885902347) (lf 13087506460) (lf 2885902347) (lf 2885902347)) (node (lf 1433647) (lf 1117010366607327318) (lf 1433647) (lf 1433647)) (node (lf 63228026216531) (lf 738667309266403340) (lf 63228026216531) (lf 63228026216531)) (node (lf 2056315) (lf 1062952873400762428) (lf 2056315) (lf 2056315))) (node (node (lf 936836693155233928) (lf 981897979403911246) (lf 936836693155233928) (lf 936836693155233928)) (node (lf 101717107957927) (lf 7084387489496965791790) (lf 101717107957927) (lf 101717107957927)) (node (lf 139103322218715) (lf 8707709960891962720276) (lf 139103322218715) (lf 139103322218715)) (lf 3195139)) (node (node (lf 14698111115) (lf 9150449830861283524624) (lf 14698111115) (lf 14698111115)) (node (lf 8389107741) (lf 105013293121556) (lf 8389107741) (lf 8389107741)) (node (lf 7449944167) (lf 936838889426518052) (lf 7449944167) (lf 7449944167)) (lf 3375413))) (node (node (node (lf 2483101701) (lf 3342701) (lf 2483101701) (lf 2483101701)) (node (lf 1368227) (lf 8855220867485170778140) (lf 1368227) (lf 1368227)) (node (lf 15906513037) (lf 1826920) (lf 15906513037) (lf 15906513037)) (node (lf 111225898279995991730552880) (lf 5906137136) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 1206980094371930122) (lf 13087653934) (lf 1206980094371930122) (lf 1206980094371930122)) (node (lf 1071961176664227982) (lf 123156980039726) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 14765670548) (lf 97865930522636) (lf 14765670548) (lf 14765670548)) (node (lf 16846250171) (lf 111057654333508) (lf 16846250171) (lf 16846250171))) (node (node (lf 1677893651) (lf 927820693310210064) (lf 1677893651) (lf 1677893651)) (node (lf 35737953558553) (lf 9150566940944269787182) (lf 35737953558553) (lf 35737953558553)) (node (lf 16980353181) (lf 7674593222366639472676) (lf 16980353181) (lf 16980353181)) (lf 3293453)) (node (node (lf 103914386186389) (lf 981870486713761816) (lf 103914386186389) (lf 103914386186389)) (node (lf 1564855) (lf 936853736860024868) (lf 1564855) (lf 1564855)) (node (lf 13282196226605860044900) (lf 7674647266661679644710) (lf 13282196226605860044900) (lf 13282196226605860044900)) (lf 3440961))) (node (node (node (lf 2617319431) (lf 3244411) (lf 2617319431) (lf 2617319431)) (node (lf 100617059377319) (lf 9150566931048665137180) (lf 100617059377319) (lf 100617059377319)) (node (lf 113813078204559) (lf 8117306057544056471560) (lf 113813078204559) (lf 113813078204559)) (node (lf 2023543) (lf 1062947375842623538) (lf 2023543) (lf 2023543))) (node (node (lf 9731956875) (lf 14631329882) (lf 9731956875) (lf 9731956875)) (node (lf 133603213631667) (lf 136351925076026) (lf 133603213631667) (lf 133603213631667)) (node (lf 9076798001593970114710) (lf 76972793987084) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 139104999932092) (lf 129755660517446) (lf 139104999932092) (lf 139104999932092))) (node (node (lf 12282159251) (lf 927833891879370768) (lf 12282159251) (lf 12282159251)) (node (lf 1531963) (lf 9150548936441364922432) (lf 1531963) (lf 1531963)) (node (lf 106390194929471083827036192) (lf 8707664933691781955620) (lf 106390194929471083827036192) (lf 106390194929471083827036192)) (lf 3440925)) (node (node (lf 8117414155484147122316) (lf 13825064984) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 581699) (lf 990896932791222314) (lf 581699) (lf 581699)) (node (lf 16040943819) (lf 936839988938145830) (lf 16040943819) (lf 16040943819)) (lf 3162443))) (node (node (node (lf 13745036271621) (lf 927831143100301328) (lf 13745036271621) (lf 13745036271621)) (node (lf 101166412513444) (lf 1008901985317683246) (lf 101166412513444) (lf 101166412513444)) (node (lf 16174948559) (lf 8707709954294892953608) (lf 16174948559) (lf 16174948559)) (node (lf 16577650871) (lf 12348588088) (lf 16577650871) (lf 16577650871))) (node (node (lf 44531361882121) (lf 864791194952532022) (lf 44531361882121) (lf 44531361882121)) (node (lf 4093943829) (lf 131955757547606) (lf 4093943829) (lf 4093943829)) (node (lf 138003542139091) (lf 765693306419363860) (lf 138003542139091) (lf 138003542139091)) (lf 2023615)) (node (node (lf 1269787) (lf 6862972500923845558288) (lf 1269787) (lf 1269787)) (node (lf 138001260109995) (lf 860290892048072712) (lf 138001260109995) (lf 138001260109995)) (node (lf 1892515) (lf 103365099356196) (lf 1892515) (lf 1892515)) (lf 3227943)) (node (node (lf 1269911) (lf 1116992771199516696) (lf 1269911) (lf 1269911)) (node (lf 15503843527) (lf 105015306387506) (lf 15503843527) (lf 15503843527)) (node (lf 16980484331) (lf 7674647268860702900266) (lf 16980484331) (lf 16980484331)) (lf 3359063)))) (node (node (node (node (lf 1138823) (lf 3228003) (lf 1138823) (lf 1138823)) (node (lf 6510092321) (lf 95667980976156) (lf 6510092321) (lf 6510092321)) (node (lf 15772377291) (lf 14966898758) (lf 15772377291) (lf 15772377291)) (node (lf 1974385) (lf 936849882931986480) (lf 1974385) (lf 1974385))) (node (node (lf 10403029131) (lf 1376323) (lf 10403029131) (lf 10403029131)) (node (lf 61026184060967) (lf 1135026964140097626) (lf 61026184060967) (lf 61026184060967)) (node (lf 102158438020456222074355730) (lf 738667311682322444) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 8255332443) (lf 8707800054874742849596) (lf 8255332443) (lf 8255332443))) (node (node (lf 3422724115) (lf 1135020366734786638) (lf 3422724115) (lf 3422724115)) (node (lf 135802102669479) (lf 7896071250339426730030) (lf 135802102669479) (lf 135802102669479)) (node (lf 16980353243) (lf 9932668948) (lf 16980353243) (lf 16980353243)) (lf 3293443)) (node (node (lf 51129237069837) (lf 8855401004873196158992) (lf 51129237069837) (lf 51129237069837)) (node (lf 139101174472861) (lf 14966489108) (lf 139101174472861) (lf 139101174472861)) (node (lf 7986798663) (lf 11006574628) (lf 7986798663) (lf 7986798663)) (lf 3408183))) (node (node (node (lf 2483200005) (lf 3457393) (lf 2483200005) (lf 2483200005)) (node (lf 1315106069256880132) (lf 7084387479601361141788) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 129756332376204) (lf 6936606350433440595976) (lf 129756332376204) (lf 129756332376204)) (node (lf 16175186128) (lf 108857557303344) (lf 16175186128) (lf 16175186128))) (node (node (lf 9731940491) (lf 13087752250) (lf 9731940491) (lf 9731940491)) (node (lf 62125695688721) (lf 102266795671606) (lf 62125695688721) (lf 62125695688721)) (node (lf 1761367) (lf 846753700323491852) (lf 1761367) (lf 1761367)) (node (lf 68727732019293) (lf 1062963868517138500) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 10182728842672787832836) (lf 1116971880478343184) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 8120705081) (lf 9298239972726016966702) (lf 8120705081) (lf 8120705081)) (node (lf 778319) (lf 765702101170208804) (lf 778319) (lf 778319)) (lf 3490065)) (node (node (lf 88521223348365) (lf 1134992876326060056) (lf 88521223348365) (lf 88521223348365)) (node (lf 70922862534705) (lf 105014367158308) (lf 70922862534705) (lf 70922862534705)) (node (lf 1621361844068098148) (lf 101166210285606) (lf 1621361844068098148) (lf 1621361844068098148)) (lf 3547567))) (node (node (node (lf 4765048839) (lf 3506557) (lf 4765048839) (lf 4765048839)) (node (lf 127005875314855) (lf 12215189558) (lf 127005875314855) (lf 127005875314855)) (node (lf 8781650092566125265038) (lf 91268592222216) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 7986896983) (lf 114361155321906) (lf 7986896983) (lf 7986896983))) (node (node (lf 11745222795) (lf 15033983072) (lf 11745222795) (lf 11745222795)) (node (lf 1089973376620322978) (lf 119859653066816) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 66526963769369) (lf 129751768203276) (lf 66526963769369) (lf 66526963769369)) (node (lf 1056887) (lf 1062963868517204048) (lf 1056887) (lf 1056887))) (node (node (lf 14429905047) (lf 95667175669776) (lf 14429905047) (lf 14429905047)) (node (lf 67623924949019) (lf 9298239982621621616704) (lf 67623924949019) (lf 67623924949019)) (node (lf 123709957996704) (lf 7674674287159932289060) (lf 123709957996704) (lf 123709957996704)) (lf 3408159)) (node (node (lf 270351) (lf 16107044888) (lf 270351) (lf 270351)) (node (lf 1663171) (lf 101159298072624) (lf 1663171) (lf 1663171)) (node (lf 15772246187) (lf 120957419880486) (lf 15772246187) (lf 15772246187)) (lf 3342667))) (node (node (node (lf 1188963496839159812) (lf 286744) (lf 1188963496839159812) (lf 1188963496839159812)) (node (lf 1400875) (lf 963870387090407478) (lf 1400875) (lf 1400875)) (node (lf 123709085573265) (lf 1062924286098440200) (lf 123709085573265) (lf 123709085573265)) (node (lf 66527500640313) (lf 8707800052675719594040) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 82209907356971112272592904) (lf 1080963977066709046) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (node (lf 1387141674337337364) (lf 131956025983066) (lf 1387141674337337364) (lf 1387141674337337364)) (node (lf 9224371956933029609626) (lf 81368424251412) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 8658067577)) (node (node (lf 3959644179) (lf 9150368766067990708240) (lf 3959644179) (lf 3959644179)) (node (lf 9224227824150619963546) (lf 14966390792) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1990819) (lf 990882084149559332) (lf 1990819) (lf 1990819)) (lf 3195179)) (node (node (lf 1237135) (lf 1116998268757737496) (lf 1237135) (lf 1237135)) (node (lf 8486466157489704943750) (lf 860290895269298232) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16980484325) (lf 936842186350690346) (lf 16980484325) (lf 16980484325)) (lf 3359067))))) (node (node (node (node (node (lf 155653) (lf 3342685) (lf 155653) (lf 155653)) (node (lf 8191210140627507527822) (lf 1080983764853276696) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 1622152) (lf 105015977771068) (lf 1622152) (lf 1622152)) (node (lf 7449731119) (lf 111062083518506) (lf 7449731119) (lf 7449731119))) (node (node (lf 11342585993) (lf 102265520603160) (lf 11342585993) (lf 11342585993)) (node (lf 129205167055019) (lf 1008911880922333248) (lf 129205167055019) (lf 129205167055019)) (node (lf 16175079633) (lf 9127657480) (lf 16175079633) (lf 16175079633)) (node (lf 113643749955258445145505848) (lf 1062950674377801784) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 88520417976457) (lf 981886984287633466) (lf 88520417976457) (lf 88520417976457)) (node (lf 30239992635415) (lf 138553498501216) (lf 30239992635415) (lf 30239992635415)) (node (lf 68725718605853) (lf 7305739396888977145876) (lf 68725718605853) (lf 68725718605853)) (lf 8658034785)) (node (node (lf 10537361555) (lf 7084387473004291375120) (lf 10537361555) (lf 10537361555)) (node (lf 68723839311931) (lf 12818939916) (lf 68723839311931) (lf 68723839311931)) (node (lf 7047258149) (lf 8707755005684329529380) (lf 7047258149) (lf 7047258149)) (lf 3506479))) (node (node (node (lf 1597579) (lf 3228009) (lf 1597579) (lf 1597579)) (node (lf 15100813457) (lf 117658213859356) (lf 15100813457) (lf 15100813457)) (node (lf 15906513099) (lf 14093639762) (lf 15906513099) (lf 15906513099)) (node (lf 62129722695729) (lf 12348489776) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 11476885643) (lf 105564391891008) (lf 11476885643) (lf 11476885643)) (node (lf 96218744414351) (lf 1135039058768003184) (lf 96218744414351) (lf 96218744414351)) (node (lf 14698569875) (lf 8707610877302113878028) (lf 14698569875) (lf 14698569875)) (node (lf 16980599027) (lf 120958896275516) (lf 16980599027) (lf 16980599027))) (node (node (lf 12013723795) (lf 1117024657037197379) (lf 12013723795) (lf 12013723795)) (node (lf 9076653869361651925142) (lf 9298023799943902789678) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 15101304989) (lf 990873288056700948) (lf 15101304989) (lf 15101304989)) (lf 3211529)) (node (node (lf 85835946946058649289785356) (lf 9150593946049359642640) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 138551351550108) (lf 1004400584444756004) (lf 138551351550108) (lf 138551351550108)) (node (lf 16577781959) (lf 11006705700) (lf 16577781959) (lf 16577781959)) (lf 3391803))) (node (node (node (lf 11074084997) (lf 3375481) (lf 11074084997) (lf 11074084997)) (node (lf 1026913085091496068) (lf 8855301932278463594524) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 44535523139655) (lf 666607516205088776) (lf 44535523139655) (lf 44535523139655)) (node (lf 7718199347) (lf 720944) (lf 7718199347) (lf 7718199347))) (node (node (lf 10537246853) (lf 13825761358) (lf 10537246853) (lf 10537246853)) (node (lf 1369155863667154960) (lf 123157516910646) (lf 1369155863667154960) (lf 1369155863667154960)) (node (lf 103367511432038939215052822) (lf 936825693676273676) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 114852675792889672121417788) (lf 120953259130948) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 1677910035) (lf 8264843985735028801552) (lf 1677910035) (lf 1677910035)) (node (lf 136901614297257) (lf 9150449853951027707962) (lf 136901614297257) (lf 136901614297257)) (node (lf 1843297) (lf 846766893926055972) (lf 1843297) (lf 1843297)) (lf 3408153)) (node (node (lf 103914386137229) (lf 123156577386520) (lf 103914386137229) (lf 103914386137229)) (node (lf 96718788228421268019740704) (lf 12819152934) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 7315742763) (lf 103365233573926) (lf 7315742763) (lf 7315742763)) (lf 3293509))) (node (node (node (lf 11208351879) (lf 3441023) (lf 11208351879) (lf 11208351879)) (node (lf 8486322021408760414342) (lf 14631108698) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 62127843434513) (lf 828737102790721544) (lf 62127843434513) (lf 62127843434513)) (node (lf 16712130791) (lf 129754318340146) (lf 16712130791) (lf 16712130791))) (node (node (lf 7600842263877932630150) (lf 16643981379) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 3825623061) (lf 117661569302606) (lf 3825623061) (lf 3825623061)) (node (lf 51133398212635) (lf 6789149498030877360148) (lf 51133398212635) (lf 51133398212635)) (node (lf 115457138689183988937637950) (lf 852056) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 48929945329673) (lf 117657408552976) (lf 48929945329673) (lf 48929945329673)) (node (lf 94905178124558541550600218) (lf 9150666044325327929434) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1892581) (lf 846766894463025188) (lf 1892581) (lf 1892581)) (lf 3178789)) (node (node (lf 778263) (lf 963865983540641816) (lf 778263) (lf 778263)) (node (lf 1459221259480481796) (lf 122609505796144) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 13429788193594314408036) (lf 846770192460939306) (lf 13429788193594314408036) (lf 13429788193594314408036)) (lf 3490127)))) (node (node (node (node (lf 155659) (lf 3440993) (lf 155659) (lf 155659)) (node (lf 4362346525) (lf 1117024657037197336) (lf 4362346525) (lf 4362346525)) (node (lf 50033081278475) (lf 12818645060) (lf 50033081278475) (lf 50033081278475)) (node (lf 16175194287) (lf 97861098684464) (lf 16175194287) (lf 16175194287))) (node (node (lf 1812045835) (lf 10469269532) (lf 1812045835) (lf 1812045835)) (node (lf 1053937981793255562) (lf 1080977171541786702) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 16174948497) (lf 81373255860236) (lf 16174948497) (lf 16174948497)) (node (lf 16712122552) (lf 936852081955340348) (lf 16712122552) (lf 16712122552))) (node (node (lf 7674566190327676371080) (lf 927847087293972544) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 93696104730989123407855654) (lf 7084369475098456277038) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1567320846287716380) (lf 8707691946493453205524) (lf 1567320846287716380) (lf 1567320846287716380)) (lf 8657838145)) (node (node (lf 12550627475) (lf 7896071233846752313360) (lf 12550627475) (lf 12550627475)) (node (lf 4362575901) (lf 1004392886789505044) (lf 4362575901) (lf 4362575901)) (node (lf 15906676901) (lf 8707773020082839044132) (lf 15906676901) (lf 15906676901)) (lf 3244337))) (node (node (node (lf 1089541) (lf 3195245) (lf 1089541) (lf 1089541)) (node (lf 319523) (lf 136349911810076) (lf 319523) (lf 319523)) (node (lf 15906463885) (lf 14967079004) (lf 15906463885) (lf 15906463885)) (node (lf 62129454063665) (lf 1062952873400696880) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 15944059559947) (lf 131952670957680) (lf 15944059559947) (lf 15944059559947)) (node (lf 855780147877691534) (lf 113261375242286) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 14832787605) (lf 909804095509233676) (lf 14832787605) (lf 14832787605)) (node (lf 16846315739) (lf 13288128580) (lf 16846315739) (lf 16846315739))) (node (node (lf 14161436819) (lf 783705503086870544) (lf 14161436819) (lf 14161436819)) (node (lf 4362543159) (lf 8855401021365870575662) (lf 4362543159) (lf 4362543159)) (node (lf 2072797) (lf 129752305074196) (lf 2072797) (lf 2072797)) (lf 3178765)) (node (node (lf 85837127663780156267462668) (lf 10469212184) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 516143) (lf 122606552907812) (lf 516143) (lf 516143)) (node (lf 66528037642343) (lf 936839987327270950) (lf 66528037642343) (lf 66528037642343)) (lf 3350935))) (node (node (node (lf 1105927) (lf 3539321) (lf 1105927) (lf 1105927)) (node (lf 10847144912193109418018) (lf 8855364982673246896156) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 131405666967755) (lf 738665110243147784) (lf 131405666967755) (lf 131405666967755)) (node (lf 16846315699) (lf 15838576688) (lf 16846315699) (lf 16846315699))) (node (node (lf 3154255887) (lf 14362001475) (lf 3154255887) (lf 3154255887)) (node (lf 32439284424723) (lf 105565599039546) (lf 32439284424723) (lf 32439284424723)) (node (lf 999917328870719638) (lf 1062926485121695756) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 139104127525053) (lf 15838576708) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 3691175955) (lf 11275468816) (lf 3691175955) (lf 3691175955)) (node (lf 136351858475176) (lf 8855365002464456196160) (lf 136351858475176) (lf 136351858475176)) (node (lf 106389051217826615441096736) (lf 990882084149395492) (lf 106389051217826615441096736) (lf 106389051217826615441096736)) (lf 3244315)) (node (node (lf 8117288054694580748428) (lf 12214255640) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 106115624304800) (lf 860290894329774122) (lf 106115624304800) (lf 106115624304800)) (node (lf 16846266603) (lf 11140628518) (lf 16846266603) (lf 16846266603)) (lf 3227975))) (node (node (node (lf 13356032135) (lf 11275624515) (lf 13356032135) (lf 13356032135)) (node (lf 101716168335497) (lf 16912810108) (lf 101716168335497) (lf 101716168335497)) (node (lf 1513271052884099088) (lf 846751501300236296) (lf 1513271052884099088) (lf 1513271052884099088)) (node (lf 16577880247) (lf 101160975892536) (lf 16577880247) (lf 16577880247))) (node (node (lf 26939175854089) (lf 864786790262095907) (lf 26939175854089) (lf 26939175854089)) (node (lf 4094107685) (lf 138552290541646) (lf 4094107685) (lf 4094107685)) (node (lf 104576584825608357357961242) (lf 91269397528596) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 2056383)) (node (node (lf 84628054252196339615170568) (lf 136349106503696) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 103916399583387) (lf 860277697908342792) (lf 103916399583387) (lf 103916399583387)) (node (lf 1876131) (lf 846766895805202468) (lf 1876131) (lf 1876131)) (lf 3326245)) (node (node (lf 1319055) (lf 1116988373152940056) (lf 1319055) (lf 1319055)) (node (lf 12027736546106338197510) (lf 778288) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 1639378441600868452) (lf 93464394334250) (lf 1639378441600868452) (lf 1639378441600868452)) (lf 3244369)))) (node (node (node (node (lf 1204357) (lf 3539297) (lf 1204357) (lf 1204357)) (node (lf 6509830169) (lf 1008898685977493532) (lf 6509830169) (lf 6509830169)) (node (lf 14698537163) (lf 778308) (lf 14698537163) (lf 14698537163)) (node (lf 16040911023) (lf 101159633616944) (lf 16040911023) (lf 16040911023))) (node (node (lf 5033385995) (lf 927831143905607708) (lf 5033385995) (lf 5033385995)) (node (lf 26941189349415) (lf 1135024765116842070) (lf 26941189349415) (lf 26941189349415)) (node (lf 50033618214931) (lf 7674584201973245181964) (lf 50033618214931) (lf 50033618214931)) (node (lf 8389615731) (lf 12617023548) (lf 8389615731) (lf 8389615731))) (node (node (lf 936836693155217544) (lf 1008919577168183374) (lf 936836693155217544) (lf 936836693155217544)) (node (lf 101717107957911) (lf 8855274920576303972398) (lf 101717107957911) (lf 101717107957911)) (node (lf 1810651) (lf 103364025614356) (lf 1810651) (lf 1810651)) (lf 3219847)) (node (node (lf 14698373275) (lf 9298023783451228373008) (lf 14698373275) (lf 14698373275)) (node (lf 106115557187741) (lf 122605479165972) (lf 106115557187741) (lf 106115557187741)) (node (lf 7986815079) (lf 8707800041680603316260) (lf 7986815079) (lf 7986815079)) (lf 3391797))) (node (node (node (lf 4630585349) (lf 3285391) (lf 4630585349) (lf 4630585349)) (node (lf 1400995) (lf 9150368772665060474908) (lf 1400995) (lf 1400995)) (node (lf 15906611341) (lf 15839256684) (lf 15906611341) (lf 15906611341)) (node (lf 132507192107217) (lf 120952453627952) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 1206980094170578948) (lf 12215148598) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 8781505959233624260750) (lf 131953073193006) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1720468) (lf 828739304229896204) (lf 1720468) (lf 1720468)) (node (lf 16846119099) (lf 1062960569982206020) (lf 16846119099) (lf 16846119099))) (node (node (lf 1946329107) (lf 963849490866044944) (lf 1946329107) (lf 1946329107)) (node (lf 66524816023607) (lf 8855446057362144362542) (lf 66524816023607) (lf 66524816023607)) (node (lf 794719) (lf 8117315080136474017828) (lf 794719) (lf 794719)) (lf 3326221)) (node (node (lf 121506572230805) (lf 1008892084880637976) (lf 121506572230805) (lf 121506572230805)) (node (lf 1564847) (lf 1004417077119418404) (lf 1564847) (lf 1564847)) (node (lf 1621357445551800420) (lf 97867675353126) (lf 1621357445551800420) (lf 1621357445551800420)) (lf 3473729))) (node (node (node (lf 4764803079) (lf 3375485) (lf 4764803079) (lf 4764803079)) (node (lf 96218610196615) (lf 8855446047466539712540) (lf 96218610196615) (lf 96218610196615)) (node (lf 8781650092566125297862) (lf 8707601867903835865096) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 8121147507) (lf 11945934898) (lf 8121147507) (lf 8121147507))) (node (node (lf 9731956871) (lf 15033172003) (lf 9731956871) (lf 9731956871)) (node (lf 133602945163411) (lf 138550948364346) (lf 133602945163411) (lf 133602945163411)) (node (lf 66526963769431) (lf 9395961868) (lf 66526963769431) (lf 66526963769431)) (node (lf 1139548160517701820) (lf 129755928952906) (lf 1139548160517701820) (lf 1139548160517701820))) (node (node (lf 14429642899) (lf 1008898685172187152) (lf 14429642899) (lf 14429642899)) (node (lf 33539064487979) (lf 8855446067257749012544) (lf 33539064487979) (lf 33539064487979)) (node (lf 123709958095056) (lf 97867541135396) (lf 123709958095056) (lf 123709958095056)) (lf 3490077)) (node (node (lf 8117414157133615890572) (lf 14362001432) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 614467) (lf 1062954526829281322) (lf 614467) (lf 614467)) (node (lf 16040943787) (lf 8707800042780114944038) (lf 16040943787) (lf 16040943787)) (lf 3195211))) (node (node (node (lf 1188959098322862084) (lf 1008895936393117712) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 92919873962120) (lf 1080959579355742254) (lf 92919873962120) (lf 92919873962120)) (node (lf 14027448465) (lf 103363220307976) (lf 14027448465) (lf 14027448465)) (node (lf 9150697582724241866934) (lf 108863999754296) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 44533509398541) (lf 927841589735833654) (lf 44533509398541) (lf 44533509398541)) (node (lf 11363464596172407341076) (lf 136353804124246) (lf 11363464596172407341076) (lf 11363464596172407341076)) (node (lf 9224371956933029675210) (lf 93468420816916) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 1958111)) (node (node (lf 1946378259) (lf 7895990169053459496976) (lf 1946378259) (lf 1946378259)) (node (lf 7010609527555859234970) (lf 990896930509520904) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 1990891) (lf 909817289648930852) (lf 1990891) (lf 1990891)) (lf 3309863)) (node (node (lf 1269903) (lf 963875879145439256) (lf 1269903) (lf 1269903)) (node (lf 13893165191) (lf 105015306682418) (lf 13893165191) (lf 13893165191)) (node (lf 139104396091621) (lf 97867943788586) (lf 139104396091621) (lf 139104396091621)) (lf 3424599)))) (node (node (node (node (lf 1204359) (lf 3309923) (lf 1204359) (lf 1204359)) (node (lf 10805813393) (lf 100066027552796) (lf 10805813393) (lf 10805813393)) (node (lf 14698504331) (lf 13556768842) (lf 14698504331) (lf 14698504331)) (node (lf 62129856946281) (lf 101160975794224) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 11476770955) (lf 1597608) (lf 11476770955) (lf 11476770955)) (node (lf 25841409253391) (lf 1080987067146436704) (lf 25841409253391) (lf 25841409253391)) (node (lf 14698602707) (lf 8707601870102859120652) (lf 14698602707) (lf 14698602707)) (node (lf 8255332411) (lf 114361826410556) (lf 8255332411) (lf 8255332411))) (node (node (lf 10134659219) (lf 1117010366271782998) (lf 10134659219) (lf 10134659219)) (node (lf 100617327796375) (lf 8043645202929371578414) (lf 100617327796375) (lf 100617327796375)) (node (lf 14832853149) (lf 111060607123476) (lf 14832853149) (lf 14832853149)) (lf 3318163)) (node (node (lf 33537050976269) (lf 9150548910053085855760) (lf 33537050976269) (lf 33537050976269)) (node (lf 105565801365660) (lf 1004396186398179364) (lf 105565801365660) (lf 105565801365660)) (node (lf 7986798631) (lf 990882084955062308) (lf 7986798631) (lf 7986798631)) (lf 3424567))) (node (node (node (lf 4630683653) (lf 3482023) (lf 4630683653) (lf 4630683653)) (node (lf 125905424130181) (lf 8855274910680699322396) (lf 125905424130181) (lf 125905424130181)) (node (lf 1062970472298791052) (lf 630578719186059272) (lf 1062970472298791052) (lf 1062970472298791052)) (node (lf 16175169744) (lf 13288128560) (lf 16175169744) (lf 16175169744))) (node (node (lf 10537246859) (lf 12885426211) (lf 10537246859) (lf 10537246859)) (node (lf 62126769446929) (lf 105565330604086) (lf 62126769446929) (lf 62126769446929)) (node (lf 65426915254343) (lf 7453331359479384997900) (lf 65426915254343) (lf 65426915254343)) (node (lf 68726792364093) (lf 13959299140) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 10537312403) (lf 756690508969115664) (lf 10537312403) (lf 10537312403)) (node (lf 8120639513) (lf 8855301946572114755638) (lf 8120639513) (lf 8120639513)) (node (lf 1843423) (lf 8117333094534983532580) (lf 1843423) (lf 1843423)) (lf 3522833)) (node (node (lf 103914654638229) (lf 1376280) (lf 103914654638229) (lf 103914654638229)) (node (lf 96716463925156082222497824) (lf 1062954526426628132) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 1925227) (lf 846767993974652966) (lf 1925227) (lf 1925227)) (lf 3178821))) (node (node (node (lf 9597689991) (lf 3539325) (lf 9597689991) (lf 9597689991)) (node (lf 100617059360903) (lf 12483625018) (lf 100617059360903) (lf 100617059360903)) (node (lf 8781650092016033906830) (lf 828737101985349640) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 7986896951) (lf 990889780731117618) (lf 7986896951) (lf 7986896951))) (node (node (lf 13892706443) (lf 16107462768) (lf 13892706443) (lf 13892706443)) (node (lf 1089971177395601554) (lf 123158187999296) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 1549304248486510616) (lf 6789140490831622602772) (lf 1549304248486510616) (lf 1549304248486510616)) (node (lf 1056879) (lf 13959364688) (lf 1056879) (lf 1056879))) (node (node (lf 963870385950048390) (lf 100065222246416) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 67623924883483) (lf 9150593980134220103758) (lf 67623924883483) (lf 67623924883483)) (node (lf 843877) (lf 828752497295687716) (lf 843877) (lf 843877)) (lf 3440927)) (node (node (lf 221207) (lf 16643981336) (lf 221207) (lf 221207)) (node (lf 1728707) (lf 105015708942384) (lf 1728707) (lf 1728707)) (node (lf 9224444023324234301610) (lf 1062940778773151782) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3359055))) (node (node (node (lf 9731907719) (lf 1335320) (lf 9731907719) (lf 9731907719)) (node (lf 58827831894059) (lf 1080963977402253366) (lf 58827831894059) (lf 58827831894059)) (node (lf 132505178595473) (lf 9127362568) (lf 132505178595473) (lf 132505178595473)) (node (lf 13872528070710259417176) (lf 114361557975096) (lf 13872528070710259417176) (lf 13872528070710259417176))) (node (node (lf 82209907429036952849072140) (lf 1116992774085738550) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 1499191) (lf 136354072559706) (lf 1499191) (lf 1499191)) (node (lf 9224371956382669815962) (lf 81369766428692) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 8658067569)) (node (node (lf 6107127827) (lf 9297942718657935556624) (lf 6107127827) (lf 6107127827)) (node (lf 9224227823600260169882) (lf 860277698176778252) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 8929278100447367282850) (lf 90166933356580) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3244331)) (node (node (lf 1564823) (lf 1008919572671741976) (lf 1564823) (lf 1564823)) (node (lf 14027382921) (lf 891817741928415288) (lf 14027382921) (lf 14027382921)) (node (lf 1135039063399416036) (lf 93464394498090) (lf 1135039063399416036) (lf 1135039063399416036)) (lf 3391835))))) (node (node (node (node (node (lf 286725) (lf 3318163) (lf 286725) (lf 286725)) (node (lf 1318945) (lf 1135026961187029016) (lf 1318945) (lf 1318945)) (node (lf 1704072) (lf 14966816828) (lf 1704072) (lf 1704072)) (node (lf 16175194347) (lf 936842187961401386) (lf 16175194347) (lf 16175194347))) (node (node (lf 756683911430455428) (lf 105564055535640) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 129204361715851) (lf 1080969474960392256) (lf 129204361715851) (lf 129204361715851)) (node (lf 15101206673) (lf 129751499767816) (lf 15101206673) (lf 15101206673)) (node (lf 13872528070709319761976) (lf 12348883000) (lf 13872528070709319761976) (lf 13872528070709319761976))) (node (node (lf 114908697043081) (lf 1008908582051905594) (lf 114908697043081) (lf 114908697043081)) (node (lf 65424633258023) (lf 136355548954736) (lf 65424633258023) (lf 65424633258023)) (node (lf 68725987057693) (lf 7453313349478921994260) (lf 68725987057693) (lf 68725987057693)) (lf 8658034753)) (node (node (lf 10537361547) (lf 8855274904083629555728) (lf 10537361547) (lf 10537361547)) (node (lf 4094124061) (lf 9396019212) (lf 4094124061) (lf 4094124061)) (node (lf 7315693637) (lf 7674755351953225105444) (lf 7315693637) (lf 7315693637)) (lf 3522863))) (node (node (node (lf 1335443) (lf 3309929) (lf 1335443) (lf 1335443)) (node (lf 15101075617) (lf 119857237147676) (lf 15101075617) (lf 15101075617)) (node (lf 14027415693) (lf 1564760) (lf 14027415693) (lf 14027415693)) (node (lf 70926084186161) (lf 103358656905264) (lf 70926084186161) (lf 70926084186161))) (node (node (lf 13624500363) (lf 113260973285454) (lf 13624500363) (lf 13624500363)) (node (lf 131403384971431) (lf 100067235512366) (lf 131403384971431) (lf 131403384971431)) (node (lf 133605361377491) (lf 765688907030675468) (lf 133605361377491) (lf 133605361377491)) (node (lf 16980599019) (lf 1062952873401057340) (lf 16980599019) (lf 16980599019))) (node (node (lf 14161207443) (lf 702640708586242064) (lf 14161207443) (lf 14161207443)) (node (lf 9076653869361651826838) (lf 8855364992568851546158) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 16980386013) (lf 9932832788) (lf 16980386013) (lf 16980386013)) (lf 3227913)) (node (node (lf 85837127537679366701088780) (lf 9150666003643397701648) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 532543) (lf 860288694903832612) (lf 532543) (lf 532543)) (node (lf 16577781927) (lf 129753378816036) (lf 16577781927) (lf 16577781927)) (lf 3440955))) (node (node (node (lf 10000375941) (lf 3424633) (lf 10000375941) (lf 10000375941)) (node (lf 125355399856260) (lf 9150449837458353291292) (lf 125355399856260) (lf 125355399856260)) (node (lf 100949364644900102929465358) (lf 81372987424776) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16577880275) (lf 14764703792) (lf 16577880275) (lf 16577880275))) (node (node (lf 702640716170477700) (lf 13825065027) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 1466419) (lf 131953610063926) (lf 1466419) (lf 1466419)) (node (lf 135804116164807) (lf 76971720081420) (lf 135804116164807) (lf 135804116164807)) (node (lf 14020102025498287898684) (lf 14764703812) (lf 14020102025498287898684) (lf 14020102025498287898684))) (node (node (lf 1677910023) (lf 8855139796094808195088) (lf 1677910023) (lf 1677910023)) (node (lf 136902151184553) (lf 9298023806540972556346) (lf 136902151184553) (lf 136902151184553)) (node (lf 53332555800657) (lf 90164517273636) (lf 53332555800657) (lf 53332555800657)) (lf 3424537)) (node (node (lf 121506572181645) (lf 131952670539800) (lf 121506572181645) (lf 121506572181645)) (node (lf 106115557171361) (lf 14966636582) (lf 106115557171361) (lf 106115557171361)) (node (lf 8255266891) (lf 936839987327434790) (lf 8255266891) (lf 8255266891)) (lf 3342661))) (node (node (node (lf 13355835527) (lf 3473791) (lf 13355835527) (lf 13355835527)) (node (lf 8486322024707295297670) (lf 15033761888) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 62128917192721) (lf 828737105206640648) (lf 62128917192721) (lf 62128917192721)) (node (lf 16712130775) (lf 8707709980683172020280) (lf 16712130775) (lf 16712130775))) (node (node (lf 1187857) (lf 16644595832) (lf 1187857) (lf 1187857)) (node (lf 4094058533) (lf 123159127523406) (lf 4094058533) (lf 4094058533)) (node (lf 67626206978075) (lf 6936723450620822208532) (lf 67626206978075) (lf 67626206978075)) (node (lf 2056439) (lf 15838576728) (lf 2056439) (lf 2056439))) (node (node (lf 48932092846101) (lf 119856431841296) (lf 48932092846101) (lf 48932092846101)) (node (lf 103916399648939) (lf 9150666047623862812768) (lf 103916399648939) (lf 103916399648939)) (node (lf 1925349) (lf 7305757420083579682852) (lf 1925349) (lf 1925349)) (lf 3195173)) (node (node (lf 86441664369572614215221262) (lf 981880382318559256) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 1630279) (lf 120959097602096) (lf 1630279) (lf 1630279)) (node (lf 1639371844329750628) (lf 93463052156970) (lf 1639371844329750628) (lf 1639371844329750628)) (lf 3539279)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3473761) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 6509830173) (lf 11275567132) (lf 6509830173) (lf 6509830173)) (node (lf 12175256455500754599946) (lf 6980100164) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 16040943823) (lf 936846584397054000) (lf 16040943823) (lf 16040943823))) (node (node (lf 2885787659) (lf 10940022812) (lf 2885787659) (lf 2885787659)) (node (lf 1053944578863022218) (lf 1008923975550238806) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 132506252353681) (lf 738667307924226060) (lf 132506252353681) (lf 132506252353681)) (node (lf 16712122552) (lf 103359999148092) (lf 16712122552) (lf 16712122552))) (node (node (lf 936828446616682632) (lf 963875884313002048) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 93696104730989123407855638) (lf 8855256906177794457646) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 15101305051) (lf 101165002326036) (lf 15101305051) (lf 15101305051)) (lf 3162371)) (node (node (lf 14698111123) (lf 8265006115321614434320) (lf 14698111123) (lf 14698111123)) (node (lf 8389140541) (lf 1004396185324437524) (lf 8389140541) (lf 8389140541)) (node (lf 15839568036) (lf 936838888352776228) (lf 15839568036) (lf 15839568036)) (lf 3309873))) (node (node (node (lf 872488965) (lf 3244397) (lf 872488965) (lf 872488965)) (node (lf 352291) (lf 138548935098396) (lf 352291) (lf 352291)) (node (lf 15906611409) (lf 1564776) (lf 15906611409) (lf 15906611409)) (node (lf 111225898279995991999184976) (lf 12616958000) (lf 111225898279995991999184976) (lf 111225898279995991999184976))) (node (node (lf 15944059559941) (lf 136350717468792) (lf 15944059559941) (lf 15944059559941)) (node (lf 1071961176664260774) (lf 117659421818926) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 1802450) (lf 76971719917580) (lf 1802450) (lf 1802450)) (node (lf 16846315707) (lf 936859778536783940) (lf 16846315707) (lf 16846315707))) (node (node (lf 7748434236364146507923) (lf 819734300642705424) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 3825655833) (lf 9150548926545760272430) (lf 3825655833) (lf 3825655833)) (node (lf 1810589) (lf 6936723459416915230756) (lf 1810589) (lf 1810589)) (lf 3195149)) (node (node (lf 85837127663781805736230924) (lf 783712100156669976) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 1581247) (lf 891817740586237988) (lf 1581247) (lf 1581247)) (node (lf 66528037642341) (lf 11140464678) (lf 66528037642341) (lf 66528037642341)) (lf 3375425))) (node (node (node (lf 1006706695) (lf 3187075) (lf 1006706695) (lf 1006706695)) (node (lf 10847144907794593103878) (lf 9150512887853136592924) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 114912858300559) (lf 7674584199774221926408) (lf 114912858300559) (lf 114912858300559)) (node (lf 16309182643) (lf 101167015591986) (lf 16309182643) (lf 16309182643))) (node (node (lf 5301739535) (lf 14362894422) (lf 5301739535) (lf 5301739535)) (node (lf 63225878437907) (lf 123157785346106) (lf 63225878437907) (lf 63225878437907)) (node (lf 1108007568553951382) (lf 936825695286984716) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 139105000063196) (lf 108858631192646) (lf 139105000063196) (lf 139105000063196))) (node (node (lf 3691175943) (lf 783718703803252752) (lf 3691175943) (lf 3691175943)) (node (lf 1116998273120780456) (lf 8265105220901695832128) (lf 1116998273120780456) (lf 1116998273120780456)) (node (lf 106390194929471084095537184) (lf 11006246948) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (lf 3375389)) (node (node (lf 8117414157133615939732) (lf 12482723864) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 106115624272032) (lf 93463052279850) (lf 106115624272032) (lf 106115624272032)) (node (lf 15906726091) (lf 891803991590617126) (lf 15906726091) (lf 15906726091)) (lf 3293511))) (node (node (node (lf 1122313) (lf 10939924496) (lf 1122313) (lf 1122313)) (node (lf 101716168319113) (lf 864786797241565230) (lf 101716168319113) (lf 101716168319113)) (node (lf 1513271053890756624) (lf 7453331357280361742344) (lf 1513271053890756624) (lf 1513271053890756624)) (node (lf 16577781975) (lf 101162049634360) (lf 16577781975) (lf 16577781975))) (node (node (lf 44533509398543) (lf 864786790463569966) (lf 44533509398543) (lf 44533509398543)) (node (lf 4094107669) (lf 119861129461846) (lf 4094107669) (lf 4094107669)) (node (lf 104576584825608357357895706) (lf 6789167512429386874900) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 2023663)) (node (node (lf 84628054252200188107210760) (lf 138548129792016) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 138001394393259) (lf 860280996443275272) (lf 138001394393259) (lf 138001394393259)) (node (lf 1925351) (lf 846766896878944292) (lf 1925351) (lf 1925351)) (lf 3162407)) (node (node (lf 1564833) (lf 864791188308672536) (lf 1564833) (lf 1564833)) (node (lf 12027736550504384708614) (lf 1826864) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 139104396091627) (lf 11408900138) (lf 139104396091627) (lf 139104396091627)) (lf 3293521)))) (node (node (node (node (lf 1335429) (lf 3162467) (lf 1335429) (lf 1335429)) (node (lf 4362346513) (lf 1116985077034582044) (lf 4362346513) (lf 4362346513)) (node (lf 15772278987) (lf 1826884) (lf 15772278987) (lf 15772278987)) (node (lf 16040714415) (lf 891813885987192880) (lf 16040714415) (lf 16040714415))) (node (node (lf 5033517067) (lf 1376291) (lf 5033517067) (lf 5033517067)) (node (lf 26941189349391) (lf 1008926174573494362) (lf 26941189349391) (lf 26941189349391)) (node (lf 63227757748243) (lf 738667310608580620) (lf 63227757748243) (lf 63227757748243)) (node (lf 8389615707) (lf 8707755018878469062716) (lf 8389615707) (lf 8389615707))) (node (node (lf 1543675923) (lf 1080977171206242382) (lf 1543675923) (lf 1543675923)) (node (lf 135802102669491) (lf 9297996778346138517550) (lf 135802102669491) (lf 135802102669491)) (node (lf 16980353243) (lf 81370840334356) (lf 16980353243) (lf 16980353243)) (lf 3227907)) (node (node (lf 1286173) (lf 9150512881256066826256) (lf 1286173) (lf 1286173)) (node (lf 139101174472891) (lf 1004417076045676564) (lf 139101174472891) (lf 139101174472891)) (node (lf 7047274567) (lf 114360215797796) (lf 7047274567) (lf 7047274567)) (lf 3424565))) (node (node (node (lf 2483134469) (lf 3375473) (lf 2483134469) (lf 2483134469)) (node (lf 1466531) (lf 9297942725255005323292) (lf 1466531) (lf 1466531)) (node (lf 129757137731786) (lf 15839518828) (lf 129757137731786) (lf 129757137731786)) (node (lf 16175186156) (lf 129749620391984) (lf 16175186156) (lf 16175186156))) (node (node (lf 1206980094371930116) (lf 13087719478) (lf 1206980094371930116) (lf 1206980094371930116)) (node (lf 35737416622097) (lf 136351119769646) (lf 35737416622097) (lf 35737416622097)) (node (lf 14765670548) (lf 8707691942095406694412) (lf 14765670548) (lf 14765670548)) (node (lf 9298289549712696230074) (lf 114355115524164) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 1946361877) (lf 1008885487810838544) (lf 1946361877) (lf 1946361877)) (node (lf 66524279136281) (lf 9150593962542034059310) (lf 66524279136281) (lf 66524279136281)) (node (lf 778331) (lf 8707610890496253411364) (lf 778331) (lf 778331)) (lf 3375377)) (node (node (lf 103914386186381) (lf 1080949679992307736) (lf 103914386186381) (lf 103914386186381)) (node (lf 1581121) (lf 105014367027236) (lf 1581121) (lf 1581121)) (node (lf 1621361843598311524) (lf 828753597881057318) (lf 1621361843598311524) (lf 1621361843598311524)) (lf 3506497))) (node (node (node (lf 4764852231) (lf 3391869) (lf 4764852231) (lf 4764852231)) (node (lf 127005338443943) (lf 9150666010240467468316) (lf 127005338443943) (lf 127005338443943)) (node (lf 8191291231262545068174) (lf 6936723444023752441864) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 8121147479) (lf 111062620389426) (lf 8121147479) (lf 8121147479))) (node (node (lf 11745239183) (lf 15033720928) (lf 11745239183) (lf 11745239183)) (node (lf 133603213598867) (lf 113262583201856) (lf 133603213598867) (lf 133603213598867)) (node (lf 53332287348761) (lf 990868890815528972) (lf 53332287348761) (lf 53332287348761)) (node (lf 139104060407996) (lf 8707809073069113884752) (lf 139104060407996) (lf 139104060407996))) (node (node (lf 12282159239) (lf 1080956279210246160) (lf 12282159239) (lf 12282159239)) (node (lf 32439015923739) (lf 9150593972437638709312) (lf 32439015923739) (lf 32439015923739)) (node (lf 123709958095008) (lf 828752495953510436) (lf 123709958095008) (lf 123709958095008)) (lf 3522845)) (node (node (lf 270363) (lf 14630469656) (lf 270363) (lf 270363)) (node (lf 680003) (lf 12819185706) (lf 680003) (lf 680003)) (node (lf 16846250187) (lf 114360350015526) (lf 16846250187) (lf 16846250187)) (lf 3244363))) (node (node (node (lf 1188963496369373188) (lf 1080953530431176720) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 101166412513416) (lf 1116988376374771758) (lf 101166412513416) (lf 101166412513416)) (node (lf 15101206735) (lf 74772696825864) (lf 15101206735) (lf 15101206735)) (node (lf 2039929) (lf 936849883469054008) (lf 2039929) (lf 2039929))) (node (node (lf 44533509398537) (lf 963870386754863158) (lf 44533509398537) (lf 44533509398537)) (node (lf 1387141674337452068) (lf 138552827412566) (lf 1387141674337452068) (lf 1387141674337452068)) (node (lf 8191345281055680184474) (lf 828743699055116308) (lf 8191345281055680184474) (lf 8191345281055680184474)) (lf 1958079)) (node (node (lf 3959660571) (lf 8264925050528321617936) (lf 3959660571) (lf 3959660571)) (node (lf 9224227824150620029098) (lf 12818907144) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1925283) (lf 936838887815807012) (lf 1925283) (lf 1925283)) (lf 3326247)) (node (node (lf 1564827) (lf 1008911876090232856) (lf 1564827) (lf 1564827)) (node (lf 15503909063) (lf 11946156082) (lf 15503909063) (lf 15503909063)) (node (lf 16175177957) (lf 103365502009386) (lf 16175177957) (lf 16175177957)) (lf 3490135)))) (node (node (node (node (lf 1335431) (lf 3342691) (lf 1335431) (lf 1335431)) (node (lf 12953329821) (lf 102265050841116) (lf 12953329821) (lf 12953329821)) (node (lf 15772246155) (lf 14966931530) (lf 15772246155) (lf 15772246155)) (node (lf 62129856913457) (lf 990893079265738800) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 13624254603) (lf 95668787241006) (lf 13624254603) (lf 13624254603)) (node (lf 61026049810471) (lf 1117015864165466208) (lf 61026049810471) (lf 61026049810471)) (node (lf 16309215443) (lf 90169349013516) (lf 16309215443) (lf 16309215443)) (node (lf 8255266875) (lf 990895278289256508) (lf 8255266875) (lf 8255266875))) (node (node (lf 10403094675) (lf 1080987066810892384) (lf 10403094675) (lf 10403094675)) (node (lf 135801968418983) (lf 8265006131814288850990) (lf 135801968418983) (lf 135801968418983)) (node (lf 139103053766813) (lf 936830093333495828) (lf 139103053766813) (lf 139103053766813)) (lf 3326211)) (node (node (lf 51129237020685) (lf 8855419019271705673744) (lf 51129237020685) (lf 51129237020685)) (node (lf 138551351550138) (lf 105014366699556) (lf 138551351550138) (lf 138551351550138)) (node (lf 6912794663) (lf 8707854084876131860516) (lf 6912794663) (lf 6912794663)) (lf 3506487))) (node (node (node (lf 4630814725) (lf 3506545) (lf 4630814725) (lf 4630814725)) (node (lf 92370051022980) (lf 9150422815860589019164) (lf 92370051022980) (lf 92370051022980)) (node (lf 129757137682572) (lf 76974940848136) (lf 129757137682572) (lf 129757137682572)) (node (lf 1990771) (lf 13556596784) (lf 1990771) (lf 1990771))) (node (node (lf 86321394720901) (lf 12886237248) (lf 86321394720901) (lf 86321394720901)) (node (lf 1369129474381430800) (lf 113261912113206) (lf 1369129474381430800) (lf 1369129474381430800)) (node (lf 48934106488855) (lf 846753701665669132) (lf 48934106488855) (lf 48934106488855)) (node (lf 14020102025499227553884) (lf 6980042820) (lf 14020102025499227553884) (lf 14020102025499227553884))) (node (node (lf 10537312389) (lf 85771570872336) (lf 10537312389) (lf 10537312389)) (node (lf 66524816023577) (lf 9150449851752004452406) (lf 66524816023577) (lf 66524816023577)) (node (lf 1827035) (lf 765702103586127908) (lf 1827035) (lf 1827035)) (lf 3277077)) (node (node (lf 121506840682645) (lf 95668786282520) (lf 121506840682645) (lf 121506840682645)) (node (lf 96718788228421268288241712) (lf 12819136548) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 7449976939) (lf 7453331373773036159014) (lf 7449976939) (lf 7449976939)) (lf 3195205))) (node (node (node (lf 10134560903) (lf 3359103) (lf 10134560903) (lf 10134560903)) (node (lf 127005875364007) (lf 12886278208) (lf 127005875364007) (lf 127005875364007)) (node (lf 1712209) (lf 9127198728) (lf 1712209) (lf 1712209)) (node (lf 7986798647) (lf 11946098738) (lf 7986798647) (lf 7986798647))) (node (node (lf 11745222791) (lf 16107724912) (lf 11745222791) (lf 11745222791)) (node (lf 1089973376418857106) (lf 131954281152576) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 1794139) (lf 738671707312914452) (lf 1794139) (lf 1794139)) (node (lf 1007735) (lf 13959495760) (lf 1007735) (lf 1007735))) (node (node (lf 13745439023113) (lf 102264245534736) (lf 13745439023113) (lf 13745439023113)) (node (lf 94902964506261946789871642) (lf 9150666037728258162766) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 876645) (lf 828752498369429540) (lf 876645) (lf 876645)) (lf 3473695)) (node (node (lf 221199) (lf 16912449560) (lf 221199) (lf 221199)) (node (lf 178127595151426) (lf 101161445556272) (lf 178127595151426) (lf 178127595151426)) (node (lf 1941613) (lf 11140923430) (lf 1941613) (lf 1941613)) (lf 3408207))) (node (node (node (lf 11342520455) (lf 548888) (lf 11342520455) (lf 11342520455)) (node (lf 10994736874783047434250) (lf 1116992774421282870) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 1843409) (lf 8707800026287440527368) (lf 1843409) (lf 1843409)) (node (lf 13872528070710259417144) (lf 101162049798200) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 82209907429036952849072136) (lf 864793393975787578) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 31339772796967) (lf 138553095848026) (lf 31339772796967) (lf 31339772796967)) (node (lf 1810525) (lf 9932505108) (lf 1810525) (lf 1810525)) (lf 8658067553)) (node (node (lf 3959644171) (lf 7084369458605781860368) (lf 3959644171) (lf 3959644171)) (node (lf 1548349) (lf 1004392886252634124) (lf 1548349) (lf 1548349)) (node (lf 1876069) (lf 1062939679261229092) (lf 1876069) (lf 1876069)) (lf 3309867)) (node (node (lf 1826967) (lf 1080977167783411736) (lf 1826967) (lf 1826967)) (node (lf 1704134) (lf 936853738202202168) (lf 1704134) (lf 1704134)) (node (lf 1957999) (lf 93465468239914) (lf 1957999) (lf 1957999)) (lf 3490139))))))
set_option maxRecDepth 524288 in
private def p29566 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x115e2a1845688ab150c22a445b8a86116a191c3b306450c9e1d9832686530ecc194437d87620df21bbc3b106ed0dd61d8837484cb08cc13242678466099a147c235051d0b6611b82d885bb08dc16e44ab87ba12aa130c23304c1134e2a084d289a3150426844cf8a82133a190c3b306410c961d98324967f0ec459f42db846e0b6a16fc23705bd0a4611a829087f70f641fd44cb8a82132a266c54109990f2e1d783ca87930ebc1e445578a7a155a27ec53f09f913e629f84f889ef14fc27b44fb8a7e13ea2aac53d0aa9156629e8558a0170f648054fd5846a3f527d6c21f1f593d062a08f409edf08dc7b74f4587663d1280dc60d0c754066089806504c5405e0b59015901a1d1e42487468563098413285a30561404e241810e8eb71d6c0f35011807a0f923fbc8130fed1e76424879ca01f087c1e64f6780c23d9a806c6f905560812805c06d0b520fea804c0df01b600aa803c5350e1a153a802c5230aad400e1da80d71e61400611880451fc215941214fff841e20540d487578f761d5a7f6c21b1fd93ff64a682bd14d13fee35583768aa714d42a94ff98c12181c2be4ff7901a211e42488469feb01847f9c043010d3fc637386ce9fdf150433783f709a13dce7b98fdf0af93fb629a870d0a9e3df41e14feb87b6176c2be437987620de27f4c0451fcf01840434fe59fbe3f827f1c01d010d3f8603082649fbf169c2d186f89fbb0aec5914f1d8d560de240fc8270e53201c39447819e3a1e02320c0cd054516762ce8641060e158c1288721103d3f6e10e83990a663f5a1bdc3b106f53f661d886ab06f53f5e0c481d09fab176c053828e9fa71bec36142b3876a0aca7e8c3af043e0f227e7c5830b6d3f361578fcb8c2a18442be4fc9845e023c1404fc7880e101422883fa9f8b101c77d84049f87108422684409f83012c0a04fbf8dce1a3a7dec6fd0d850f8e01c83e29f7708bc04b8280848f08c412347118b0e17141e8822f011e00e438847c5900e1f127dcc049047d091e02482468e831eb43a04fb78ace15a435b4efd8b523bf27dac4870ab13ece11383cc9f63180c1d682bb019a0a827d7c0d702213eb61cd83cc9f571c041e04fa98a6a1c2423385509f4f0f441f1c58707c53e9635286f89f470f642a1854107f5045604b827e821f04540f6810e848b08c402582448ab714f4113855a9f4304b4255430f87560c3a7cfc7250f7d3dee1d38f7a9f3b00d41f14f9b87b2019c07183fa9f330c4c77e4f9780563c0416a83249f2b21843c04f9390161d4642c87509f23136c79746a79e3a1f72352c6a70d4a15f27c7c22301ae044a7c6c5d30c31090e118824284c708cc1314efd84663bf27c5c3af06860f3a7c4c3af079d3e1e0ef80fc9f0b1aa428f86d49f0705e42774f238a86038c791445987b20acc22c806d07f53e0635684a309f13dfe29a821b1ef615447bec7b71023204c4084f7b84360f127bcc0471e4e00aa7bbc6a103020d8a7bac3b10d663dce30386f88a4b14f429285569ee314fc1d886b50df13dbe327812d05b9075606b82230215074e0e981e903a93d662b18f590bd53db62cf805b07dd1c9642887249ed7011c0e281409ed312442574f6780da10127b2c431080d3d8e35586f89ec320bc3b44f5f8fe621843a1471d87be1f1438e8f5d8ed608aa1efc3d107bd3d6e11c858e9eb320ac42788169eaf18942f34f558c463d4e2e185e687cb0f441f24f518b8a179a7a7c6250b693d3606381b1037608127a5cf0910553d261f185eb1e8f1f04417c843105d1de60e08105018d1c4614087790e221ef41f24f458ce6056c1924f438ada15a41b382de9e8319cc0ad84ce9e7f083c0f3854f0eb22184404473f906a1cfa79ec0b50fa71f4c427872c9e77052c32b816f1e731a1479bc74b1026212a79ac4730c1618e2799c1ed03d60acc37783269e6318341594f2f8756052432c83110d0a1e6443088449e5b1aa427c4f2b813a031a2f6c53d0ab517a62f6855f0bd13ca679381409ccf170c2f54dc39cce09a46e14f27823e04741024f25846209a411f4f198b32001c2db876f9e321dba791c61708b13c861da82b088bb150c30b845c8eef150c22c47218e421dda3e7c8070f9d3c7e372863310be3c7643088369e37213c3e947c98e221f22003c007000216641274f19909e208278bc84f0ef13c563e587d49e1f17147874f13800e000c2e2827e9e2317142e18df880130024000859707d9208e2db87158e2a208a3e5c7150f953c3e41585ea9e1b1bf4319477190a21dc2156c3b505591f6638e87d88ef71dc4428877a9e171c0c3404f09909e1dba3bec8430ef93c1e11882469e0b203c39cc83d0e713c0e0aa815900553c060ab815300550f361d783cc9dff033415b80fe9dfb01b41324b3f872a087c1e64a7f8f46218442a43c3874e0f0a53cc12105b927ce4f9833b065a29fa4f9ca89066229e24f7c9f3167e0cf419889ee967f27cc59f832f13f527ce19d832d067227ca77dc47107f53a1631686291d093be60f581f303a108ee0f681f503a108ae115823a9def08cc2b882d304cd3bce7538ef31ae60b8c7284ea79d4e0b841768d549deb38941768d4e9de739a4753cd6305ce393a4b9c2b9057a25ca716ce2d0c52188c7154e2d9c5a18b47534ef180ca01a41024eef85720af44bd43e187a20f82776c21b0781) (ReplayFast.packedGroup 6 0x1d7639c875ca1fb20dc3184fd983123f6287dc185027a073a87cc553202a05c287bc3e70891426e84d84faa1eb1b9c36a50f38e6a20ca878c5f90da943be33586f8a1db181422346498c921be2875c605054143a610f8fd6a1cf012c78350e58b6e438e38a8766a1c31edc86fc8110aa51f663ec875ea1bb00e405a50db893a13e437384ce8a271aa428986d49f8703343018fc2a1b30e4438083c2a06f40dc07e50d78a0e1bfc2a850d58dd20dea869c69906c943462e8828aa19f030c84950cd906a1ec2865c4810c75432606190948a5711fc29550c784421562831c0c903be418a81fd03f0c61431600787d107dd430e2a9901502dd4306062813f039942fe2048446a0c31c2c83050bd849209d285dc5f91efd42e615682b30c220a3a840c6a92101425e2fc9096a16f149c2aa50b58a4e41da859cf050aa542c67ca8736a15f0f0481e816ea15b3c0419350ab81a21122854c52708fe1552853c0851f1d42960ba81a8a1473c0419050a18cc2427e0a884c4a13b119c15e904aa1371024823c601208d426615b80cd0d5f0f0c82d80fc85af1abc0c682d706f941868308841908218c284bc45f0c7921760ca84fa8eb71d443ad47578eae217284ac45f2127021408750918a5e12ba847c3f30af942360308262a1170a341be5089822210b43bb502fa05e15427c3cf87035514ae110852b0ab140961109024a10f0f9c0378404a10b16341205083831613ea840c49d09e941fe3008446a0fb05e4282869709dd41ee2388436a0f3105427d5077844e155a83ac419015141ce20a8f22a0e303640618110a0df20fc319506d882a41ae0ca86b509f541a61f8845b0dde1342833c2251e9941961138f4ca0c70d9413d8f20a0c3083482fc70b078541762418110a0b71cec3db505981ae3c8282bc70d078541560228242a0a702ac204843ea0a317ec367504f9f2606aa79ac5f91e6941364088784a0971c341e190499efa1542823c0cf088d411641d863290831ee44204857844a215a821c7510e894106112853ca07f40e42a9503d8e961eda81dc5512073204441f50378fba1cda81ac6171e4140ce30282a2a0631a5c276502f8d8a40b641a880aa0573ea4814cf0501fd409e240863c879f0ebc1e750258a521562811c0cd01fd408638f8808a01b087c7c4500580ba017c1024fe58e361d7a7e6c1e710353f0e07e86310e7a21027dac01b010d3eae1f884d09f3b033c07f4f97808a08fa7c8c6ff1f07141c2a74f7f891a18f27b9c60d055d3d3623f85ec9e931eac40a4f3f825a193c16f4f3b88be02ac0874f3384663dca22cc3b508b13cbe1da900c9dff011c7a64efb87b63f0a776c3b31f2d21ae29a8f3e90d30f447a442b184660ac22cec22d0b39219e1da8fcc90cb08cc7f2486389b23cea430c3371e5d217e1d38f7e90b30cdc7c8453d8a7a4012320c3ad0c81215e29e8fb490a30e9c7d5484f87a23e7208ac5c90229212629b8f82908707bc799477980821de241ec6650d11204e2c2822a878b0e9c1e242a1875a0a82140c22f050109fe117827e900f085c77f45518a6a15421f7c3d307dd0c461d5831084a308b4128424d845a0932127c22d049d0a8e1d682a288230f54208430d87560c32185c3ab06150d861d483608fff0e9c77643c1874e0f021dfc3a7077d0ef61d383bc8f770f6477d43ed87a60fb224dc3d7093512661eb849889df14dc27744478a76111a3acc7bb0eb11ee63dd87b88f571eec3d547a18f761e823c3c7bb0f0d1cf63dd873c83cf204c0f3475590261d523f2c8130fc91eb640987fe8e77204c39d474b90261d2a007c7ad001d1e463d687908edb1eb43b647358f5a1cd2395c7ad0e551c6e403871a8fdf201c3f74733900e1cca41dc83d10751f8e41e87e28f2f21243cb47f590921fd241ac85910ad1ff642c87fc8f4b21643d2479590b21e5240bc861102d1c7e430871e8ff721843fd47f390c21fca3eec8610fb91e8e43087a28f3321843cc4803906a200a3fcc8350ff11a8e42186a28307210c0c14801908620023f6c8430fd91f5e42187d68f1b210c3c6473190861cc23f5c8510fd51e2e428878a8ec3213c3b0470f909e1c3a3f8c84f0fe11b9643386e490a721ac372481d90c61b9240dc8690dc9206643286e4902f217c37246a390a61a8a2b1c81b0ac51d8e40c85628ec3205c2b1475f903a158a0f3c76103cd1d763af81e68eb31d8c0f3474d8eba079a38fc75903cd060e3a68182801f1c7c007471b8e36003a38cc719001d1c5e38b800e8e271c4c007470f8e1e003a80fc20f203b14d42a8880b10b2215c34c86c286bf0ea41af436387520d8a1b2c3a906c913b629b84ec898714e426144c18a721302262c5390989112e29d844a889314ec224440f87aa103a209c3d50825153e29a854e8a9714d42a5454d8a6a1532803c21b200d400613590009ff70ec47fd4f2d8a7e3cb27f4c26b1fd10f3e11383ce9fc308cc7f04feb846a3faa78ec3b11e393f6e0618fda9f3316a47cc4fb984623ee27d4c2191f513dee3868f7a9f7717247dd4faf84463eba7d0c64f1f41149611085249eef0ea47bb4f6d87a63db27c0c53f1f013cc61da8f309e4b012c79242af876a0aba15ac3b5056908fe118823e848308c41204289846a0a22146c23505190a2e11a828a89eb14fc27a442187b6108253cc23714f1)) (q (ReplayFast.packedGroup 6 0x322e0d081a3191545ce8b88aff0a0628ba8b8c5010a0e289a8b7c15b09a5430e10a90c2937714044dd4a4f8d2e293a8b6c21502dd45ae32b8680a2d305240a58ac0a2cf05248b141278256049c10251658296458e382821509b6430a8b0c4831f1d457e109838f0e020ce41e0515d876206241024ef783120dea5afc52f018a110218ecef706392d76061810e932f265c5b389a708c62d7a4cbc99708ce11945ae4997934a11844cb515b8c2e038c22d5153a2a62c1a83ac18701ba41d251fc151147d456605e84190871455e0de8f26a2ab02748a751539606119c4b65125a24a0f928a8c0850225453e2e8828ca29b0a34050809d02213f661cc8fd8a0af086c82b514b83123c72847c52d0d52105483c905109ea10dc0fa84a30be6423c22b50fd902e43f28a4c0cf0416118c86b91479e0a03f28a1c75d01f9450602080c6a043127426740ed8a6a135c0a590210aa503ae0bb83a9041603b40d280eb01e21d343a3816881db1d4c3a787470e3e03b40b4513b80a60942528c61714a144e615681fb065144ce2ec828ea26306a40ee8168a24f04dc10481a88d8b1a5c362509b857618c20bfc74b0f3d04d609a817f15c141ce223906d8fc6203a0c2c185027a0732821c2c91eed39760a88e5ca05f048416c501f82b6134280ec54f1f0f40b4361417f8a4a05fa72ec539075219841648ca9861e2d263d0885282ff05fc4b64a4f8dfe40ba12ec2b304aa09741a6417f960e293c7c4817f1605294e80482b282ff14040bf4a399472127437384f889ef0f741ed84f682ff2cfc37e852f032e2bf4569818b0d32294c0bf8a6a968b062c297813d094a073421384f682ff2b4c1d48467043214d41a089dd159244e416481491c1e11c47068aeb019e18040bf8ca901fa109c39b84f7102e12743308af482ff0ea401c83e10f8e1cd489980b50f5205fc0f34a538a5e062c86088e311ce0ebc15d8a6b156e0d0489c8a53027a129427b84f9025e3f5437481fb1e41294e29f9009040a294c3748611137200ac14780690559294e79082b31faa095427b849d02b9294607182b2949f2c0c1e6852f1f123ea440489dd06561fec406879d072a2b4c34c8a4f15fa062c8608a51068229aa528cad311c6239c564913902920b2472e830f09ae194c51c8af4949f06047b484ec948f078c07f4a3f8cc20c3a51cc49d09ee133c20e8f02924b3c8c7ea9034826b04d449249b9883a26860c984fa931300740a04925924a11fc581497ba08606924a4c3411f1124962f68b0290931d1c3a64135945a04d44b6414f8b060f9209ac14f224e2c1c2838fa9101620d4898820f0ea204d4407883b0e7220247ca84670dfe21244918f87015a02bc47088e5156e03343018fb101fe0a8c31980530c6217142c085991fc9248e15d8ab69093141c7d488090fba119c4918afd0d6a2122491c5071f52202c107875102f2450c0d44849832a41cc28a909b15d51fe628a906c89bb011c063414fa24e1bfc0a7899316b22d1452384670357141c80f414f8dfe053c52b8949147e119c34c81ab09fe140452984dd146a0aec7c4913b14720b2489c8e0e89bb08642338a3f20e6293c06786011f120cac89d8a39059213740ee91410aa626e426b8a510e33127425744dd875214d41b187a5103a194c1d483630f521f940f38449028605441f384d114a106ae233901c829f1bfc1078507029e269c4c483a902ee1a6480f8461132e06ac4bd860309ba083c29a893b026e06a43a78751102e202c329854f09ae26740ad8faa89bb260c16483630f521d540d48137127506ae79190350812105413d89a106ca4524277414f8a0e083c37f8535228e24944918b49075205dc34c901f08c62d7c4248b39019a3e248a58b4105920d8c3d488110eaa079c2a781350356053c0a48151015a02bc26e87f90e31452e1a08aa296cb0ea43d1871f06c6050c1638324909305dc79190350812105413d8b6506ca21248a4c7ad0f51451e28386ff08ce407c5695127a24e28b28a0c80d10121e743d1914106160d84374824904f60aba8a2c1f509f545063d187dd06c6111c0b9840909f5449e893896c8ec71c543b15127a24e4504570513d84a60abc15686ef22794506283820f08be435c4058751101a1d1c5358f8906560d044ee91411591450e09b89dca28304dc0a481af01e205a23ecc449088e165c3ec8412a27f094c159913d83f60c9a893d127145944ee1a08a16a2730b6c16c81291f0144de24e8f40a26b05ec1b1501d84321bfc80e5133816a05fc0478364a24f117c37f820f0a0e435c404880b101e1f743a888350e7220ec09a88e112da23945838f87015a02bc8989133224d40d60719034a267033c3008447089203fc31886330b86165c02a85e31fc944c634a8fbca25f0f94896c0b122571cd43e351298f8e0f92852c28100a61c6c3bf4135826a4292893c47115d544962db91238e2a1efa890c06f2209447e0219005005544768028086a23707d408950798d5241e2825c21b2095217614682890bb6217288cc045222f163478351158fea2032889c3f107fd44463fe880a9faf033c07e45298a523f5a887c06f080544360f683cca2171fcc4048552a2130974168802aa1a705dc8695107830a061c0155105849209da881c18d0409434e1c590d2a203088c1e650ff8316074218ec31d05b9) (ReplayFast.packedGroup 6 0x1dac39987c517a2173c212842107ca022490f8c0897a3307c9238c3324da1da4417876b0f8a00dc2c283e518222f442e28f56983f307c61980370b0a47f460b526f82420502936c03710254396872822a983f307c01c8c16974348c45d04c1f9736307c61b9231178544be2c180f1225d307e6198c1f17de305c312922aa3ef47dc3df526b8ba20a3a934c21b0e1a0f147be90068ebb1d7407f4c29985219ec60152678e861fcc26250b388c6033c10c90b301fd49969188baca4c7010c137823ea4c316642cb8c1b8a82150c5e3900b183544a601c80b50e6a44a292fc5d10bf9497609082dea3fb0f9401b91fca4b71cd405a512ba37e44ac7d35259908e206292bc533039d4956382854f24a73fdc34252518296085426b86ff202e153a927c4ff095d49362c383dea4971ef41ef4f3d9e7a104a924c42f080d21a62c388689ebb1ccc7ae52478a7e150c922c0a70bb61082921c491248304c425a523f8036031a867c481219d282e1b3839e940f0d9c1ce4a0386520d2a4d9c9b31416280c2838a069417140c2828a0aa47b3e244f750eb81a243aa822d045078948ee38484671f5240e681c8632903b1a8440e9042a4731c2c1df5045a08a1ed291bc123095548d62c682449f430f747d052338b1a41525d7c5b5175e01d2918c58d21cd48be2c1871ca45b1ad40ca837aa457170c914c5872405489e2429024a44b08cc118827293773fdc34049b3936626ec4da5223a24616d24ccc9991339488602d824ea43f03d4058521d8cb232a23d2c7a506c5476604885c323b1486e35484f4a433438c11552178b32014c12743ed8b2e01541f6521586260992909c599227548463b88712a41f0c4c16e516f8ce645ba905c3fb00c6101a61ec037006630f27e7c24f058630363c6877285c32eec1704b9385c22eec5c94bf397521a025c9c2e116da2fcc1758b929777162c38e424b84961d825d7c2bb049d2eae2c5803f07c92ea63dc884c85c32db41708ba7175611141d983af069619dc6068bbb0b322e8e5d78fce97171c1c1e24b8580a646e25bec5c50bd50b865d18b8516fa2e2c1d883af05c2471c5d451b987ca3e7c03b47218e421f1a5dfd1b90ee92e161728ba296db2db45df83b107660b6c2b4824717092ece784824e96db2ecc5b6520387ca3d1c2f351ff80a6481a8fec7c723df1db44094f619ec2179a5e2c6230b692ef633d85b6973f18b42da4445973e11145d9c23918192e7e2228b6d847247ba222cb6d088a304c01a9203178911162228b6d24162eaa222cbc523fa2eac5e291fd173e11145dd86250b020ecc1da806104ce16445d8c5b5175f209c3e283de888b2db45e291df23fe2eec5d78bbd0b2e483c5d5842d0866160c5d88bb3088a2e7c004862d0f9220842da520f96da47fc5be8039175547b624181128e4b0244058872f0e4a01d2879c0b521e6399a8f3d1e710592db68ff8b6d17552ede3bf8733237d2db65e28b6d23fa30345dd83e50f7e1c548fe91ed176e2e9a5b6d1ff16d9482615d82bd13c147fe8ff8bc496db2f148ef8c0d17762ebc5cf8b6d0b2e015442787c70f7e1cac38a80750b6a482407b8625176610cc5de520d86662572905c03f006a2db2904cb9f01e22df2903c03507ca3e7c03a5205866e0cfc55e5203a3fa2dda900d1b9104d476e1d883b3076a0a2c8ed8288a3ff477c20291fd84d646a2606cc0d0b0a160c5d54c0d981a162c5dd51fb8f3a1d328fcca59056e297a8fbc7150b6547d60a5916b23e73cdc0b547818576426c3c08640976f477c5d791af0cf62eda8f8c05500ed47be609871d177d47b613691a8a3d701540b18076a3d3023c05851e78e2a16d2148c5db014e0a428f2c7630b6d437e87185b48b9317143b044118b9210424d2d0df0f3d266626c84db133126764ce893b09ae26928f1c3b3075e0d228f0c53b01a2079a8efc3b3076a47762d4806d04cd476e2b7801b04cd47663b2876b0ed23c6c399882f082202c423285e6a3af188c2f351d5812e172420951d3812202d28e8cb59066e2cf28e7c78710a5473631d84330c6d46de1d883b5236d472e5708333159147261d883b521a1471e0e2839ca38b03c4312896aa38716047ab51c18b1a091a8dfc08f016946f62e28fc8a3771ddc1fd51b98f8a0f928dbc09d051146d633b834aa367165c8d8c05507dd46be2cb8fcea35b1bcc34551ab8de61a228d4c3b3076a09860308260a137180c84d518589b246128d3c38f10a146961d48699102d1abe3858217057a1aba38ec03f0e39468e11a8233055d193625484d28c93193432451a18cb20b24198830c891f089424785eca33f11c479150ed81a243b27c3c5010d2e1bfc10790d707263e1a839c219019e41cc2a9519d818608740e8519b80a600d403b8f9f07c1466632b814b0e0a08540b587430e8e1fcc40684c50aa60f9c22f8402a32f065435a84f8a03b1bfc80e40d581a60354015505ba0b60f128cac1770d320d8a8c9c6710651464637f85010aa13f5e10c84631fad463e330815106214636111918b868e3e228c4cb3f2171461e1c58ad0a30b052c32b84c2903b1e9440e5183a05a1b1a8c0cf490a9d45fe2a991770f4220527bcc09d046a3de28bec659066e19fa8bdc08522c1413e10781790a06413c2a75167866e459a8bccac722ef0cdc0a48659062145d6775867b1d11))) (q (q (ReplayFast.packedGroup 6 0x485c15d8074987735a46a986251876324462b8d2f04ea359401c84710b32159c2bf85650c320ff41498d6700b62efc1274c5784da312c078848312d530ee312826904de31d42118c570b32328461d8c6d18de00e49154ca18ace15940298ca101e225ac7e7847505261862650ccbb197a00d49154c57994236f46df8d1318ad31d631285670aca10fc6e28c75089a166402986190526093c7e7877501e21f149498cba9ad315fc2138d530c4a361c6b28d690b86470c418882d0f8a1c549498c4b04da34bc6c8c5990b69361e2b3826904de31d46e2859900a6361c6fb809d051a0a4c12787750ee61f1441792932386170c7454d878b320a542e2824f1e96470a6a9c32b0afe3a4c6b8826f1b8631cc2cc929300a61ef43df92071e121c546e0921724ea31cc02d83fd1d2d31c62b3856525510aae63882ab0b1e29a43128d531f2e321a6b5c04b047d354e53486251aa6159c2b28ccd194a4a4c2cc80530f7a11c478486190526093a6a9c0f118ff120c4a642ab8dd231fc82882aa9a27024489742ab98e2344c2b3856514d2189464e8d5318aa03c44a684750c320aac0ea810b043a35aa6a9c5670aca01848469215054e4a9c6a98d4106aa2972689c6e91f2e1b445348a6d0726283c8078a5f05723ff452c80d7198308740854c7f98e21ba463f86d125223c945368cc10a4214bc28a8a67141e29941078a4e9983344c66081d31d46067c5074c718dd210c436a8c711f724a446cf91f514da283c6b585071f66299a6b5ca6d141e0e4452f4c7fa52235c25cfc313173e4852638d2911f7235c2627d2ab0dd241446b58c4f18fe18946388c95961237541c7839315be2cfc5154c4f84da09a40878c4f1b2a471464a4d6b98e215fc9518d6b18fe189458486bd1bae34cc6c885990856361c2e191e72385375e1378ebd1bae3204746d2930b324ab26eacb0915a2461c1c2900f15bd31fe2bf8dd51b2a16641378ebb18fe2ebe01a929300a61ef43e387bf1e121cac38a8bae9b830aec2da4d6b84da09a46ca8c4f0c4a2c2435e8d91085635dc6c392930b861f0441791c298e315fc6b58e9b04d209bc7468dc118e21664957c84f255b448c7a752ab94d2189477052a9854e098c00d828ca54f1ba41bb8379054e4a96052828ca5471ba482851879456461c58451f581863ff48078a5e88b33e6c22c512f807244ba892c5832249442626c91f4a1f3085487c425d8dd218ea076c21501d9037e06f825c9f8708dc8844efb85763f0a2e9c5d31df53bb62bc8eeca51b19ac9464bc58b022f128ebc58123ad3d3e2c08f4e949f1404527507388c641ca3c0c6030f010c76034831ca133085c84c41ab871206aa432d1a910c9487e10c921e9fc313547f052a1806e08aa94fc58320213d8e1d88f62a53b00e41f24f558b023d528f0c3ad23c1430629790c0a0a314b4828509d8432427293cc70510b146560ab9278987b00fc61e464d8cd6193286cc38b2329435e10690d8a0f3083c86b4e078a3641e21f1c3d107c5045611781148fff1c343ff41f9826207e26e9ce07052a374a94dc1e903ea044294cc237046a4a5e1cf9295874a06241be52938b06213a948c62514d14a3e04785c504fd4a362bd85791e0600ac1fc84d0a517106406e8456a03f19cc80f52838a324a0a944c659061d4a1e04e80991e414a162a8906d08914a0e24e9281831613e293fc6ef0dd219447fc527b8d5a49ea93ec1f303d6073293dc18b094e147427c406780ce081293cc259064d49de0688605089549d62cc824ea4e7348c1758e5aa4e3398c1758d2aa4cb192416f45438a860364102504f89aa413a48ec91d09ae248292cc2c905f1491e307857ca43f0aec0668467228e3ea242fc70d10bd47f606784650c0211228f7c09d051d47ae37486cea21f180491d510b841e06a286fc21908c64642845c2bd12d1413e382916aa07b20543dc8f7a9fc31c1410a910b23093d5e27f84b098530f9c2024c1f87ce443a608d25922d530268b587f310892f96382904e97c7008400a80c697b300c48f54bb587321b4a5d0c4ab09692e7e00e82dc8bcb1f0441785e4972b09b47f04b8f9e121c8a375c22f052a04522e4c09d051916c62c28b9e8b2309145c68c33245e2e52122cb9b03f317240fc8435186e30cc2e481f908621bac1228c170b6215042a185910ec7482c1ff45b18b6218943118be48b630f7c3df8715185216c2375c58117c509160fc85c90dd610c42a08543080e482c137856504891bae21883fe8b9314fc5c44203845e16042e441f98dd62e3c3678b9b171e14fc3b18ba117122ed437a86eb040607e40e282471f723c9415983a50746159c2b483411f8229e4010908a97432e245da81f117412ed661b8c2d0d7a301a5d0c1c51f120e925cec2dd06f91d8e5c78762972f05ac5c8d03d07811d8e37a863718662fbc5848625186d16ce3b185b2971f14fc8e08b888a7f30cc60f92470a7e2f642128b8f172e2e449188b9c972f00e49324b91884a2e449188bb4972330cc932814f0f8e1cd48f480f517412e3e5c78b97172a160c01c83e50f8e1cd48f480f517212f6661b8c1f1866491c2c08c1717b200e41f285c50f8220bc7ab8bee97c7160c608453f806e30cc2c28be30f8e0f9429f4be3806e47bc619453f8a7e2f8a5e8d0df045514fe01b8c330b0a307c29f854324da) (ReplayFast.packedGroup 6 0x1f9413485ff12d60adc55a861715d230a42bf8c5b189e31f2614c0cf01ee30a42244dd59b9a16640298fcf05260a542e48e028847108c7754db9867a276a315c56b0ace1ba437a86ef01ae280c3158dc09acf1bdc37a81c51e51344e16d82dd072a3752638c5c70c2e04d241cc5650dd231c490a837c8847108c41c86ef0d1632745834ca19ace07ec0854c879f1e044c63ac0d90c3120e621188389407035c6a0811323de0d9c0f58a0298b3401c7be87fe973b1c3487087fe903f207c03a483998ea29a2211c2ab1072108c5ce8bc5808a021411f4b9d8846404c21185d30c5a15a42b385651f7209dc7708c590dd2094c5e2862b88621b3a2e9c2231f11108e377868b173a18ac6508f8903d6108c1358327193a2774564832f1ce236e465b8039089b16648924423973a18b42268ee10846321a226cb9d0c5609dc6508f89043e07a431685690ace15948f583a31dc2174c30c844d190d174e3748253054e0df421f82dd1ede00848cb85d299431bbc3458ca0990f3b3466d8c871a263b52749cae11b1b0af44b6462b8dde1a2c315862d14d61c944a69175079e3e2415d8a67040e07ac52c8553137a185c4048a610fba47f41f3840500de3fa48b3832714b52e76377868b0c5a159c2b280491f722e741358ca11f1207b40e08f2b055a18642388ee099433a2465082bd067625b25cecfb9009218b42b485670aca09dc5ce8f8903d207040638021013e363416e82530c3241ec2188ee09b1b012479586e906fa370c1d14b9d8dd236fc12982a7178a1b3c0e580c7073a008404d8b9c978b0a9c37486f50dde0e7c1d2818903822f1479746a3826e46622e3c92312d9158e2e386a30ac504d61db837f12da27745648aeb026a052429d839b072e28b46c68ad29d1b2ae415d896e826b04d45854e8b878e09bc2b3856522c2186406c8ddb88ea044a6ebc1c50282375601080c69ba3043c62c8a079a82035c085834b03d6087450383289b8714b4367483990720aaa6e0c39f074a02e40e0915d1e020d2a41cc83918eb09bc134857f1d9a31d46f04bc5978a0df26dfcdbf05760ae44b04dbf95560af44ad4d89857a25ba41ccfb9047e011441c83c71b123ee411f8045107207544a68dbd99b603c46434d9f8dde1a226c6c13701d536262b385650c32296415d894d1ad3036408548398dde0fb6344835085570aac41c83ed1ad1361e92985529b0b056c6c1c253064d35a6377868b1d520f2c74383b915c20cf44e84d678ace159437b8c550216150c06b86188ee71cc43b94d3d94ce26f426b8a6287db0fb42c740b78cb21a12059c0b7000602ca397c46315d11c964a682bd14bd0fb637486d11d521c9431386291d520fb4137872f1a7a0d1c7d983cd06822c2c4ef8b05040e2b2c26d917d1aa73fdc2a94d3d95c60ae415e838d1a7a25bc51780d7197b0874061810a8e5f3b2c1f6826f190a00d43148edf1d521af4774872f079a403c111843119b203c465e472f990a0e3c2b38565072610c466c80f1016e258439784750f16186414982be87db0fb4754483985563baa317c62f0d0a211c41c4d4181ae0ab269ec38f157132f61c9893e994b203c41d862e85570aac65e8ca49a6b0e3c5844d2f856e2ad265ec62507962b7c377868b160e1c9419d8e68994b0aac377868b0dd21b441e58eab0e4a18b47708ca1071e0af4241896e99432b8464ed1751dcd2b5664e838f07022b5264ecacd07122b8a64acae106722772648c21d022500762b485670aca1ba4953831305ba00740c68267054e0dea639ca1b0572288262ac1e903ea042a5e2c12505b92e3e01a8053242e2e3c03a4bbf81e225321f6ca6d071e0e4c52f900f141d0aae1558bbf18e60fb43168c550c5a159c2bf8d65178a312c13680851a5e25ac62780f505260a5464885c91a712f1694987bf0f821c544178bc5190715848e14c7384de31ca63dc689160d31ce22f8406989f166462743ed8c5a0fb462a8d7087db0cac2bf826f0e4a0fb25dfcbbf0555313e2da8821104e3c243e2800707c930ee07a896a977f18b453442ab8556313a5d7cf09242d0fb67498dc3175e31ca155c2ab0dd230ec1f68625177d31be01c8c57a4460f9262ac6e9177f414464a47258dd21b4464a43ed98ae15fc3928c9d177e108c6c68d7f012200e41f68d3704ea16641fe8d8500b60f943de87c70f7e3c2439a871524ea37040584bbf98ae30ec3928c9d1b3e315469b8275193a159c2bf85651afe10fc01c844d0c320ff41498d8500b62efc93a4c55834609b462a80f1005e02dc39a87c7252635fa62cc4750c311c96134826f18de108c62c8dcb199a31ec75a80f1005e014c3924c59884615fc62c8c75990e2ebe2cc8bae98b332946e88d1318b131be2b38565087e113430c82931bc23b3464392930e42485a62bcc3b0ace1ba421884270daa315c3128dd516120d4c35e8c6f1af636242e191c3105620c478b8f090f8a3eec9498d3d18a60274136828d1a6a0a4c93a83fd00b6360a637c26904de3b1c6ed8e8d1905315e37484310daa109c61d857f18ae35fc6c683ed1a6e09d492585671e2e3c243758d41013a0a34149927507fa016c6c243ed8ace15941368c5525261ef478b87c918de1864221845107da3612637c293054e04546a04c5784d209bc64a8de11d9a321c029803525261ef43e38f090e56)) (q (ReplayFast.packedGroup 6 0xf1c37b86f51fce021c17a900498eb159c2b28faf18ea0442857c213215d48fe141839e9ba3026c6e852239e7e0ca28fac215149d479e4e38aa309b22a428e2c26f1f2d461e250802aa2fb146c36751798906101a8b0c06d04c53e7e7cf807a9b0701a46c14ee988fe101a3cac7950f352d3606d8ee88edf1dbc2da4717969a118c5aa42f583ea0bd415641838df6033c29d82110d02212c422874b0fca079c8d2881702d605bc2238119012a1a5c09b813900e2060c38b512f832a062c1d150e1842a136c32c8edb8e0a3b6a85cc5150e313b6e4dd85529db3211c3404d218c4a3aea68fcd211a3d34a676c86251db5348631686291a51347e69086251a3d41ee377868a9ffb05247f4816f22da0824580852514553fa632c87430e961e64425830f05922b441cb8b091f9f1bec3404fbb89b62c027c7c705042a136c2a94f4b802248fa7a1c5c7067a333a63ec33d18f93ad64ec8eab89aa275274bc9bd1d170cf45354e0394be0ce44de4dd789b613645784dd593ba2c0c26b8af48eff1ca43bf4dd1836e031a6e0c0471bad321e2b38565190d1dee3bd824e9b2b1dd43e78f6c981b093c60682be9b070c641324d13929a0aec52c4cd39a2618a46694d139b4618b46ca41cb8396163a5cec21b1739334e3128d92999f24ac15d89ca990b2a9c15d895c989b056c4ea4bbf93a20ae44e5462b8c562b825c2cae105720ccc55b82531591281e19a89cc8c570ae455b462789b6299a228c03118990bd61b680a521710aae1b6828e83970aac377845103960bd4313868b079e2c1c58089db067a2efa313ca6904d209bc11e83410c4e3aac642462792d618ac4ed86271a250bd60e584510dde2b7c17a868b160e0cec74342f583960aac2288d9f14d209a4137823d13b62c1c1958adf06fe0bd4701810f1942117c112842316010bd64b582f501ee321217ac96b056e2ad430b837f0e0e084c1e087b70e761ecc42382f50c5733640788c848847084c74b42f592d62ba406780ab1bae03ec17a86868397114437781cb0d16108c7c485d303d618ac5038b8512560aec4e58e870662360c4e64bbf89b639fa503c5c713ba3a1c1978d83159118ae11f8fb9008a2efa211c1cb084611443158a07170a3a1c63ec33b13a1316e2e28868970b0cf47434a078dde1a2c31489dd0dde1a2c5708339090639e241cc33f14bd18ae377868b1d263a1c19e8c548397108c22882ab039620e431543698dee1bd416e82db06d2049410248399d1620e2315c83904de321441c82690c5615fc7658ddf006a2e12315c32b078e20e41a3834118e20edc11e86290ace1594313862b0c323b9426d8a0712d211dc2f64a07857603c45598477199d18ae149862b09b6316c7a689688c57334c75f80f107c60afc3c687c08c4f375c77282f582ca34aa0e5c2ab08a220e41378c850556114441c823d04de09a43778dd50cee0bd40e589d105723ad44e541cb85ea0aac2118451107209a4137823d1baa19dc19586270c520dfc2b385650dde374415c821307821edc3aa81cb140e043c30c847b1d2e2aca0e5c37f0ad6159c2b286e90dea02ac315861901b2370436784ff039631f450d4dd18cee159c2b286ef1ba20dfc37480ab01860e9451086cf041204dc27f81af0ea2202c2a8852315b90bd6155842308a220e4134823d1baa189c17a8c549dd3027415642f58cee0cac1bf86ef06963ba415e821307821ecc3a387971e860bd416383290286056c0b584d912c93d0e0988137127e14bc25c4ee992c203c466c8dd71a5604dc5108ed5839612e26eac839047a09bc13486ef1baa1a243778ae105722adc75ac62b140d3aae073857f1d9647fc6ef4ea9826e3a8e80b85529bab1bbc6ddc6891d2531564e882bd125520e611f8fb9008a315441c4c81872e0b7a62dc0f119b131561e38ca1177f32145df8cd8907308fc022801500223ee437787250692315465081eb043a0e7441c83291e863504614ca5f05722962228c42305560dfc312845114d2276c31286ef0d162c1c6dc8c290afe1ba462d8adf079e3e242e98b01040e087c4b5870509b628ac09b90f902e203d43a2875120a206bc2838b0898b718946dc8c5b12d602146354c5b8c4a36e4383821307821ecc3ce82b7156a316c7398c4f1b75316e124825322f130a60378277049218944ed8c2915be0f3c7c485d31602081c10f896b0e0a136c51580f701e204dc2a9880d10161d1c3a88c3f82d607740d24c298e0e084c1e087b30f2e1e744239177158e0bec17b8165058e45ac7a28af288a3108c31282ab0afe4a44134826f047a30a41db83c7068e0d04583845101ce32841628791105230fc6c88c5a987f18941db82c50f1e1f14312856725263752228c62513b62b1c4b584511a26320407a8c3e990318948b38b0108fe3202689cac713b615a46eb8d13188e318c09b82c914560e5456844518c4a0edc2b385651d460a4c30c840508a2101a751c2c10f121e3c78487c5242e4a4c6e64c29884618944ed84230c4a0aac1bf929104de2b7c6cf8b07047a09a419585670aca1bbc1098c291c06281c087861908be11ec5808e9789b62e72701c32b06fe2b7c583870704260f043db87550ad6159c2b286e90dea02ac315861901b2370436784ff039628ac63ec137035d30a6195837f0c4a4a441378d9f160e1c1c10983c10f6e) (ReplayFast.packedGroup 6 0x298438484610aa620343a3816b0292052c53d41e390ae04e40f182f51a260d046dd8b011aae2c1a6ddc5c725f2355e26d833d1d050bd60e5813903c6163430b82f5133e06ac534499f8682094c13941ab8272072c2c685df0afe29ac5338a6108c217ec0d541e38dde0d0c34541ab8e12087c507813703d2081c37485ff067a136c2a98dbb21f22034404880b00de1d1c3ee8751233205ac0f181dd089246cc3e887c90eda1ef4427899f0e1206ac536499f840e0dfc1e381a524da355a17ac61710ae04e40e5858d0ad217fc7c58949133e0bd44ab8a9d15462a3498580cf09b61c14231855310121f7422483e707fd2a96397896a85eb3e2419589491f16185c2ff8a6b0e064c2c53384db14c211842a9880d10121d1c3ee82f524e604c487c816b00de078c87b840285eb3e241958949079a1bdc37a85ff06260c5417a8205019211241f3840300de3f9c0b68015026e0b7c59f8a0e953311844b1499f82720f341bf894910ae072c2ef86e908be109421785fb0ea64c044cf8211153a2a64552499f934626a48fa899ea6034c2430b8857039610bc2fd8139079a117c1bf8f89065625247c585df0bfe29ac381840507ce12e4098930b14ce136c2a993011012078c3ee844914c14c2e10a821112a94c060b58747260220349738aa0a613072c42b842f02720f347c489491fce010c25c53078d120d32982c7051545215e09c822303964c140428856a60b367c9824d6786d2088c1e68c751ace49cc3169271a4e23692939d2731b2d4c1609c85d303960d342fd93029527135c549530384460f342b6856b0dee1bd42418c8718ea01f404081010176030c780802b22060e8a980c6fb0e8a1d2c41a884b25ff1b0436f86809fd32c1c5638a2b02923fa410492fd826e05aa97dc6ef068e1a2a97cc96905762aca97bcd95244145b60a4870322ce45b43168ca18e96212c05b4857994210cc643413990ae04e453452f583d213e2969c33f06662d0242bc13925a61bbc56f808512d6276c15b8ab510ae1a2458384db1723281c5804857810a25ac4ed806f0dde215c5808525145631ec383833f1721215e30b8ae90dde118c42b8c7aa5e73d7c0b75189961228ac862c5070722316242bc33f0e0e084c3748553084620541bf87b922be2e445848a2b0a621b4a09cc6ef0272215c45ec68914d5215e862813925a626f41098c290c2e298442b8a6709b622f242bc1390e4a30a406b8857039522f64de883900de17fc230916325ce459c0f1814b1012296c45e8a62a18b04e452f4dbb842a329209cc139140f11fc460c5210aa918be381862e90af462421a885682734b4c0e5858d0bbe17fc37792f31b7e185c963813921161a242308c5504260af40378e93140e136c8b3916325ce4afc0f1814b1012259445ec7dd08920f9c80f413998aa36fc30b92c700de17fc3778add1b762584067821908ce1c2446088bd1b7e136c8b38ca525ce41cc95f85ad1012203c12987dd0e7209cc8fe80fb065602448b190f9029605140a3813921894bce04292d2a5e305248614a078656281c1394a99949e2a62969d2d322f21c92977c1492511412638690490ffd4bb638289a4a5d7052409b897aa5d3195c26249a5842a2692973c7090aa54b960a4816a92f708244bd816aa57b4af43a152e384a60d2a969d2d303961bbc344858d25c309d4129834b04f14b7e3ce8310a5bb0e0455d52db871a28728bfcadd13a208548bf52d9871a2e728bfc9d115ba2af456b8ae10e1211848bf49a5a2ee136c4d252d3a5a64b5e6df92d592d634be6978adea5a7159c2b2861908f2101a351d2d30572286c3518aaea5a728843518ad8a59327444e582b913b5359e0238d66818303047804ca58e1232942a941cb8ada072a79cc08522f13cde2a9880d10121e743ee844925922baa704d01f07e21862424c84902d52e461098137071a2e440b64ddd8c5a3ce25dfcf3702dd2e166e986291bba0a547044a07970a2efc4ee8253140d4b462309166a59f2b7415c8ab2970b0cfc5c252cd89b61c140b78f370d014b2e0ad8326a59345dc55f4bb397661d92963cad7057a258a962c55b16014b0e164895ea58317142f3882b10663c5c3b68f13045548862cf9220a57f2af415e895c9baf375c6ea52bd8f320c423c5c78b0ece08aa95dc20d072221423fec7fd0f6130a66148a68a56714542105189844a121c0884f5d88c2299a797c0371eba47a20dbc0371eba02ca0d7c223079a02e40db81ae90b704dc0b44753a25e13ea0d7c2230ba6035c7979188835b06b40eb81ae8e931bf43a98755108e216c7e986c70dbe4aca0b8c20b075605240b487430e921d1c3cc871f0e72203418880fb0db6066c2a8416d82e207640b651318416141c83c92b5101a202c07887470ea244c27adc1dd035106ae1c981ab20f2297440683790f2e0b1c17c41cb9eb6072a797c6e90dea1bbc6c18f2ea573215436052b78f3a4a2295ac50720f23e4c0d752b38c4a19fa958c94d08ca2982689cd1314d11c963928a68a55b1bfc0d552aba0163e6c15652a996ce28345b1c4d716c54a9e053843a9307029c210492f93060cf4198892e9307260c197893a996b189465a52a3a5460cf419889f0a5472d041978a0c92a7255c4a9925388c22552742c9f9067a2d6273dce851cf6189473c524b938e2a1c1998a7c9fcf)))) (q (q (q (ReplayFast.packedGroup 6 0x136c38182150aa620243ee9309261e44864d2912122cd4c3e984930d86564382984c95d23fa2afa981c11907ce007457292b18dde4b42572c6ef0d0612ec30886150c2e0a4c6c288c90e123da4927846115ca085497b8d6710121f748fe917b260d493e43e88810af93da647188e70af9232646288c90af9361646b88db0af92b965728fcb116a269443e4ae59102269445b4683868236120d7c66102a21ba437787f50f3a1a0a08cc60d02321c94833860d035e29a241cc2d306f106be08c8839035d22f624f84b4835f185c3778a6714c211840d783490d1906be0d78a6a907304644de8617003a297c5338a6126061c2c230930114c622f452f821310721dc66b3880d108e136c8b541af937a20e48708a5a82330464833860d035e29a2389c64f09691b6e1ee83d911b6132c26b88ce862308d41198d4083ab0854384862d08c22bac4318ae4835f04642e9832b01ce0edc30a8617052600744de8a6714c20afc98182150e1211843c787290db60d0c1888d3d22d2430c751806f026e07540d78a0e8db726f41958a6b069a1b6c9808a628db708546b3880d0fea1d1c26d8657029613148b1816b07d600c403a46879e061342341c4c3147e124416386508233419408c42f58d0e1b6c34141198dde0464346832b06860bd2188c6e90dde127c96884cf0ca23bf40f581fb02aa0ab41e6836705b10bd630689bd14ce085430b92b126120a4c2ff8a6914c2253444b889b14b61c2406783ab02923da45318d3d05ea198407692e720e6430c0998031012a203403887130fea1e743b8831109893da62ff86ef093e4b441f3924f250904665338f6902314c2600e9302a60f21c4437857ca607226444e8fca8233046429691ea823318344de82150c2e4ac45358d6710121f7438285350c221854149801d0bfe1bbc44c8a6914c2253444e8a6d23fa15f41f392d114c6195c8d28a5d1d2e3f8424886e90bfe1bbc08c82d30ca14b4624f84ca9ed31834308801d0bfa42d437786890c1a184400e85fd0a5a185c53392b1137a29ac9688a631ed23f82968c60d0c2200742fe852d25a14c0624f8f40a5a3184430a8899113a15f424f84aea5634ac4552522192da0adc55b4fe79fce25a22a5c7050a95076e38286590d02212c42288110fca1e642a981db03b21124188d2210621152e2a592b9901a202c42388350d021b7c7e952b581420a3290ec17f061d15362a69211826e28b48708a1c8a9b08544cf854d03ba05244058a1d0ea2442a8fcc69702f21b0c3ab81a8a3eb052c85751f3810a101a8c1c847106a4bfa211c33f084543e61bc8ace917b1bbc45e5019a11a406287bc51f210542f656b82b71559405e55c82b715c53ffe4e582b713a13f9e56e82b715653e4e8f986809b770d9c14541cb826e072a6b3c4db190f1c142a9430b8f320c2a63dc33d160a31d637d8ae7159e2b1429d83618d320b240a4921c86171e8c185829506c12a667c9854c933f405c2a648578bee409a2b1d1f9129904e60ad8328803b007409c902683970e4c95a41398bee007600e89db03962a6409c8857003a072c97d89dd0e06163449582bb1396185c4cf89d3139a119432c906513a614ec2ef89d90ac617ec4ef45638bfe2d244d6900f167e0dfc2b189ce9693141c83c839323052a662fd813904460f340e5858d0ad24c0c2418c8718ea04046b34857937a007609c90650039078e58183371589046610a870909b6154c40487dd0a6a253444b889b14b641cc06791fd0756052496889a50e3e488402d8ea300e6046404a92108357140c532401d90ae04e40e581e3003a344c97d858d1a2606ac9518b07160215ac10a896b158e03dc317c1490cb24b322b5d2a3160e2c048708ac6835732142e392f9065e136c870916d0c5a01bc85e9278803b00740d58b0086d32d2494441ab90ae078c30b801d0dde2b1c552832f21c231ea09ac06f04e9007630b8135027200741e6837f1f120cac0e581ab25f6078c42b85df0bfe2c0c5628ae70e06196429d8369167e3eb45678b050ac71a648d292b886d325a4108861715ce14ec562814911aa2364581837f0b1a177c2b6856b0ad215fc37485ff0c5e28a40f981fb026e158c1b480eb1bae2b3c1be82a7050609d40418f02826b04e400e81cb03564bec0f188570bbe1c241e6837f1f120cac09a817109b60854870855312ba202c41a881d143a2cfc7d68abb15961a64360481d842a154c4058751026e3a8c87c81dd01e2069200ec1cb027206ac97d81e310ae177c2bf820703d6087c00e862e8c870eac40e462f8bfe1bbc5818ac511b22354573896914520eac0a4853b019e158c6eb84d1099e0f9c24e91fd15f21f9c0bc87588ac704dc06784650a7619640a483ab067a1c0c0b5862f03061d0c2d687990fba1c7c40b9289088e0d6c0bc86430ac529ee7ff8550803b1c240d58857003a05c62338a98803b14d409c821f03964bec0f188570b1a007413c827300de355c1248ac912da28b4575832f019e04dc0b8401d8272087c0f5820703964bec0f188570bfe1bbc19583c7003a2b244b68a2d15d6052406781371d46375c26884cf093a0f9c57e850325090076195858d21c2136c4ae8a1d0aa604dc406880b21f21d1c3a8806f01e205ac13a81dd003a06941c38aba8357078c09c86ef03564c1c7c441ab8dde1a240d542f594ce) (ReplayFast.packedGroup 6 0x4dc27f85230a1e3a343a481a902f22ac415d8966830704642e387030c36344c6df8ccf003a4be426d860f119232141a081831f120f2c10f837f0f1e3d0c501c215103a04dc4b2896382963a8a464c33721c1183e23084670c1e258a421c613248d060e08c861b1a2636fc97c801d0dee1ba437a86ef06824b2c1198fdf0306172c30d8dbf1a260d0466785c709b63d0c421484d85762aa2421ce810c4a39fa3c7ca1b057624fa307c6130c1e4c1a0c1d3070afa0aec4594119803a04640c1878f1b3e183442190671601210e30689db0c1a2c1c46e88df1f96136c10a884d15e6210c5638337035e20346b3885988be47ca421c14b042a136c38280d70c1a25244218adf18fa117c0d08a2b010a3242426c60d160e035c46e88df1f964c0456383370292127c10a84db0e0a1bbc04284cf03d6044c22f92411d451e3e3068183003a04644ed860d17221bbc344860d0c2e2a944b5821111ba237c7e58b0709b6359c406878f15e6210c5638337035d210e6b3880d108e252463e904e8f1f185c3068ae9154a25ac06785ff04222c1c6b388090fba11241f388dd11be4ac47e5477194560e4458446db87262882253c4a32501111e2ff8b3f1f5a273c8d289de8343084c0d04183940e060a0efc6e90bfe077c0b98179088e275c20484a709f91b1e0a48215065e3aa2327c253068a4b2a0d0c137071a2e5a0c1c1190306068456e8f39211518560f584c3893e133a0d0cd9f0342060c261864f0c2a3aac4ee464f8c2e11844e94615803a1854308924f13a2193c10d92e7101a277419a81af13a9193e4e88c55023200744e689dd18fa193c5ce44c38342060c08c86110c2a007462a80d7249e1bbc042849f0985193e363838d135913ae1748a3e8987133c0f591ec8343367c0d041d587ba0f6426541a1842a1c240c18617098626ec27591691bae193c22f862d08c2075456b92c715d62afc03780d7016e044c425884d043a20443a587b91446401c0b581a10ffd193e2758dd7098645a40c189bb042a1c24751864f15c23a4c4648b9c8c9f13ac6eb821525ce203442384c322d21c240c189bb2186185c14985ff0c9e039c63887231e121b6c4d29217016d1b6e10a87711581193e4dd90e1257d13ae26181830232184430a8617003a1bbc42184eb01ae0c44042878f0db615f424f84cf04f207ac327478f8c2e04640c184c309d6210c4dd80850f1e18b42308aeb220a21624ddd20523951e3e10a86170306130c27587090f1e2b845648b9d02923a8c464c13106fe0e3c1c0921116162b4c10e818924ad1e3e10a92e7101a211c14986170232060c26184eb010a039c42187090f1e108c4649105134923261bf831101ae1ba437a88b725b64b7410e915d1dee0a0c08580bf1e0513ae74992bf066e13aa421c18309860d2a3c7c709057e2af48bf878922da2ebc05b44eb842a1c2474992c7257e196426d846113764b9a261c11904a6060c00e86ef098644f496588430552375c275808504e2193e123810a89d73a4c63e84ea8987046412981830c22185430b801d0dd21bbc19584c31bae13ac06b80851a82193c22f84610226043c46481e923de280c41c464f8656085438492e7101a211c32786c784a6021406b821d0216091c13a464f842a193c0a58ea3026e45ac516464f95b24b6451244eb842a1c2430b8e93258e118427582bd0ee22592275c21525ce2034423870922d62b62270c531096d130e08c82530c22185400e86ef06b7056c1948f4103c708dc1ee864f0af9076e4b690e112b9060e08c92fb06b6185c08c90a71292076c4ec8ae7158a2bc45818dd703c645a436389d90bfe084438186590756235446c8183160a3eb451481372211076e1ad86170232429c4a483b7052617fc29a870903b62bd44ee8aeb1baa2b240a58215075619842a9880d10121fd43ce88170986131424883eb07d213844b68c0d0ba60cac8c744e18a6a1ba42ff80cf20e61c7c20484eb02e613f457e41db8e120d6c30b8119214e25241db82930bfe138407385d3057e0cac3c4878f1e121ca463889d3139a275426a81da98e3375c10a916921863a8c0188075009e01540298f3689c31c241ad86170232429c4a484e115cb14d437485ff13a6273449589d50756054432c8219019e13542a99073101a202420487f5102e1c7c26184eb02e61244274c4fd13ad1386384835b0c2e046485389491bae2b941e58f8903d2087c890837f042a154c40587510dd217fc55f8ac112ba28747f090730922102427e8ac309c213a409b81a895cb04644a4832b21c21c2410a8553101a211c8b58ac092930d044a4868384a6210a1adc11925f60d6c37781190d06183400e8ae5093e133c0f58f89079a0cac8bd8c7086b7185c08c90a70cee0d6a853c45f26062b9c23290a712d14c0e22f846108ce429c4b148598e0611844e98859157d0d6e00e811915ca1bbc341861726064c244ec8ae7158a078c1ad86c7a2f625a21adc65902920eac29d87030dd217fc067821123fa1f843ef87e70fc61e7442388350eb21b94944817306b60b1c5678b3f06f20e5c514837f160a05e433f8af90c4a129c27c84ff0d8d4c26981801d02322b9437786830c2e45ec29a87030bfe1bbc24f84cf028607cc98489d3139a24ac1d586590432033c8fe92850fce1f8c27f87590dca3e0427389d6a613)) (q (ReplayFast.packedGroup 6 0x72a0edc1e9079900960128ff883971c1429a81730232007437489db1256272c43e8881135a26f43058219019a3fe41a089d308c62b9424f81cb101241e42a8884b13bd072e1d685ff0dde1f7485581df07ce1c7c0a184d2834f0cac0b981a71456283c49f860b0682288c0e58a1c834f136c10a832b0e0a05cc09b8baf0c561d3c1a081a70ad60dfc7f486c7212e076a363d0971039069e10a854f101a202c3a3875102da05ac0ee8149034e03c44ae456b879a07a40b985030d8e15ac57d8e0715491d3e09b832b02321ba4689834d0e9e0dfc606884b89fe20e62fc86ce8f1f118c530474f8c12181c09b8215003a1ba41e681e90d8e30342a78387101a202c3a3875102da05ac0ee81a701e2257c41c93068d8f1ba427f90f08c570cac0b98a6d12de2c241a0860b15962bb40e5c46321c1060e37d81ca82e7060c79c81728c1f07cc79645c785922034404879d0f46171a0b9c1731379171e8d0829506bd072e1078bae82e7367c0b9417f83e60df20b9c1830c3604640e585710aea186406c8173185205fc112847b22a105fe08c81730c36072c2b885750c32060c967817f09cf087430743698dd214c4367417f823205cc3158c7d023205cc31584e70b8e0da20b9c119039615c430d85750c32060c111860f02fe060c2e9811914d60a645648223079a0dfc19581cb0ae2186c2ba86190dde28b40b9847b0bd905ce09b8b030e121d3c3638c0d02e605e427f8f8115f905fe0c18119039615c430d85750c32088c0bf860f81b2030c23a811082ff060c30790410306088c1e6860f072e0dfc2e9832b0232072c2b8861b0aea186437486ef0f1e1d3c381884b02922b045148acf041204dc164816b02fe4a22560c0d922da01bc6ed484b958a287409b8c0d09fe140c56184a3082a13d23c7c1830532212c507460f8306419c08c81cb0ae2186c2ba86190dde183c3a7cb971bad183e0c185d30446183c3a7865902920cac381878f1452082409b8f928e9f0cac111878f1589183e38185d306560a645338a0f14da085426d8bae839704640e5862b0c1e26ec1b4811909ce4b3c833818289cf046430d8c290e9631cc27390e08e97136c10a81490e06438409b862d194205aa1b4caa705722af20e5c18320ce060c11183cd06fe174c195860f02321ba42ff81cb1f5a2cfc16d834d06d22adc5818ac916162b4c384821502921a641648e5d06162bd4404885525062bf428086c50c5246421b4c183167e3eb42e9832b023217fc38183690e06060c11183cd167e3eb41bf85d306561ba4864874989b608542a990e1101a1d244239283209e2b023a4cacb15762b0c34c85012039072e0c18223079a0dfc2e9832b0c1e1d245818a2d14d62b2409b81cb072e2b4c0bb86c71bae0214704817709fe145c8858afd0e9e1e8c82146c78e121b1c975845f0156424a0e5ca2d026e2c0c384837f1616141c6068dd7010a08542418401021e0fc40558aeb08c2072a3a4c18304460f341bf85d30656183c08c834d18e22acc5148ac50412052409b8749072e2b3c0bb82c925121e7c3aa874b23c206940b48ae7015601bc6b447498c1e060c2e9834d18e228a409b82090e06088c1e6837f06561bbc582910915e2021470484ff0e9206a40d6817901562be408581fb2041382624184af0972043c2508ddd808e0502667c5cb0bf931c60c182230ba60cac638878f0306174c1958223079a0dfc38184db026e303428184ff072e007437486cf199e05dc7048ddd010a46645604e0989b61c0c8b686c725d601bc79d4ddd8e322b0a667c5cb117222ec2be808509061684201478f98e2136c381878f159645b4363806f08be118408980d915d931c626d8a1d22da4384037845f08c2044c06c8a228f1f136c10a8703175d0da65598acf158a2c141d682c90d32052432c8bf706d1183e6678525023231c49678215023231c431584db0e06333c30d8c2909ce154c406884718fa0464315870322d60bd430786250f1e3b9a667c18320ce0464638862b0b8e4b3a65ec08504ed3246119823706451e3e30d81190b961e3a351cff705e9171e08c870318e6082426d8c7d175e171c09b861b1852060c648837f181a13fc8f585cb010a1a8c3c7c15b0f1d32463748c858a5a1b4a5d7c393175d31c60c182230532212c5078b3f0232060c061852f18e207ec82e4c718dee1ba437a86ef0186061416f83291fbe098c84680651979212e0c182990ba629ac11183cd06fe0cac4258863a0ce299a425c13704121c0c08c84db175e29b460684ff23d6212c531814b23323a8c037862d10c53036104854f101a202c3a387511eb605aa5d7c50715634ae42a74861842a04dc0d481dd133d212e0ad861b0b961e3e7f78e088c1f2abc15c8ad88b8f2b8c15c8ab889cf43240c142998682174a0c1c61b023236fc68992fb0232333c2ff85c70e06183c97c81830a6a085426d8baf1562195c0a5878f190a0eac19b88c9035e20643168467101a218405b895b0a9e212c14c84ff03ce05cc2738a039f02259a3c7c1190c36344c6df8ccf175e2ac40a585c70cae183c97c84db042a1c0c1a08f890796087c1bf878f1e8604dc5018ddd02d52ebe08c85c70c1e060c2b8861b0aea18643778b9787e24b42307c1190c1d2ac655782bb12c9183e6df83cf1f660dfc1958227199e14943c785570412) (ReplayFast.packedGroup 6 0x5a411183cd0ba60cac0b98119003a1bbc14c816d08be06b43038609229a40641ad862b0e9e2cfc7d6845f09b61c1429a82230ba60cac3a98579030b030c297810f02224a6c0c281cd008603523a9c6090c0e17fc2e38ff9116622ec46783ad0d32195c608474f88be08dc19480c30db307ec088462b8c561ba4449888f1ff2190c1d186c78bf2370a321c6e90dde0b4c0bfc17f065118ae304860709b61c1410a837f0dd22ebc09b8c0d09fe140c41c862a8c5f0f741ed84f511a518ae2e38aff225e3e020d6c22311ba237c0d68a2b1f5a333c061852f16be04440c280d4835b174c1958223079a0dfc55a83ad09b61c1410a8535175e04dc5848c0d072e13fc2818ad115f605dc0d38af3029605ac4bd874301561c7c0648110834f1ba424e916f09ea168420a8f8c82db05a42e9832b04460f341bf8299034e08546b3880b0ea220343a384db02da06b47d68a6d035f08546b3880b106a203442384db035d171e47488eb0af906be38292ff0bbe3dfa0d6c1690532283a0b6c5d3042a088c1e6837f065604dc0b5816d03ba01bc0d280ab0912043a0d3c17314d105a60b98119003a05a42b18fe709fa1c142b581ad09b6069c4b58961035e257432c8361212e25bc2a5c33f17e6457a0d7c1af212e25bc19f886f10e23fe42a5915e8397211c82741af867e136c5ce81af039624fa0d7c33f09b64b620d3c11902d213f42b581ad1fce08542b18173003a17fc697860b217a033c2318d6710121f7422481a7137606bc1b082b71579069e63e8119034e15ae7ff892a89fb488457041ad823205a47f38173003a06b44b58961069621bc4388ff9065613f449f81cb0ffe152e3d99301108e413c4b244fd89b61c1410a8baf071a25bc84b842283970dfc1c0802512bd06b60b481ad069506be10a8d67101a136c38288b311622a9c7fc89a5035e4bda0d6c32b034f04647f381731a5e182c85e8463035a069c27e837f0846072a1b4c5f906d113f608c81731a5e182c85e846309b6007401281cb056e2e741bdc3811551072e00e88bf023205cc69788c31ff2085430590bd08c6359c406884709b61c148b5930115b1009630386e903123bdc1bc8235051a0b4c01241ad823205cc697860b09b61c1410a801d026e2ebc80b86c7071a22fc4618ad71ff24c04231896315b1069e51082b7143505a60b98119003a1bbc0b48a6b156e2c1c47188e712da277458180cd0c163fe410c8aeb08c606b47c483cb03d6087c1bf8a2d03962b244ee832f034d072e57583ad064a0b1c1698ad302ee4c0457a814b01da478436c87a906c506b60b98b070c162bac58189dd02322adc37485ff06560d045648149034e3eb48078b3f16160dfc56986ff0d320b2472e830b15ea202494190df15f9069e4ee8ac902922c0c0b98b070c162bac23185350432181c08c9211145a06b456981a706fe0e5c8988b0a834f0f340f481eb034d06b61c380ea834f28b44ee8b0324222b240a486e90dde0de41bd8f6f051a029c27e8afd0a06267c2678dd682d3069c4b489d914ce05a47c4821f14520f2c1bf81eb02e62c043058ae70a76007446b88db1ff20844377833d026e06b4562814901d62b3c1cb8b050df644242618af0835b05cc580860b15ce14ec00e88d711b63fe4377832505a62b3c075814b26022bc20b4c11915660eb40b98b010c1627642ff834102d23eb459f8c7a82d30d04562865913b2052419581731602182c573853b003a235c46d8ff902322acc06683ad042217fc3778a29026e072c1bf80eb159e0e5c58286fb22122bc424f92d1099e0f9c0aa854b08be03dc07a81690e8a101c3a88083035a05047ab454b826e084485587e109021d1c203806f02d1072e4ec81490dd21bbc1e681e903d6072c3a1816b0986375a0e5c7990e3e0c3c0bb82c721f1069e0d381ca86c31c1489041cb87960dfc7c481eb03d2081c3828173003a1ba42ff86ef0396276c495887d1102181c30586091ff2274c23184e920e6154c1b0840910120cc43d189cd064a0b1c0f182d309fa273c7bb89d689d3135426189d486c305cc4ed860b13a6118c08c89cb019a18243038f89043e26b41e5837f03d607a410387050a6a007437485ff0dde41cc2a9854b081220244ef8397139e05dc2e389cd064a2d940f186a109d1072e1e5837f1f12087c0f482070e0a05cc00e84db067a0d8430386090ad624fc9838137039630322b5c1731f12081c0f4821f07960dfc1b086090c16181c19e84db03d61c1400e86e90bfe1bbc2a5856b0d8e0e5c5118a1f08c641cc6b390e10812202450e87a3064a0b1c0f18f7709fa289a2b5ca2f15da118c40e454b86fe1c1437485ff0d72060c511846320e6152c20484ff0ea645c21b0c33d09b61c144b58a2b103a2ebc07a8aa516122f947038afa839713fc2818a02834f069c807837f167e3eb419587050a6a1ba42ff81cb137a277c4e783410d32273472e865913aa190c0efd28313ad072e807837f167e3eb419587050a6a046437485ff09b618ac0e583410e92077c305856b12b625744af83ad06c115ae10a80f708c618bc55f41df82e625ac56380f71ff9072e26d82150232007468986070c12072c4af93070d3214bc80e850112ce062c7c041cb8232344c305801d113222747fc878f09b608546b3854b101a1404423904f14ca49ec53141a7834e))) (q (q (ReplayFast.packedGroup 6 0x227696991d09127128426748819a5218b43148ee290e3086c1078215136121ae01082de90c328344fd82b913d9216650489f7057227a2343d1951dd907560ea868690970e041c6838f148115360f5854c909316646e7483993ee08245214833965e0ae45a9474d8e9a2caa40ecfc70b4210123c4c38d070228f23abc77105720e341c78a368e9f2d9c5ab82b9166d1d365b082b9169d026e04d809904091d261648a3e8deb029410246d983d2446a363c123028118d61ee91868c5f07d41be44f58a2a13d230cc1eb0db118562c19206804b04dc10486fb0049181e0a183288b8f03640428dda82331a5c2828179023115e63828ab0888f065422344e98a0605e443544a78a2a465a24ccf8903d60c92223c5151f010d7e107817725ce3d241af430b80923caa17cc519094d0a6632c8ed8835f08d41198237227106b61978abc834b1f943db401d9b3e00720d0d0e704f105fe133827482e708341c683c082db0864231855282d315c42ba8618803b281c00e411983521d5c7e94025829219647c9401d82e60074377816902da00944ed887d110227744ec8ff9137a05fc08c90cf1359046608c830b13bd05fe27481eb053104664e88c7d218900960b6816902e600740128b0714d604648678a2c823304641858b0a82332c0c57088e311ce3fe437781191bae185424c411986724312012c173004a04641858b00823305a40b6802502fe068408c8489018614cc2fc8440823305cc08c8c2901863f6c5688381212a108a0d0c173034905fe26d8705004a05b40b98c7d02fe06941858a2b0d8e2b1a0bfc16d18fa136c382802502e6046400e81a5034206b40d3837f0c0e1ba431a817f071a224a0d6c4db0dd2316427f81ad073a43c20d6c7ff0f661fd426d8c5909fe108c22f81ad02fe0f6c2fc843682ff1bdc37486f50dde3fe47998235046e05fa0d6c6e90dde0b4c32884910946127c8c28aef0a0628920d3c38d0702287a0d0ca2b071a068462c814b09fe140c57981a715f506961858ade804b05b40b480e702e604640128b0114ce181c86786e915ba1c1c19f8213160a28a41c883c10f6220d43d787a30f6e1d543d98797074a04dc17c82fb058e06942bc8ace834b0e4434c817721a61b040d285891e5d00960b68c7d02d2111c10e802502da05cc1a5874d035e171c26d86e90e920e7c56a8c5909fe140431781ad046208dc779474982e61d342e38607043a136c08c86e9071e108c62c845f09fe14048a68ef7253218bc0d645c7843a22fc4618abd0b8e4382223c02502da136c382844715962b8c51786c782920682223c4db0e0a085422390c5143a19642a541ad843a1b1a012c169035a08740b681730e9a00940d7c8e911d61d22012c17302d205b40d6874d043a136c08c801d0dd21bbc0d7802515aa108c62c845f09fe14043178185043a08cc3a740258c0e087426d86e9031200941bf92990846316422f84ff0a024534317837d05a63fe20d7c21d117e230c7fc878915aa171c0d747898c0e08743748189004a0b4c1be837f229a117c0d74753864a0c8c0ab82628e9b087446e88df15be2c241c786c78846171e22f8184835b136c0b68173003a06b4304860709b61c143638ae3145e171c0d0814b26022bda363c4db0e0a085422390c51126223c7fc854b0cae4c04512463585a615e61bb92a506f1111e3828baf144106b68c48ade82db05cc0b689db035a0c2e37486c6835b05b44ec801d110205cc4ed887d1ff205a44ef81ad13ba273432c87050a6a174c19582230dde0d3414c818306161a0214cc29909d10c2e4228447135906b60b689df02e6276c00e888110fa3fe44ec89dd02d2088c2e9832b0dde06b40c18749135906b626a8c4d09d105b60b48223079a174c195817302320074377816d156e2c1c47188e716060eb43058ff90a6a085457580d1035a2b240a4830b16163eb41cb834d145a2b4c09b81770e3e1d0c24c816a861705b40b485d3065605cc5838b03035a2b240a486ff042a007447388e31ff2046455b8223079a0dfc37485ff0dde0d3424c862b145a2cfc56982c90d3239741858af510124a0c2a7850115f912662bc8dd685331234042854c835b04640b68ab702e62c1c3058aeb01a22c0c10a8535003a239c4718ff90c12181c1d6816904460f341bf85d306561bbc14c874d1f5a0e5c5168ad3026e05dc0d6863520320d6c24c8af48c6b0854374845f0c6a1b3c27f8a9910c11d360b681690ba605cc583801d11ce238c7fc8b0304460f341bf832b161606b43158a2d0e9312240c2462b8dfe04dc2838c0c835b4c046eb416d82d2088c1e685d3065605cc08c801d02da2c04559860b075a2b9c29d80d1035a2b140a4862b1f5a0e5c5148acf041205dc16492b70e9918ae46d88d71ff22acc1d685d30656088c3058b050df617fc377834d18ea2cfc5148209026e44245788579893e123404284cf0a9b07ec0894499829621220d6c1690532299c0b6c16902da06b42e98859069906b60b4816d02e6174c11183cd035a1c141bf832b076e039c00e86e9058a1e243c887f11066438445b88b51ff212647d68b3f0e91126687084db0e0a0854908854d0af2287475185070a06052c0a291690bd2126424f84890bf23b5a2bcc4db21c2153450e8507159506b61958ac7261a117c46f88dd09b6088c0c28fe882db) (ReplayFast.packedGroup 6 0xc36047830d0abe15743bd827e861b08ac0f087650ac23c5c13f41e1976608aa0ebc3310592196434c86fb144e1e4c422885524b20bdc33f86c10b02075c3d3836303c21e8430e859303cb00ec5e841d78d321bec1648331144e215436085df0d8613fc32c88450cfe16043c9925905ee00ec4d381d710a20bf433b879d061a2d4c944859903ca05343d085ff0c3a1d044e088bb0c6e282245dc249047241dc45d49c1983241dc4e047418a0e04ec3a085b4983318dc54e41d786620b240eb4a278f321e8c5134c1597423df45f949b99ff218ea0c9c51b1371063e0c9818e8937010424d45598a4208942ac4b9987e22e625c3c41507e22e1a5fbc3431fa12fb620a84369783065435a837889eb199c7d543db87b62f020c7c18f0055106e20d84f49783105c2be4b9988aa115c37781fb09a52e1e22a84570dd245125bcc0d908b51fc602480c68fd3071c26e464580c60ffa29cc1050a85126e04f802a881f0274015417b8132027c3bb4005982a00145cc803d0a7614d4618858307ca1efc3f5817a800b001460a417b88d218b45f64009824600aa002c00517762f02002c53b0a6e14e429a82310096361c5c38c310b0605ec5bc8bed0c5a11a43f487eb0f923c6c3f887bf07ca000c0028009081e306460e83d900c6027c0158123024230945fb86450935361e01c853b0a6a2fb407a846b0fd61efc0a78c3082f714ec29a817b08d61fac3df9293186105ee07b8bec81273c5c049828102f61c3a6b4c67b0b75104e2e184129acf4b9c88a84c49a971c242a84d2f843641222e3c2230b8d34a61d986690df133ce778826699d70dbc8994ca18c920b6a323c64b0c8e1be23c5c78b05811fb63f687c0890b121431d4c7b8d560df263ac13d027e4022639c0d1206531c633286630af931ae30084650c61304610b8c10989b199c3444c3f8cce0fc47d581fb08b5304682d80fe97e70af41e24be5829613649744bbf8dce1a225d0c70917412ebe1f8915a974308642338552972f0cfc7bd4b67891210f25b1c21d08fa41c2537c6cd039901ee33384d080f301ec0008078929f253c53a8957056e2a1a4a8c5a50df1253e4a882bd0572253a4a8ca6f057625425b0d1a30056402403082b296bf08cc15a479b842e0f0a357c53b075a18148e782a28adf15942b785fc83b3119435741d783b2075c3cd49a78f661ebc3ce87a3134e0c3a5adc5310dad2d66374863696af14b436b4b5582b6407c7a08b3524452a267168e2890831f943c243bf8e1621041df4a7794ee0ae4544431d824a0c72560c58b1581130e33584c28c9f19a43274b53866e4bba5a8c66b25a12d3e30290aa8d5b162495042f98d5a0be259ec6a921ed2cee33992ca966b16a48b0464d82aa1932595c399229528e626a919889ef13dc51c4b2588e2423a51fca3f1f89207651f881c963f37546eb8eb4961f1c142a74aff9e8e0f7a57bce450cf6392a577ca9f151e13644e24a9387e2407a400c0611561142628488010f812a165778a6894e71c2481d8630939329cc54249bf938e270415c89be93872a4c4e484d513852a4e26d8a9295eb297c4de833f14d52bc652d8a67137a459c5354aef9eba2982208c09708212bb6515846114452b9614a8b8e9583161c2c18da2957f16142c4858b1d912ac62d182629553353c2c58e3894e72a7415c8a72936b213c01a8f9e90e300ec6224839936a21c441c4aa582f2140c8854a99995e390c6a58ded0b0a3cba1e2c70b078929267198a459776352a521c709207d290610d870d0aa63df482b40c18176030251fc3d9080926d64388213041a26d251ec12d096928de34b81790a0a13b24c9cc6b01e232e24c0c50113251eae38284d51aa6413a3abc97f0eae0e4c4c0479b8f364a223d0c3a90cb20cc416488530f421eac513d289134f07741b1497f934e0af44bf4a1f97523f3a4cac3931329280e79f916e93f7016c128452982962efc8b54221844214a24fcc6fb09b63e0a3d2c33d09b618aa3cac79525dd1e6e3d2879a931b136c50388e692e326344b849f599d60a5467949bb870e0e2452447418e8220a208cc393023126c613c831904e926a631686291dd5269e4bf82b71675269610d855292f725ec4ca499b906a1afa4c6c99b057a26324cfc7050cae13546c3499b93362cf24c0ca45057628c24bfcb5b05762c924b8c97f12e226024cdc2bb1619264e37f928492970e3c1c6894a931b0adc5874971857225c24bec209026e30fa4bdc97d057226a24bbd0770862156a4bac97b131a25d2473c97711cd25ee4c982bb056e2d424bbc977057a25ea4c9cb1b057a2cb2473c8e7134526364c682b9133525de5aa82b71669237e46f897716b20adc59c49779dde3f7246fc8df134d24b64bb920912620ae4496497b85762c7a4bbc9f912720adc4f5496393d2282415d893691d714545d048e792ee0ae44c748df9dde264a46dc4d7165d234e26d84d91655233e09184ae918718b493c48bb869609ca23dc22501b211ec088486184de09ac1934859842a4b32419ce5b05ce365a3a7d2a90e9e2184504474f89b613645b0474d90661d3c3a6885910c31354500474f90661d3c5b18860906720cc3a6885909aa27d415c89e48e9b136c26c874c90671d3c43084d7106522de2d083fa91673a6c3128e988f131e245a1838714890cd64f8833513f1)) (q (ReplayFast.packedGroup 6 0x209c41488250e661fbc3c8882f016611bc23682c50586470c7aa85e90a0e15241c892770b821f7c41a86c28edb0f7c3b687bf1a6e1c546c8440f9aee103c699449b811a00841fe863d09360f7c6bf8d791a62324c2cc85b5104a20bc4bc8d7b0a8e17a435e8d650ef23d3458049798b6a20944178f55085635d224dc7bf0e2a16d42cc8eb51a6d06de75a83de811b126c0db808d0b060f7c3128eb48edb18942c18eb5253916c62d2866707f5126e1fe8ee11bc2023431681b70b06103e2cc8bb0836f02341fe806307b206dc6e58ebb0b32126c7008235060633342d8840f1afd16c62d890e324d9126e04681b71b9616641fe8ebb052a126c6bf8abf0b621bae41088291e121db4003822a893706dc6e58295011a0ff475d862d0c7a0f6411880450936333407a8dd314ea02144bc449b87b2018c118804500563b041fe863d169a29d41378e710cf61a4459c440f808a4a9c0154303846a018c1ec8041081d06de0db808d0c4a16041fe8dcd0b3216d441388250fde20bc3758235060635dc6bc849b1eaa35d2181c6eb046a023431285811b9a16642da8825105e0ff403183d9008a0c0c0158eb7014e3d5475846eb811a18940db8dcd0b0216642da88211e2e3c243568d3b060637f2356c2950b8a49d4005827e89370ff46bb806307b2126c6498f510bce03d469d85bd08de11b4053854708864acc6bd4303811a18942c08dcd0b3216d4412882f10423c5c1fe806307ce0f64118804500560224181849b013a3c443758f55170a1ab2375ceaf0dd637ea181c6250b0216642da8825105e208478b8303198a37546fd80a71ea63aba181c089254e18942c085990b6a20944178f5510521e4441387ef0e662084784830323ad2e1614a827e860700142e085bf0b8a329c5e780f50bd211b4058846f05860b140599277000215241c887e70fc609443dc86e506061ffa0dbc08d0c4a16040db8099045506de1ec806307fa02340db80410c4a160431e8b851b8e166446e85b50056208404e8f171bf60a547894b8580760f6403183fd011a06dc02086250c7a2e1467488dd005602f40a04b858c4a0ff431e85990b6220844128f09105e001c7aa829511ba1ab6020806307b2126c015809d1bf106de2c081b724da08ac6518cc5005a16642d88821104a3c2441780071eaa0a546618f3b194d06de312858101331da47558766811b0ff41f38099157e2e1438e8eb91b92302c6078ec9199603d4314808d006e1ab40db876b0ed247643f7878d105e11b416182c50bd249dc0d292ba970b02641fe806307b2010469f802b046a2e1269fc09d170b2e1475c8dc91d92375c6ff4b85957e1c7204cc3d91a7e08c40228dd307fa0f640318231008a00ac7a183fd01322e145e288810c7a344c6df826f0ab6272c55984db0d222ada7a1c0a7013a10ea6e9d009003a0aca04ccf4307b2018c118804500560ff431e896b003a276c1088f47013a2d3404f8099156a1ddc15b8dd315d22b7c23192c49e8f10ec2208419083a14b420484ff0a5e14845748afb161228ac58081790d2e1bfc23184ee9d0b4a8c59d874f0ab63a1419c833b13b93d0e04283fd0c7a29a269fc3fd0c7a018c1ec8d7d19a6368c56083df0f8220bc2f38f511e86170c69f80811e76362a7a1c3fd1b26018c1ec85e71ea2170c69f8d8b046a029c24d802b1936020c07a89569e7708d4053802a9e673ccc1a683510272088c2a183fa9e6f14b425c4f339a960fec2a1822306923cbe33483289e57367c31d4b2f965e2cdc26b89ec9d37174474d4ef7885212ba778c3d907ee4c042be4eef83da0aca254c3d907ee05542544c4f8b06313a254c4cf095215f2776c0391dc7160c2cc8c5691d723ac25c4ed78ab62a7275ac7bf0f823aae38a882f1907320c2da4ea98dde18ea74dd26b051602841594e99a50e2d8273bce770c5a39fa749cd8f0c5a3662746c46313fd397600e863a9cb713640a592f317c9394683380869c53182c45b4e0981ae0aca23ec0d90c1611f43bb4d4b8cce133a643c20f0a0615425dbc48d203521563508d4a8777086464341398ce604e2180ce1105d633fa14dcbb72379023635687690f1a1dac39987651e12162401b80f50c5206dc05882c3058a2154005808b011a0a6c10683bb0ac21704128830106063f325dec5991779125e02a83d70f921c3c24b91b2934f269c8054e079c0e0bac1798e509c0f34541738d009bdb094c1594ddb829247ec5a94a0394063d126a5c20f0a06352c88884ec9baf162414a86292581375614a928e9477212c4dd8a3a9b9f0ec41d791c68f6b1edc3f284650c02033c85f80cf08ca1edc3da873b107603f463580ab0bbe10f22a0c54121dd129e24e84a69b4b163413c4d8782b619cc7a2832904a60d42618c89d141900260218008984b0eac0a4875883b3033c0ec44ef8aa244442774c1d88e618ea60cc471175d1b5635586d48c2b014c30a41d78712075a37ac28901421bd25e8c3430cd21a3a5d9c2bb0c062d7e3848ba108ce40e2537c5870b063baa513c5831b49270611a8b5e934f3d0477e48bba03e2cd459d48558b123d84356437b86f62aaa428c021002605023d8c3b103de07dc1d79231073e0e748e08a6e8f4f084c10b89368f271ecc423833f209d1dee01c83e08e8302ac2204593a25a213a2afc701067621443d991830f61) (ReplayFast.packedGroup 6 0x10c043826d14a203bc1fe88c081df25ac3978b0081671484220409987fa18f4207809904da29a204cc681036e0a4c207832b02ce27d41f38099016627d46cc8da319c235f401e8fa724561f1c3df87c11b161e443f5882f05860b042f385e901f203d407785bf0e02326c21581a51b390266149871d0132345c7648ebf00761e2c115876b0ed21fbc3c6882f0586179c2f480f901ea03bc2e185bf0e02332c759842b1d8a06962a386bd08d20f040d2844a81331c740f280990456000401d8ce90b321dbc93a41e59b96079468c4681881e059c1fe868104da270c37541e58b320792375c1b70526059c4fa83fd0fd21c746e38eb90b321bac2da47e982ce27d41fe80b31b251d0667586f88d03059c4fa83fd0c7a26ac53445ed831a177649289a6850f0a1c30890588b832a342318a9c836f059c1fe89c3081e1774046801507fa18f403185c1010e06dc1fe863d081e17044e389830bda29f419583e700de1d0454884d70d011d0620785dd07fa18f42e085ed011a05543a088b315451d0633b834c8b83103c1fe863d07ce01bc04285c10fd228044f5892d12720fc4066855b068e27fc4b18a0d0c0a118c10c870508924a143f384ff0e7a1d0407d47e9881e1fa41a383fd0ab6170404285ed0c7a01bc5838af307e225ac5748ac71602118c8b347e9881e02141fe863d0b8225d42f6834b081e1774497808c8b8302142f6840f06560ff431e83e700de12ec2e08347125a25c44408681140e1fa2340c66102964bcc84f45c1897602142f6840f06560ff431e83e700de1704506892d13e2195c2ad874f12c6427c38287f3108a1a022e0c4bb0296220472d88df1682156c330874f0b81220610982150422268c2ad89908bdb103c2ee808d06560ff431e83e700de26342f6808506820d144ba88df125a396c1098211132117b620785dd011a263419583fd0c7a018c1f3806f138e17b454889831102396c551498d827204b60968f409103054c33488810652052c0968f411521260e10982151dae2a1a440c153002a0cac03783430cd2394454389c906521c3416890af07022a022f6c9c702a600542f6812d1e822a4426b8e51153917b619481390cd2479a2eec26d1669103e1fe863d0bda1a4420780850bba24b446f833d1cf64b522eec167081e09cc1fe82530bba2afc73d45dd881e059c13982531506021434885ed07fa18f42ee844109e214844ce45dd91021774010840f02ce09cc1298a83010a1a442f683fd0c7a10ac2789141218e2672440c5dd0042103c04283fd087610dc29791408bbb103c0418a7107fa018c1ec802b2012007450b440f8bba0fc420789a71dfa3d140968b350bda29c41fe863d00c60f6479f8725010200ac141801d20b1103e2ee86910bda059c1fe8063011a2cec00a80870c7a27cc52b8e7b1546103c26d81b68bbb1a442f68a7102ce0ff431e806307b217740468273002a008444090ad0b4a0fec5288c28910318f44f98a571cf6479a2eec6910bda059c1fe863d13061774440898d15460cec54345dd9306018c34883fd0c7a479c2ee8e510935260e34885ed07fa18f40428a7504a62a0c55f8e7b13052afe34885ed13dd2a0e34885ed02ce27bc4c64a75810a1a442f6816707fa18f446f892d12ea136419e898c94e308cc013808c94af18f4440924b1319285e94392a71e4127d655f8ac11b0117b634885ec935726ac66949c399a62afc4d5c71d13ea18b469045ed82ce17b42e983fd1356334c4408e7b157e270c33d871d13eb3ae43148ec8938739ec4b689dd05760cbc55b8949159126ae1fe855b02ce18f4583863d1b7226744c6ce6d1aba2b0438e497988ce4ab22f6c0630ba60ff431e808714d21776021816707fa334c73d82f11a3d059e5e28166836f419c54e4167a38a011411883fd00c63e5c135808d0bba06dc4408e7b02ce11b634889ee82cf39ec010863d07b22cec23690ad0242169468f83fb02ce294449641b78bba3e5c135808d00424714022823107fa18f403183d912f217b459d90ad0b4a0fec52888df125a25d419e84d9036d17b64bc91c507fa18f49518e831f2e0ff431e89790bba09ac046898311261bbc4c682b303da17b4278899d9f76276a4c6c9790bba0ff431e88df131a24b24c1c4f113b61364579489382aa224a4bcd1c50d2124be0aa88b38942352a0dbd1c5036d1fa6473892d09ae25d22eed1c50d2222cc1fe91c51f2e09ac2ee855b0c7a1fa43a748b380c60ff402291c51f2e09ac04685dd11663a0a3f4c3fd008a3e5c135808d00420fc47838567094212d425787e9256610ea0dbce6d1d0239fc2c181b6916718f44ed88b3004208c431e83d90d224a8c59d894908da42b400e812105a216947c483fb03da087c3bb8291067a295c59c813713e922ce31e86911d09177634888b2882f105c2ee48b39cf622042ad88b3125e25244ee832f159124be4978b3b165e0aec4ce492f925e0aec4f6832f162122ce4408e7b0cf645d43148ede89e32b846c68b0689830fc47a08441087613c44c1416f8296135c0b78f5f0981209e1c98b468fbf285450b84db13550c0e093830302211db671688b28d8712847a045c1a4ce05ba2a4ca9114e20ae4541449b93862bba237c1371a3d11b60138021002a428a207c085138d02ce1fe83e7081e126c07a876d1afe35e469885990b6a))))) (q (q (q (q (ReplayFast.packedGroup 6 0x7d41be81ed1f12462c1958237110a22244854885846e43844428889859200747074875a3461bbc0d7823504660ab40f689f1121a229c47a8f8923160cac44490e1123118be1ae821901ce14d445889f1046608d4386862f0f420af444a89ff20ae21d48d182ad0dde17fc06481af14ae23d244ac8b10c5e1e8415e8237046a383c1aa8dea8f4328e446e462f91620d743d08237046608d48d18f73055a1ba43178908911727c411982351ee6245a3d0c70d043227c411b82bd0f42412c82b88751202065448985030a022254595891a90eb13fc15e87b48f430dfc4e088b886bb272445889f1122a22ac51c891f0c0214ec11b8233046a0c448d182ad10ea21cc37786e9019207d40f681af06fa23e448383ab14ae24441e6918b06fe222c49082110e061e841648df306ba376a52bc3ab046e08cc11a82bd0e16085c7078deb1b5a0d5c183c359060a0c1c7e64a39846608d47b94a1798f60e72506c6530651243e488888709ae243a500c0cf182121ce4e488b113e2280443988749403272445889f108ce119448a49ffa13a412c439c46110e50e161c288b893f7223c1c188b8938308dc11a837506ee07d437489c093e3038c30b89c0939322c41198235055a271e0f68f4c938708dc11886b59c0e35ca259c521096506560ca86b48af3136c2bc49bf872a48b205bc705016d26ae2c58d4e8d6b08dc11a86b506f9268e3058c1c93371c2c822498388ce3bea4bac34704e525c6244863a91031c344404963819e118c814816c91771ba4369454f8dfe153a459c0352371227e37386d2892b0cfc1098bf287d30fa424a8fe4912704dc5524881a07a269242ac2151d45213e80a8b0e8fe70cf476c47ef807244aa3f5c21920511fa64cd880a8f4b350c5dd8e148edf1c2423086011036204464344e989020ffa106c20d02f206a21eed201235d0c8e334832280530bcc693401980320f74848401987ba00a400c814109690c3637f84e8806f00dc1864589806616247b0822a8eb7161c427472f8b3e27ea375c6e70da11b0e10c846714e51ade08383fe8d03087c8c545ed82920eac3ad91268bd31bbc15745cb8296135c86145bf867a28e22a4c21f07360f2229cc601148513de1648dda83b70e5c0ed8f1c89e707a48c544c98e1e1c8c03b44c18a4210e221bc52d086d11a6296843e88bb12342014459890610e2225cfd7216243aa215c0e308b9103e1a183ca87db0d0c334832503d63e2a1ecce7305e2346a1e0ce0719c60ba46aa43798a5a12da1adc2231f150c0e56781d715890896107850314f5069627986b6813322b444f82b9114902360d2808d07fa18ec0318c4d1c51023604c8c290132069404683fd00c6344c11186890dde08942d84099834a02640318a51058716c434442878a2a13da112c0d9211107962e585cd0df105be0b78c28834b06941fe801d0c7629a20dbc3930f4906960d2808d07fa48cc4de855b14ce29ac26d8e9317763adc3168ebe83573bbc1e641a58c3602640b78a77034a0d4430d89bf07fa22ec2a484d9067a39da0d2c08d07fa27cc1a79233034a18b47378bbb1abd06966ad8e6b245e39e20b7c72502cf0074704412f8ce60d6a04cc06301323fd404685a91f462cd411983fd07b204bc30681671e4611644d384c9098617c42fb857c825f018c04c808700823fd404683fd14d21c942ad8b3507ce2534533816708ce08643848f230872298427f8601019e4a1208fc2ed1d410476152910324d503e6883821d040a044405c8f00813304740428efd166a0204119808d07fa018c1ec8099003a416407c80a71faa10b40048fc30d564a6c1bc86cd095d03e60428b351dfa026400e808d023e018c2d48fa304660ff407c84588133047404c808d010a2cd408f8efd00c616a47d191df04660ff400e90590c7617f42b4816f1e4611644d38f45099219cc37c9021025d05be03183d9014e10a400484ae823b02640468085166a047c77e80630b523e8c8ef83fd023a12d425c801d20b2191c28a842908b23d1433986f9025f0dcc35b411d803a047437c867302ce116208ec6c9097102660468085166a018c2d48fa307fa026400e811d08b204bc0b3c429097104be0918ef6823b021408e8098823f172c2e89058823b1b0c77e4099810a2cd404080630b523e8c11983fd07b200ac00e9059250e029c22c8faf010a3bf47a08b3507b2018c040823300560c6c2d48d8301ae3e8c8ef83fd20b20a0c1818225043a026207cc5fb1de102667a0849107e20cac04c8bb714d1026604c8a6714c229745078461070634bc81081aa8133288456e8ad7159a11840bb902110aa2b6a046c3fd00c60f64538840f036e02640408167011a026404281b7081e0ff408e85a91f32360c07c85ed025d03e608e840f0b52018c7d180f9036e026406b83b506560ff431e83e700de12440938207044a276c580816f09422bca08ec1b70132035c0318a5105661bbc44988b6811b06dc04c80d7010a0ed42078063011a048c090811d023e069415985a11e65069604283b507fa16a45ca89a7063614e47d783ec811b06dc04c80d7010a02041da840f14e2018c1ec808d028216a46c19107043a3e8c1024167811a00ac2d48b95050e3e8c00e9059250e029c260845881f30ff407c409987fa026407cc1671385026634081b7081e0ff431e80630132) (ReplayFast.packedGroup 6 0xd8c0b088828fb7120420347cba1da2d3c8758c7323aa1f6c3ea872b0f9647c426b8f6c920b04d4482886f056e22fa482c023046208cc10f8395073622647c48975068221ca47fc27511311476252813d096101ae28e80bd083a10e2033c06b00cd23f6241818491f71bf419d86c1219a48e2251c6a90a3e20f425790510be6128c2be48f9814e176c14648f781c200aa307c49d2042145c30747fd82f240c43fe92ba91eb119c10c902a91e7119492944cb8996407c33582dc8e5f1a5c28088171012153a2ddc50f0aae07ac81045b99b2a1cba2aec5bb0aba16e22d0c5a112a103e619d8a1f234d006600c80f8916300645294009803200220c7c019031d22ae00c89b8914f00645b048a1803231d2445c019220d222600c8c708183006406048438032210a0c2c0190309221e00c927e81ab006406a488580323de243bc0191649219e00c911e8f4f006443347a180323e92352c0190d491d4e00c8f008e970064781402b803200aa2bec0190af91b761c490428d0f4a6c054462b8032020474c81108c0f04d41498237046615cc11a83210ea607cc373837c8a9708dc1198f2e87830dfc1e0451f8d5245f2289c21b18290d5e2bd835689ef1c344d244e78b16289a22cc21b0f4d10f63318688879302746754005800a308a1dec019052604d480443838df64bfa1c0c20f14f50dd628291f886b30cf43a5429986620a621abc66d0d0d00961988024860f1c042a54305872618aa14fc6ff16910a7610489f8842f0e044dd4207a06a4aaa0e5d2df0f65008e10b87a1040e072c1ba8135075a08dc11985330bf20a7c14e90f50a6e0604183886f019a086427b802301560d5c462860508c63f5c8a1873702863e543d183290c823ddc18288b486af085c79a837480470dd40e58533042e17e47c280230aee0d5c210847308810d5e10b83750bf2072c299848108790c1e1ba8217039617e47c28533004615dc5b180c308422d9a10bc2170396030c0e58217043a0dd4183851f21fd0c1e18382170396008c2bb84e708410c1e10b81cb06ea14cc22c421783960dd47d6820710ee1e8409a83ad046e08cc11a886f11ba22fc06686030576085c385905f1bca36ac5f087af06ae0d6438f8307102e050c50688b48647232c40a8139184a22d217fc0d90eed0a7e1ba81cb0bf23e14468429d8396489c46b420783960dd47d688bf07021e820e5c88f040e21bc0e5904106e9081e0e58fb3046e08d41ba8ffb11720a7445f820702f214dc09a82b7041603341d683230e3e079c14f87af0f0a1ea445a879b077a3ddc36e82ff0c810c8e11b8233064622d409c88cb029621f2191c14910f90a7614e81cb06ea23442fc8512853f04d415b80cd075a08dc119871f0f5e1e6c1de870706560c8c471429d853a177c09a88bf056e081c1ba81cb11ba180c830845f216d0a760e58375052f149c36b4207840e0a5c1c188be852f08dc11a83751ff6081c4fd88fe840f3ecc0e5c207046e08d41ba8ffb026a08cc14b88b9111e235c0bb820f039621dc6d58359053e0a7416488b5057222fc1e48898839708dc11a83751ff6072a15cc535026a0eb411b82330e1a415c3db87af03ce181c40b4297826a081c14b8237046a0dd47fd88b9111e235c00e8177041e14d427b886f220222fc15c897111b913de11b823506ea3fec45c8135075a08c411982b7113222fc1e48975116a13dc43e4207846e08d41ba8ffb026a0eb44429101079a0f2c437820710fa22e444788d7019a05dc29a889907920d1c45a84f789ee238a442c237046a0dd47fd8231117e27ec6f88d39004e005c175814111111e8611b823506ea3fec45c43858a0a449a1b2c6930d2e1a64941890486c71ebc7ca87b7075a033410b86410612079a1aec36306ba0d921bac7a1046e08d444388e9110a0e141c883750312223a442c135046608d44424889826a08cc11a8cf919e20a5467348878f4222fa442ce2f1b8a0a546fb4877826a08dc11982351be2382c14a8db0870b0e1445f46078ca6181a43ad1470aa1167611b82330b3921ce45a88e911c6075c45c47a1846e009c1188017201e05041e089c2879308dc1198341064207ac1e4462f843e43fa2cec34306450d7613e859c826b04d44e488d6826b22c411982351a8204d444c41cb91720e1c44741af83da3e2209ac1af04360d7445889f10396117c118823310de0af431790570f6e1cec46281351f3918be458837f13820e0445c41af86ba1c243179225110e072c22f88b123461bbc0d788f3065608d411982ad03f62724118834b04ea01bc1fe92f100f6243a317c35d0af615b42bb8573249e08d411988b1055a07b48d18f890656462c0e586ef035e07ec384845f046209d403783fd09a218bc8709163029623da317c1cb08be272447e891d25e10d763d088b0839722c41ae81cb062221cc4458463147221da0e5c8b103960c4443741cb916208dc119823523460ab437786e903ea06bc1be81cb1146222445041cb91620d74317887523461bbc0d7823504660ab40fd81ed1ee6221447d88f31f12462c195888311fa3e3c40487dd23fa0f9c0e5889589a223da0e5cf8f03962032442c8b106ba18bc11b91a30dd208d411982ad03ea0df4118888511fe489419582c91b66354444390e11cb216142cc85b71e324862442c23723461ba411a8233055a)) (q (ReplayFast.packedGroup 6 0x300a122cc3316f609141348bc717de098c1238b89182e03c430a4263a4c215fc2c68c37255e305a122cc3324c2421460b8c3725261efc38a84ca83ff24dc49a84d5127507e6008898883e30044131403186c630cc0fc824503e22f1c0ff86f1182e4a7c3e3872b006240044308f9680630cac276803116f507c619586f103fe092419381f10d1e48f224bc04324dd0d8e1b1849705e2164224bc363171a2eb401e8bb918664984225c67b22490d8e27281310a7e112c1768b8917f20d8c603444b826214fc24b8c2d16fe2e9402381c724dd00c6018807717b2112a276cc031736058c5bd44e585c62f0a271c0430281132e7a78bee897f160c5d144bd8a02284a24bc497074330cc1d08bc30e3a305a24bc1f909fe12e210dc051099103e610d84d50cae03e2225c053183510360a5885487ab19442be43a18b0a2f0a1cdc5f10bee15f21c2c5f30bf622221b2c041223904be0978b35203d0d8e0908f6a86bb132c0aa84cc82fb182c31d4001800205f2191c72d237d065638a921305fa0652184c4670f5508a60bc838482fb21bc0be8228857313648fa417d82fa04d2114c23103cf353c0cdcbbb1c7105f615d88dc8003268c00040979a922eec718401f843203f2007c5050ff90006000886f140e23142bd856d0aee15cc2318d84800304d4007801f012e21bc00080558432033415d87090a6a180c3f387dd0f0e1cf441b8fb1054603fc07e909b0c66014c01785c50b0217ac41588311e2e3c243948733237a484c03b91bf02ee3092000c00f012e21bc462801f043204d415d87090a6a180c82391fd02fa00045398a4309c6139415c4001826a0c24205840d07aa033415d822900023ea447a921f221e202401780550b02165c3fd85eb1eb220ac34d8093092e13b2000c1350612086415d850309c613940008fd703361ce440792e680030f5410c8135019a0aec38485350c06008c1bf83ad00022ecc97389630b02202401780551f2a1e8c40b829b06ba0a8a000c3e70e1214d409a8603075a08dc11980010c663c7c41f88370ca612f48f08f950286079c15140018b02165c733882b106220b43e487330e2a46fc2db800109aa0fba184c40d0432033415d87090c063ec422587851f2a204439d8837190e03fc84d8633005e160487942b987ce04d415d8603075a08dc11987810c6243f441f8653097a47840a181e786120ca444a419b843204d406682bb0e1214d430183ad1fae450c39b84bf1f2a205c15183090b7105f6437800f012e2314823801f026a0aec384860303361e1441f8fb1213618cc2c0817c833704d44628219019a0aec39d80fd01fe00bc38488110aa22e8429a83ad208e47f404882b9097e079c0cd850d24b6201215cc0cd0576180c15c88371f2a3ec415191d51e2a3db215cc2bb0c06426c31984131e2a46ca0bed1d51e363c3a04bc86f003e08640078709026a025c4c180cd0576180c318883f0e7603fc01788371f2a1f94011837f149e290c09a87cb1189025e04b81350a0e033415d88f500de08c411988fe812f04d415d8603019a1c24462817d20de04d415d80cd0c0608640be878505463ec42f085e30e1214d41188233012e1f9c39e80ff01fa01bc02982b904ea21b204bc13505760334301817d0f0a0a8c7d885e10bc61c2429a83ad0452411c8fe83d5012e016c19182b91fae487c39b85010d76205c3ec865d0cb616e2191c1350f0a3ec4823809707aa0aec0668603054616642f085e30e1214d41d6822911ea140435d91d50fb2206c3ea865510450ae63d4802306fe04d41d68229005e0a6c8df86990e5a206c049835c82fb178410c88110e761f948c880ff01fa00bc82380911e79007e46b801f0a4a223a00fc01f10dd05b626c8657067a3f3a00fc16d001e05f400f88d7216a22fa00fc20b026a0aec0cb802306fe0edc385879b0742231446b8527003d06568da85b682fb05f411b823511ae23a463d81e90a7905f635c816d832e008c1d2906511ad007e23f87b4801f21bc00f800f140e05b446b888f02fa008c1bf81350a0622fc15b904a82db281c46b800f003e223c0b6817d91720654468416d804622e41cb8f8711d1007e0078a07003e22644378135075a08dc1188233019a0adc44788c511ae22fc10581770a7625d4471887d0e0a3e3c0768322803f281c46b800f00460d4c1ce8899111e009c1188233002e25d4471814110fa04dc26d8cfc801f008c007839b11d2003c48288dd140e21bc46b802307360e540cb8237046208cc0be8901003e240c09c88f106ca05b432c890b12ea228a00fc01f0ae612ec1fd84e882db04d430286ff043214d41d6881710a6206c40487370f0e1f9486f816d1fae3e7401787ca82fb231434c86ff0a6a04d41d68237046208cc302817d10360ae4465813910e625d444c42b98af615b42bb85730cae19847b4859d116905f609a86050d321bfc10c8535019a0eb4408873b0fca437c0b68fd71f3a43b45a7802f00aa05f415c84bd10a61e1c3e542b99eda0fbc2cd86ae82fb024492d87d0801f2414503886f117e235c462813500460dfc386909920ae1edc39d8807005e1ebc7ca87e52096290430290ed169e43ac6398091001e138c3e5400f80aa0f54011837f20ae1ee43d7870d043214d409a80cd075a08a442984bd1eda1f443e6800f0fae47540be871f0572) (ReplayFast.packedGroup 6 0x11ae8ed846a8e3b006c38e440d89ae103215cc33f0571218e0e28ed480ab119c02a451d8a321472413d1a311611e9e18887a68fdb1c0c46b46b1841e3e4220dc6b10835064606d819087371fb41cd480188ca411a3f6c06900010c4618880008f9b0d9c2b4856710d60a3a3d4c08300fe0214000802a8edf092448645ed841217b22c9c0350b251d2e29b876e8e830eac6ed4093845e024a36dc67316a91b66481863a8c4f27cc48043658c4e29aa0dcc1c303720d92343c2f31a1d190e70987411a8518fe0098fb487230e44570463596a22c7a318ccfb1a8e0bac70645b38f5239f22a0c43b0842145422041198412046229fc32519221d4a247c8c304660c8206ac02b01aa1a1a246c49b03aa133c1fcc3f90c6904a60948204891302341ff447d8df619fa22ecaa10726285210bc217104d0b4e8ee827484fb1d2c267425d9b3e18da12dcc7d192901a685d84890c7a01a412d80850fda09e212dc63d0bbe29b412d8a6b00d2174c52f89bd0426123c169425b80d212344824069891201a205fc54109c901a605f8249088a01a4111825b04da09a4318901b0db20974084425b844602fc80d8249088a406412e853e80d302fc119827d04da3dfc08780690696096c23e845d0736157e980900a80d302fc12e826d021e09242228bb7068a14fc034427d817e2edc31d8b351002117205fc0bf0912101a068c90f0db62b8a05fc4890c7a17e405f80d1010a09f2169c38f0abd09f64de8a6b14da218c44c81b7120e283a068c63d06860d1491985f92006296431d860b14c2034400e85ff137a226c44c889714be19dc31e825d0c3629b48af838f0f5e3e5415190eb04f61f3431f82d30c8635147158a5d0b0a166413e85b2817f02142448f2b069902e605c80bf0055244e1d28e12872328b41c88b0a92231aa4272490f871e0e3451744d187661342247c4db091e299a47eca170749179e2c38aff0bcd087610e88fc921b111429f490b83e602a43a9490987661d4c015820502520ca2483c48903092416754868a8c9b160c8fb83de82ab055432645ab8afa19bc2d549038c1a2002480ccab1c4238547768da883e3090411f856503e114261fc802a85171764145412f8ce604bc2848b5486e30ecc0ad83711e8911f623e8f7e91ff160c2c08e368f531ea469148c389f60c923bcd24508710aae0208fb50ef1029605282aa8ef31de446148f1850a0d9c27d83288c9b128426644a9a51a12a432648e993d2234c59b48e38e061a1246bc7050df62da2352c6a51b85234631984b48c9312e425781231bb900260048b93024d04b60968f4486db0db4324488991121a22465c1e50bf92316504813714a9230e0208dd106c922fe2fd85f309f51cf611183af0202030405d80c30e7a081208cc1370231106620c8776821707bc100810a85130a2414580130ace3c1a45cc52d088120de79f84b68e7b1cf41d14631868209e2084c53f0c6101a6124844523ba099c0348837080604240818204916b17e431b48a389f6139244ec6e706d60c92169c39f05a60dda328c3c70ca1099611f82410022099244ac50724a1223e217907686bb3dbc1ae45418a8219bc2be488b8cb20cc476d4857808a215c78348859ca60bac68c47818f02366a441c575051d16ae1fb85aa90fb10bc25c46b3842a24c209ac293026a228216bc2d706fa1acc2be48739faa10fa03cc0f100f121be2968ff08ce3218425b44fb8ce219b42be41ff933207fa0c7c18f09f521b621884b890cf3a6c15748658ba215f22dcc0f1192d05762dc81bd036605721b6c36d040921861498135076a17cc2fd86330af9215646192ec90a71b2c272483f979a2b94602483789061b62418d23103a520b62c6925e84cb1594132482b84d23ee2411c26b1f2d201e0c682048fdb4704087459184ca222c3a9820488d702742c884dc87c3151c23587ed07c1164604e856d037601a42c8415d82ba0812286c8890a19201625d8f6c8ffb160c62b47e78b062ec23ebc58318dd044611181108fab0c4c8ee47d1824200aa3e6c4890bee22aa3e5c6bd1c5d0c061808d4e8f6b0bc46a747a985e2365a19ac89d066a30c23d0c5d11b751e6e05d802a8bd717ac16e45d78bae10823c3c2f319fd1e0669382eb1cbd1d061798cf68e7b063401546638d1a198c16e447d885a11f21bbd29506ed1cee7c78f7d172d106e24e841a83230a0c0c890d51e411cce034806504091ca623089368e3b017c03e805d0ad90dc61b882048df3010c32d46f58d560e5c3694651875e0c6c18c8651014a0812378c6670d1d1346339815b16aa263401580d503220812033c3fd09a100c601880668d5f00c488e436580620d922d0c0310b411a6e0188ca08cb700c4794411d806204720f2c03103c919460188740803300c400c464980621bd2323c03124c9026e018809a8c6700c43234631806233ca30ac0311a5118160188f628bd700c432445b98062455a2cec03122b916460188884824f00c4093457f8062219a2bbc031200915b60188efe8a7f00c47ef452780622192286c0310f4114260188f7489db00c479344e580621be2102c0310409061610e8184899700c40d88f288743151c28483de86c70e44697426388ce2a2a112c179044909162e48567048d00c60188263074100c6018824507410c9e4ed88c9158d098e8e280318062))) (q (q (ReplayFast.packedGroup 6 0xebc31f804d05563f448a04019809a0104043805d00c2020457a8009069a2f740268041010e3ee4155871d0c85002600480190162174c02680b10202041403e810700d2007404683b3008201bc57a8c2902de026482c862b250e097c2c8819902a6081408e818d1cf60ac2058c3b3025202ca00cc009016201f42e9804d0202041c1d9804100de006411980230c0e0dfc097839c803301340838af51f72350c08081050766010400c86f919ee03041798e1281830ecc0268101020a041c0208019073a02ec0608807005502c6004804d1f720ecc020808705560a0c38e8af50c85002644c804d07660d440948105079a0ecc0268351016204a4080810500fa041c02080190df201a47dc89bd0012283c2378a688013010408083b3020a02ac05d802b0ea6002409282910e7904a6131804c81630d441d9804d050601f40828101016202e627686f9038a008c05c40b1809a3ee4058804d06a20a0c080810500fa3ee41d98129024a0c02148c3b3117e079448b85fb0d960ca42d183d4850701341d982638c7e0aac807914082530134020879a824b0494094412f80d22cec00c88af115a21e445482b9114902ce0268041010e018402e80818e4a3cc42b1404d8102120c0598043009a04bc31f86d9114d082e4e28a9d1542285454b86fd0412243a0ccc371140502ce040848303320134097820b1f7e41ec0598bd11f12149c0f682b31a25082e0cc80810db20134046806f01663e5c1e7820b09361c4c3c0420b879e117c80f8af08347161487241998332367c8f186d9189a234447540b3816601320ccc081009a02341a6901f06a20cac22f806f20ca1822096c6251d810136040804d090618fa093c4b50d22478c093802b046202c611b8300809b020424180010db201341d780b109c6087c2bf81b3079902c605884b51ede2482088c2ff1c4902c604083fd203e1b6438988eb0ad24154180404d8222013448f83490d21015e3f78de2809b02041fe845f00de0d4457a8bdf17b638546558e171c460fbc1f180390016013402b80590f8e021c39a804319ee02d4058820b03321d72088c08107fa48cc23f81110cee04b4021808700be01ec69e8caf1c6600e47218e331c7626ac1ee412d90fa0202088c08108fe10bc212923307fa0d4457a8e1d1c3238546558e170ef602443de87c70f921cd40888ff51b52201424d41119c2a21ac6558e1f19ee067c05a40d59a8a2eec71340d3825a363a059c12f0e4902062448f97012e122405980810ab603541ff83f108a604443228914816702042ad80d281031224040869104c602cc0d180d90c3241a423d8081025e2bd470e8e2312021d3a131c48901aa48cc05981a30886039c040869115ea387470a886b08520f8470f41a38912068c0408690834702cc073808101aa2bd470e8e15195600e40d18e231f4e1f1c39a8e15195600e407380b123d202246f185db0a81068e65580392466350c2c58bab0f8e1f0c39a8803034647a46f141a3a48a10a426f8e1f0a8e0e8428586b9032e068c48940b3825e02cc141808107fe0fc4460869115ea126c70e40b381aa04bc14880b304c50a46214855504c50a0e046915b129d020648e82830102088c1d786192536150c03e82c307fd0a0e48e855b091224343da8081923a02042ad812f075e186494d82230a862a12040c081011a04bc141915b1a250a0e48e855b1219034e0978a8481030d3448e808107fe156c06a83f108a6126c0888e330c8a2912040c55b025e098c7d782230222034c1ff808100fa186407380d5166a0a0c90585650ae616948c9905500560b44148848c92433e5c180491d8692247c1a847b58c8a367c61f83ff0db2018c04380430e260c0216ac2d50651156648e84ae89833af45dd8d9685ff1ed467f41af835e115a06ac0d50ab2130206ac3ff0982035403186890dde0bfc2d8491f8cd21a2248ec12309c5245e429910081ab122406a412d97763ada06acf970982035452483ff025a3ebc0318081122e126a48dc1211479245e111828309a30d342e9428389a208dc09c412d86a2126c59d89f31c2a36a471088b110d6113206ac3ff00c208cc2608efd166a16a40408faf1e46482c1a889a7025a361c01580d505063cfa260c64509121302394c9390e5224ca322c0450c891306260891707fd246658f8c26922f025c097826307e2245669e8a48921f04dc1ba490d825e098a483c8b1132d228e1d988a28f1333440ce8d2485631e2415842b98e160ae2215d0351faa10aa435c03f10d5229e00e88a71a251c4e38988ea87df388c6558e1d1c2a388470b80390b0e0f942cb87bd0f920fbc23f84bb0935240e7118e1b1203188c71046458c8a021a42cc65902922162479c155163d0ac656f8b0713b60ac45794099862202622fec5690bf9235e3bb85b0918717cc444448d891a2a62458caf71c491706526894708c62952131c9530b82254c479826290d700e464742b18e0e0ae2130d1a900c2098406b82b08db300547f1464d933a2c1a097c481025d189e2cb864c8c1329ac4de8a6722ca298a097c63d00d218fc097901b229d04be795812e869f46fc05a80911bd104be09783ff0c3601a431e86d91ee60d3c31d860b000217dc4558063116e0d347c481eb09850d3e2b1834f0c4d04be36c8f730c7a17dc31d83ff0c161824031812f116d) (ReplayFast.packedGroup 6 0x6e00d81b508fe079c25c83bd095e02c458f90b906e20d047b7900f10a2138c23f845f07420d0400e840505a6170493586f505cd17068868f2086e33f442718278816302c41a08f6f06e100a631589de803710cc23f81b5000202cc1a581e7003a4b5c12982af0566174411d8029163e0ef4257901f1de217ec00d402980520dc424b850a8167049496b80b11de62c7c2ee80b285cf26cc173862b0c3235ca00dc3b50ade021c00d84c71b0e13941b98f3e803710943dd84ab003641ac93540c3818615f22a5c26f080d06d621781b507df446420341b5885e06d42ad84290a962c7c29680870ab60f2c1a0804d095a29e41f78b9901dd152e1d78a49016200a41b8801d068204842f5454395c6362458441b58a4214b4217854b069614bc2b785e9065613fc068840707fe020c717801d0a8606d22a5c52f2492020c17640d381de034a176c2ed24de3bca232c4030b5209d21fac3f50a9503be077817182e225a42328ae689f704bc587444f957225bc15d8b0882f713ec0bd436d8b820db423385c1089e0db231fc39314d918e61c38a5c87b7283c1ed8a6c8c572c2c56588c9160918668b883931451184e45082048c131ea4201413d827e04f4015460794360aec51545fd86b225aa0bdc17b064917a613684068bcb25a458082bd15b904be10a812e85530aa495a45318a6212e22eec2531675176e15d898485db176c1768d7305de338a2edce690b731a1c6b145a587fe101c0318ff28b3b3b7473e867b1dbd164e066874085e3164c71242ed85e20bb468a4477880a101c23b83fa8b2733fc1778e2e80533a840148d9a877f1b841df42b59f36402c15a44558f3a2d4a1f9c3f30c2611522c8c187015103867918b3501c1037606e88430eed003e248800e84ff136432b814b1812131208ac27f022a023c6564579802a483c2b8921489cf06f40d9857687bb0f742738d80862f0c5c1b584e48a97037422d41b59072239c46f892d0a9606d42bc458b87620b622b9c3bd0f51106601580dd0831150e413898d0a8511ee23d899083ff13540ff82bb0e9d021604280088adb12bc1de84aa8a9725fc4bd41678376059a26ac8e90a9613544f6454b91d2234c46d41f3837e07ca23dc47b131d0ef646784b8837f29240df8bbb0b7231420f9c1f312510ab61de82ac8a8f12342a38c791776314a169c34105a5151e0788c9919ae48bc66444d589aa136c4f24517875e244428b889e8a873e6c1594541897212bc0918fc0836b1d5c0da4539806a00f4620450d8016164a22bc23504ae0a9c28640e188ae11540708ab08a4f0d44285c25304e9137e3b991be89a31c8490942d58bd20b5225ed2e304e9126e1de8f20891b35345dd8e3485ab1e9c15681fb05aa0ef2242c3e723f9085e51d884b042d11ee2308467131511be2328b4a88bb1ca44fe84651411114e301881a87ab1fb437f870916d5037606e88f685cf0b9c1ea444f88c2250a1f7c8331d390f6e1c983da85e70bcc68d41a58d92192c0d243e19d5a4bdc6e643298ea60ca21eec4e70b0a3b2a1edcd7307ab2eec74a43c99b362eec76143a187423a92173c2e707832eec72a404d896a3dbc02643a19b420b9c73043719d42397c1738d9a86db17044a2846514950d9637386ef0de602fa198ce8f177635b218ccb23067a27820e1c1c3065e0cf456442ff83923fc216bc67b19b10b0e13b810485731c146a987050cf90ac663680f119750aae95a836c852338a42424283803a18e2131c9ad0666287212fc25f1255098637f87e90a9d097e90689608467299c4408a5e841728a449f8463144507ce4ac8955060a24f20e1c9cd066227720dfcc7701e2331a0dcc78f14cd06d64a5899512810666495896d12d20d844ae418d807248a20bdc1fb121505be355839c82cf04f40d88031005504be10c820f124d04ae28384bc8253161c2f28fa681cb113c07241278d9a1552082cee90209047640e811c816302c4741411d823a1012092cef51c5d047e25a84b90a2a3e8208ec4e50b4219d2082c9bd0d223a5c741869106c904068fe80cf206d030e0f58fee818313fc37a40bb8c06290a05cc9bd065e296a059cf6f095d02c608f8d9a8137465c7b78bc08133117410540878aea17f203ec043037e06d4357406188c214e202ecd8105ce3952026c3c10d6901061f983da80331ca42338e8c80130024046805d0d6e0132004c04d00ba041c1ff807d0012041400c83af00c204040208d9f0d12049c0bd85b0810301a40b38c2880c3040408280b880bf063416b401980321a440044019801201740268101020a01f400c8041069219a406180bb121208d411b80230a960e741d281f318f5017602e863f009a45041d7821f05560f3202ec04d0c7e450402e81c3037612e202ec04d0082021c02e800900be18fc8a08061235a15b40dc84b880c30134020808700be017431f91410b3a0d240268041010e017400c863f2282002402f83b30cd20ca42b681b9106d0066004804d00820184043810707fe0404082810700c246a40208efd166a006418c815320f618aa00ccb350466026c102802b031a04ac2ee400980320024268801900d202040268101020a041c004834d1f7205bc614801d2352098431581251de605bc1e48526810300241a68af5009a3ee400c8bdd0202041406186f902210066004834d0032)) (q (ReplayFast.packedGroup 6 0x171414044b1870a1a3213ec13f0961026e1ca809a825704ac50a8aa1151e127413e412b8256141c2818a95093a2a6a095ca111432127409544c188122002251cf41099e128c8ee44bd8a1e12742dd85570dce4bd2152c2a508d5107620e88491d9d12a65a7884121d5125e38284968207196c081840689431764146449f893e322c3c4449f9a2232fc0cf8e9e892f1c24583402594522764581802515890de6255837882d31b2c0b4447b8ee22b7a1bac1a706e911663e58e4c883b165c2cf8dd88827160472543fb8b3209421fbc51f0bae1b3a1f0c81f0b6d0f7e3b68a8887bb3fdc47143d58122104a1e4ce651b4e0bac69643c78c72283a0b7c6cf02de1b5a1cdca6f1d961604766412d825a3afa1bbc515083a10fa1bacacd070e2882059d17301650d7622c8528825f11640978211131d0a46536850714cd09f62828507152d06fe24080310c7904be22c852913ed049e37f855281332994533850114d90106097925480630104626827d01860264020803107fe049c1f880ef1c8100c6018801b04de02645548041097609b41fe8e3907be1ef43e48e3d1eda36ba04cc01d04fa0104018801b010609b404c834725ae24bc41340998062006c13e80c3008209bc04c83ff024e0fc407784c0813300c400d804104da020c13e81bf02720d2c4478098837f007448d882725ae0d040df40998062006c13e80c300de09b413783dd008212ec041807f0656000422f83fd085e407c0aa84b9095e0d2c01584e31b82127404481971f5a0a441ae8ec701320aec1f0435d97760f7c3e3873521ba327a148cb01160e276c563899d0e0a4bc213ec0010036010424083ff07ee18ec2fb839b093e22f425788870a5e125a10bc021094209f20ffd01f06b901061ba8031003601fc00081ff042e10f43448bbf07fe20f42d885fb0a5a01041e342178062006c03f837503fe085c0fb80011e6e030c36586cd08f63eb409e834b076616848ac83fa842f0dd41ff41ff86ea00c400d808300fe09b400081ff068e0ffc0fb856f07f6294496b8d9f177e106401083bd1236453c297929706ee085c71741ff86ea00c400d807f03fe0ffc1488127018507fe018801b04da0dd41ff807f07aa15bc1fd8a5104de0aac0ff83c887ab00c400d807f06ea07dc1ff437586ea132c1ea447b8ab23cda1eac481085e10942b7837509522efc1e343758062006c137847f163e0f2200dc01b080d049e093855b204a0e921a7c01d1bda4b5a0f2c1e512d906fe48d851a80bb017474a41698be602fa08ec01d25ae0ed4272401b806206fc00d84050d12199c332800102d2047413a41698b1a230a08ecf670f75006e08e87db037e10bc018800100360d2c36584b9246217cc2fd8471114611ec2858168823b1f6c0df842f006200047d690b500361b2c08e84af0a820aac24f85f30bf611ea155cb1f149104760df80310fb6006c3658fad085e0d041d7801d10a612e40fc84af0c660474263840483cb248c58341bf8fb61094217856f010e0f542198425085e06fc29b803104ea092422280310fb614dc1ba84b91552006c1a583a5037a0c6c28589b1032e07941558cb11c7200e41f287c70e6a0d3a1bac7db006212f496b430386062c0a0dfc87d0b1610bc238843308fe117c25787db00620d04098834701860dfc1d78275080a092480584c72172232c0f383af003a00a427684e5037e151c7db864d167e1bf44d99171042228a41ba8af88b1710bc29bd231097111ee2be876f04e911be23d871708ce11ba156c6df055914a610c86b28a37162c2f544ed92ba25b449592ed12d112a62408086806307cc01884a90d12199c265c43d000210bc11d856c8953120421784250ade021c01883d5977e31341e3c3bd097215b484184e303f228fa0f9c009080d00c600480308133259c4b4850112dd00c6203835109520ebc0008009069a21f40188fad0d9607e420285a10be617ec7788a3e806312a443e8481085e223c1a68009078e42141d7845f000215bc202842508e2026459f81b300620fec0ad86130db502666e0813106fe0cac1d1906b03e61f7c04c83d5044a29920f9c00903e512a624080c289471bbc79043358c5a0cd2200c25704e50ab637d86be83ef38a431d405f83ee0ab2013c02700bd0fd605e907487d30e5487441a58b9a06921eac54507a90f6e1d78910855317541544237846e1f4211ac23510c90f5e000806911b90f361eb83e8874315a425443718a6e1cba173c23511e10ab60f484ca8477146c25141b589b214a20c3c38f11f5034e01a87fc8187034c1d7801b0012492400084af077a061c2f985fb113e22ec48883cd0c66030c25541878036002492484b9246a061c1ed40d38036034a0c3c01b201e034e0048351020902ce5828af90a0a28a204bc47105cd006e0da801b012e1502058c49f0b55025e00d81b5238220c200dc097036a192404b801b036a000405883af016502c605e800101620d2c1d980b3817a031425c83bd02ce1822058c00109720ef409e87a9080201b413840978036025c0da8407014f156425c4097836a006c11d81d3012e0ebc10f81d109da061c0584097836a006c86380b3003617a40da81d31df208ec8638439077a04fc04b80a70161025e06982ad163e193496b906902e2025a069ca4901a6294496b42e787ea1062058c7a9080d) (ReplayFast.packedGroup 6 0x34b41608cfe8037346c00d8bbb19c5006e8e082c5049a404c00d42c59a5609346238cff1a360b1464680f10783160c1e042c59a3609346238d2b0b0633fc68792930f8e1efc3c887150866348c31680f7058a157419f89b485830b0469543c18a1a481a160c0d31a3509367cb8cff003a09ac676824d19ea0abc14a82c110ae2ad2160cd2b0c5a1894691887d1a590936695826b19da16641378d0f19fe215c88c8d2d0b0218946c889db104220a44128f090f2220bc7a98d1d11f20a4c126833305810b8e171800686ab1bdc31d432188b2391a0abc15706410cd605e802a82cf044c023816708090b861708be31f810b8605e81bb038a06c40e380010226011c87d81670afe10120cac7bd0f7e3c240ca41ef838e1b5a069c03501a5044e1e08113076a0ebc1aa411385c208040f78487010a044a170c2e1078207f437983b5075e2fac2568c27099e46ac3a642e1982602ac17083c1076a0ebc19a8355a5ae2faa19acdcf236e02ac5b684450492039c19a8355065646b465e84ca86ab2fac609844506aa2fd45f88bc915ca478c1378b7086ab304c37686d30b6a0d5435e9231186916d62228bcd180a2fec57291e304de2dca1aacbd7088a0ec41da829506aa2c5a19acc13078211145f391b717a60a5407383b3075e30ac5c78b750012041c1378c21180246b419a43c18dee4732167c69d059e44d2154c0d70ab101e605082a8800f001c1e08d54800f395403c8cb323823ee47328a6f1cc616dc631826b1c2236d431285991dc616d441088251e2e3c2441780070d5a3d4c14985ba8b6f395403c8cb3238239942e38e6280f3395401c85b71c9e398c2e68c630b864a4c68087c702c61cac03c8e108b9b398c72a80391f2e44641358e111cca36d43128ee28b87395491885c31cc91706495832f12b916de2e685c1210a16dc00d45cd9caa399473191c518c6171e01a85c39c22034e312858101a6158490145c1810a00c22ddce5711f237d205ac08f0efa1cc441791bd016a0e2c5be45b784de45e22d8c5c50b863812040c0810ac5167e71787871a9d0c6618c833b067227b22c8d04d1f6114262388440842f3e3c26d86a283ab075410b850885e71c1c33f41cd85e63a52052d1ef014a073202bce231956015c70a457384b61e9226fc2730011127e7df86ce855333ac15484e4892b1e4c5cb42ab88e6444a053c483006210bc155858d014e0b32155c48300621634166842f001211fc2fd85f7084a10cc80683fd0ae615942c6807f05561a4401080db09290aae34892d704e6099c80f82aa892b1ea4061923f0b2111262b48565173d0b3613c81048537074c24f80fe84c71b5c67586ce837f01a40df40ff81fe26b20a6c24914a103fe07f8a0f059a28b413183450cd20a6c89f814c85370b345168263140e28a42248a2b053624fc233817d09ae2f445128a21226e0af406891732095098e5038a29089228ac14d893f08ce05f450e849514420af4131885f0b62220224aca0f059a28b45038a29089228ac14d893f08ce085407f83470de2289426b92e7101a1e740a6918b03da0acc124832f231d05365038a29042a1124515829b127e119c973880f10761ce44048f95102a0b340be8a2f0dfe22444468a1b0c0e180c0a68bb2859b281c514844914560a6c49f8467141e3e3c40a87b9092a28842cf82cd06c22872166ca071452283c2248a2b053624fc2338f8f102a1ee424a8a21101e1ce44048f9509b6085417e89491436181c16686031f6219040668bb300e6484c26f80fc8b63135c27f91730e322892224c0ff2195069e1f38b7882fb283c5038a2902fa136c26b8a2d189a28920beca071452069c510844902fa171c0348aec8893069c5108a07145203fc2d88a2d0b3e112445a83610ba6287449f89490c0d16c60d38a2109d70d1c348444981fe069c5108a07145222d45158f8f101e1ce44048f950b3e1ae410a83610ba6287449f833d1292286c1668fb1017601cc62d8e14834f13ac2248a2d0672281c514870d09ee2e7440685b1144a069c14c8a1c834f03fc3398605034d16c627b880d0e1a195c3f944498672313451284eb089228742d0c669068a1a2a275cf3902f911265038a290e1a13dc5ce840d077720343ce84ea859b286c303902282fb24fc503817d1451082e004810481ff26b450380fe829b053484d40ff81fe367c51640ff9452007426d80ff1456182c306820b1446168450d40ff853624fc23383bb01fd0a6e79c8a0e81ff26b41088a230c2e286c066860b145600742ff8891111a14d426d8f8f14862ecc404880f0b5a3e5439c8fb10c82007c07f808f0b8a00bc02980b505361cb4784870f01260944166874087770eec26d89ac8777007410c85b11f3a033c2ff83bb10121f7484384488b631ce44078f8f1359082e034860b041516ae0429178829b160423382150a6a0eb406686411f62007c07f80530b321714017808f0b6e2084784870f012644ec0a687588b4301a449f87050e760eec8598a21101201bc7ca8a0f18e6167c882417d88ce28ac034820b08be05f22cfc341135a232450e458b89223d02087c009021d040e0049013220200242768223075e071408145598012044a2a3c5470e124c122a3ca9d0e062a7a294c4db042a213c0b544ed808e010c80942d985b20b6c010888289970ebc1d989f28503)))) (q (q (q (ReplayFast.packedGroup 6 0x5344ae42d580d200042398418858325b44ae814d12d107f618b8f3e806700cc438409d813a45020f7c997067611ba0e9cad915ba2b844b0830915bd06567828ba0800b00142bf4081800a02020bdc005058101d6002807482d300142f6415d800a3092075c00501d5054e0028b648163001440c40a5800a1c7a02bc0050eb100de0028816802b14cc02b85f9006e029402b8153066a00dc27380a51f5a4b5c00a830080af005401b80a509ce3eb436b91eb073218dc96b80571e7e0c0202bc037096d005605280b109ce3eb400a805723d6127c31b92d702d1015e052801501620cdc02b86cb222e446400881fd04ce09da02bc0370b1a091c0e94015806e029402b801502a73f641cc915503a5005601b80570b1a02c48e0911724fa00542708f3f1e8a0c94247866d0b9e057202bc03701621b5c7f8839900ae091c2b48049066a3d14192853f02a6027c25b815d967a12aa02bd27d106e0c9201bc0a50162139c7d68197032a4b5c01b86d7093e07bc1cc815d0512096c02b415d9f5a00dc27380b1093e02940ca92d70ae5042611b853e806f057491880a505fe434408480b1066e139c00083f5027a00dc13c415d832a02c427382d482130bfc2fd85f3014a43442738fad032a4b5c0588337000204fc918815d1c8210cc212827321221a4479f80c302f606cc0de86cb02110576273852b01dd029629980b1066e05748f5861111760bfc183913d0d06094c052923104e50c1e058815d20f60574058801d1f5a05a64f78e2482bb14cc0b4815d060e2d64367430782d217e40ae42ff8d562ed20b4c53301620cdc89f82531fe2227c1cc886682bb057417f83990a62071429984e7000210fc7ea88a11e41057617f83990a660cdc43382570ce20cdc17f839910ce095427380010bf605a4450815c85ff02c429984e70dae0b5644f868d018506562fc83690c6d02c60588f3681cb16640ca40b1860e0bfc344830716b606cc0de83990a6647ac17f81ef066e139c0008fad0a560d2c21f84411faa03942c786370146010c136803705aa04f425792d707fa0ddc20f80b1149218d42b640e58696012c8738f250ad212bc92e813906520ddc91b40a38146112413a40a3a5c226c410280a301c90bfe17f86ea866f082c27380310a622d6c0e491eb066e3eb41a48351177e185219bcb5b0a6207247f88fad066e1a3457a43379f5a139c29881ef0732072419b819723d635ac1b287a50ac610fc81a80db07ed0d96790856300ad0cde0e48872866b3cfc270430789ce00c2141c4e700020cd20f7c1c503dd05f620d8364829b24ac26d821502920cdc0a6817d101a2c3c27f828312de3eb407f813702d61d0c3cc86f525862d4a141cb0f09fe0bf4358850101fe259c04d81d712bd05f638284db053105364b0817d12de1c1426d82990f6620345cb84f708be05342fc828282fb196426d8306808325744958677003a15140cc845f0a76117c32c892b066e05f44b7845f1256136c7c48e5d043e25ac07f862d0a0e01020bec54902fa39742fe453b8c7605362a2896b25ae03bc0a688548a6b1f4c8e94005800a14ec29a847f08e22b9a243c4870c8115fe1658695195115ee1f390a08aef31945dd8c488abb06241ca81ce8a4f124451b450d8bea17bc44444e7810a120c5ae44e59ac6006c1758006894304dc00d4037806e139a0b4c03702d10c5e01b831680fb00dc03e448b806e232a229c03710a502fe01b80be82bb00dc0ae4109806e0422224c0370e65111601b86f887c300dc34d43b5806e191a1d9c0370c650ec601b8576875f00dc2724205806e08121bdc58d006209e2174c2e900350d8e10492e486ab136497b42c58a0e0d8a121c6672041080681686c083fb1dbc13b411d91fe481a089c2690892090a085c5bd0b91041e2cb844a811b16ac0184081875a114a033c2bb019a007a01bcbeb0dee30bc01b80ab02262e4c03391c10c6e0ec42228c130dda0ecc37983af023a039c1a5867707c22dda033c0370dda1bdc37983af00ce047431b843306a9019e0348037236e30bc2228249076a0ebc04081fd04ee2f2c083829517fe18b455a40378216080404283b5006e472437b8637075e4b5a01bc03700ce111412483b5075e0cac1398080806f00dc0858bca806f019c2228249052a042c139820117022e9c046803700b62ff2085c6ed0de60ebc29386f700d20b12033c10b0402021403341fd875e0ecc28640678aba042c10081fd0de60d5424580670d1e2462100c44504920b0a085cc2f18260ec4085820116de034c0188bd48403111414a837b04010ec613791e28403304c2228249076a0ebc1008081170609bc5b980f109410dee1d883b5075e0dea293c527023915761d786f30dda0472293c085021514368d689ee84031bb41d886f704021bcc1d791c50f620e74660863702390f8602980350b0616641f044cb803a18da25fd02712ad01d694987c70e561ef4784859900a6485c90984bf2336164c03a44a1907e1112230c4611f1d121e96f87828547180c15143a18aea0e8203cc20100f111662c38f5280bf07d402f43eb894221721aec3970da904be097854506b90f361f583cc85a70b4c13c4457876a115a1d0c57b07410dc637f8370858b00c431b42c187561bec32c86e4849b149c1a5401b9a56346c00d8c47049a48bc671401b8036) (ReplayFast.packedGroup 6 0x69c026807b057a2e743ff8d2f09ae1edc27f807915e620442a1919120f22bec0c080fe80f716ac001809109e202841a280a3025e17941958adf00f6313456c407b8e12052433084d70b96421c6b3404d834e16ac001809109e202841a280a3025e1794195837f01f22b7c38480790a86034456a8191009a2b6426b840d0776049a026c003003a013403d84f504860f9c56b8adb019e18044c0404d868a0c440fd8159056604f4134804c81f316ac1c780f8834f16ac4b081a7071a0e3c07f80150a85069e2d58961014217941958311173a34bc26b84ff12ca01e42a182c50a0203fc4b381818316127413e8286812316ac04880f980f2150a051c10f12b9024633b85ab0656024405140db88be2ebc07740918b56000c00e834b069e094c6c3867301b60abc1d785d90121028e33b85e5014603e44b282bd15e5028e4b0821903a5028662a89da80f300740d382af056602840fd81ed03ea294403c85ab000600c40d58345030222e4234852d1faa49147969137094a2c7c41387a90146012c11e82e70535060600a8181000506ae00e81a7055e00542d58003030201e42d5801d034e0abc0188a51062211a4922823b0695069e2d5803100f2000c00e826904da094c12b801506961a243758667073a069c142858f08ad069e81a82b50809060e7b284b880f30c44001808d00f2095c134858f0d4901e600e808d03560abc159886f00f10606185809d04e905ae4b6892b12d625a41ac895c82a714b424f414f810a101a09cc7070e062b7a087cabd057a2b1a085c13702921964164921d06c5040e268929281f72ef4891814e81e70bbc00d401980321172076c1b3037a081206cc03f0a7100ee01e803b08a1035e4ed892b13962ecc4ec40b9875e0dac1da40b78c1a432a048c373051d016667b80591912340c04880b9188603c41e08d0a8123340c686858700b2322401c83e50f7e1f0438a882f1a16189464140599a06035c686809100b2310a048c0b70122342206bc0b70866342205bcd03016e342c3168cf6816f036462180b71a1a33dc0018bbb19ba09ac06b8d0a81b302dc02c8d0c816f036464491c1016d036668580ed0172036468640ed988603cc1e040d981b2310c0698cf681b3177c042845f19ee18f461d40d79a06188c672859901ae1f5c64440d799ca1664681862319ee3d3c627882505260a544178cef0216470a05ccd03223202de5dd8cdc8123342c1fe8d050b2e340c6868091191233dc3128f4f104a20bc22c84271a0d0246685859707c61efc38a8f4f19ed016667b80d31a15015e10f855c800707cc00189bd00ae01645338227079e3ecc7c5832b06fe296c0a48091167e0e5c07f8a6d041204dc0b587450ea208a4532850f0aad024602c8a670a4a07cc02c832514cd016602b81f300060ca430d801d00b2296c1ad8f8b07da103c30a8d13129a07b410f82c706fe0dac790846701fe297413d835e80b3015c0f98003137a007417e80b90122298c33383af00b22cfc35580b680b30bf44de80b900b2299410a83290e12015c52e80d7002a03fc1e381370a06303206bca650a8a29b404c91810db9024600e832903e6015c4de821502921984048879f05fa02e43a4830f14ba0b1c59f81db016d01660f98003137a085402b80090652007402c8a6302960414195834314b61984048879f0e920c3c52e82c7167e2f041cb80b781fe0c1453640918e12151430d88110fee2e842a984c5129a117c0d38a8480b33134001405783e6015c8328a6680af000c00e85451a7a199c5df83ae80070cb45358a670006136c4de40038652186c05b8d1303e600740018a5d00b229b4355805680b3000c52e832d14ce29ac0f98e9703062cfc07f405783b60e5c1d781ab07960c7c1a64003865202dc4a6832d14ce29ac44c81f3003a0ea406b86930dc21a7434c86a10d3e29b4532801507b603fc0bb905102fa298c00185df0a3d000e5328ba1101e1ce440487dd102a119c10c889711361c0c65285af0b5a21dc3b08a610e46033c83f91fd00ae03b43ec80590006024403b80fa81af035c1d48329016e25341968a6717422024233821914d61c0c01b861f0571035e06c8329016e25341968a67174220243d1861b14d6344c00e86df0cae19645318a5b20c6035c0c0913714c903661a983c7071204e206bc3290c3602dc535865914b61b7c329894d065a299c5d0880b106a2034423880904321c0c0f9801d01ae005453683890d82054c948832b05e9035e1a9880b0ea203fc1e3897914da0f6c4de889314c902de10580b7220207ca05bc01d03e6035c05b8b3504920ca44de832d0c3629ac533810310aa296c18981f109062de45429272816f0ca400e81f301ae26f4196861b0a8e29ac52c81f3044602dc06c84790ab102de53383290c362984542846110121f745a783e709062034423821509b60dfc19580090652186c00e810f0a9a02ac05b9291101620d43a8880d108e1d1c4be838301fe04e600a8a6c816f0cac4cf80b70d0a298c52d8653027207f426940d79c12416406b865106990cb683281f2865329a400e90ca864b3ecc85a83a283e707cc241872509021c9431e80310912041212ec50d04b90c5e18b832b201a096a18bc32b09022412100c1270dfe080212cc32d1399055e12c81568613082419e92fc860f12bc1d9856c85ff)) (q (ReplayFast.packedGroup 6 0x3bc55a8877019a2bec549850302f205a4563405fa1522c0407f813715be0ce40d181b109fe140c57d86a901a6127458384f92436006c21181e903ea017c20a844508be0434077407b9722276c03d8adf0672071a03dc07b0136403407f407b813603fc2a2800307ae0cac0e38adf0d020d0458380f708be061403d409b813616ac4b5409b93b6151404d864d09ae3134579409b81ce141c2818b0915f6026c56f81cf038d026e073850315f6141c58486a9000600741eb80eb068e026c0a940eb81ce140c57d83d70a0e2c2400e83db0d5241440be8af3029604dc0e984ff160e0cf407586f515a1074e073850315f6141c584801d06fe076c28b8ade81cf000c0ea837f03b62b7c07381d30795039e0ea81db15be039c0cb8003160e125c27d880d03be0d0414c8ac683bf0dfc1e541dd867a2c1a0edc3b9038d0756073800303aa05240a58ac715e6076c3278bd125ad076e0ea81dd01ce065c58384fb10161d4489341d581ce065c0ea8b0709f620343a3830883ab000c34881d386560d1c0d88ade839f00741eb86a906762c1c04d851e838f15140d883b7038e03fc2818afb039e00942838b0907ae08ec74185450c99073e1db81cb8b564b5a0e3c0151612140457d854507ae087496b802513b606fc5838e831f7e135c9418af2837f15144ce8e82836306c40df8af309ae276a0dfc1bf0a8a217c22f85ab222603ba0dfc0031e7206fa0d8cc59036234d20dfc545076e4b5c06d8d2f034606ee1c781b9802a2c220d8cc59002a068a0b3c1a315bd058607780df81be365a0a8c58d0915053e10f818b0c5e008c0e740fd8a2a2fb207cc641214a0a82064c515019103861bf9100819314b453280ff14ce083c27f8a6d029e032483e87fb101234f42a740c981fe29b40648a67081203e422f8467037229a407081bf00120b0a07cc4090192299c37f820f000613fc2a8880f0e7203e407e9149019a29848cf8a5881f313fc533820f0dfe154440487fb146e203c41d87dd081203240a78a63112e000c05580af015a0544240847114d229848fe8c6b0816178c07c415189fe299c10786ff0aa2202c41a843b0bbe0e4c36240c9829e298c533820f000613fc4a689bd0192135c52d854f102a1ee486b8a5f090605820a7ca6709fe05440b3814f1299059e0b380cd019e296460c8a6082cf299c0b390791f5206e41558a6882cf05e4533820f101220543fd8a3709223d0452d815d1379054627f84710006083c37f845f0aa220243fd8a370922203c41d87dd02f21a5c2778897113629842058c7f1e82120452d8a69075647f43a58c6b221e166c32e86590bc64792064c1510cc212ec1d5869714ce083c0348a691a7a1d2c2a78371061a298440685ff019211d43fa857b08b50586533806914d226f40b08a59075a180c0b38bd114d5059e10a84db053a0dc440486570cb21fec5318a5b0b1628da011c0bd02ce07140dd81b10892008a0b3c0bd02ce06c40dd83b1038a008e011813c837b075458f4167837a0b8413a80bd001207140118166837b07140e381b1233906ce1748e2e835700ac12a8826834f470481341a3871a03fa0c0c34101ed02862d580a082ff0e4c114416f8c160b52033c46700cd03ce07985b8807f19ac1d04033807e00ca0b0c2230551017e023805e829b07cc119413f8946133205cc51b063e02e207dc01b000e0b9427240f989260f32069c6670c1d02de1cf8015073901362c180fa809738941718d4e80632efc6e14017808645e40a680430096000c13c8017049a06fc96b40178086000c025827504f204fc0a6801d008e00b400b80130cee0d1405b8031087a097434492d70b4e013407c8523216e098c05382348063000c13a824904f20cac07f80d1074a00c45dd8161056224aa018c00304f235bc6258d6501a600c46b8416197760ac46368e9112c225744b7816103464aec2ca81ca816f000c021804b04f20d1413a8249065604fc07f814d002e04c405b816f01a20e94198416f84ba1a24051865306c6052495e4159809a4b5a05bc0a1016e15aa0a6c0030096010c13c84ed029a00c4265414d829a4194012414da0ca000c1a0834709da012c0218011025e117c232817e825f079407b92f905fe0aec4e5812791922a9a07ccf2103da14f206fc2e31cf902c620a856c81370e141d7409182de0e9203cc5ab09e10096001804d06820d1c1958079012200a40128b0313ba026c07f92ad1f0e0c145698afd094e2c7a04dc003068e0d04564801d01be14bc04d8ad305920f84003409b86220e540c8813d00ad009607b8029004a273456284db042a085c0db8edb0c4a03fc36f820104c20e2427f85011576026c5614025805203dc37e85ab05260eac32c80f912d20c0c4ec81270fc200943cc884508fa3f3c30f8b1f01621a5c2538af8804b276418185ab12d20a4c8bb8249167e29440128ae709b24bdc8fe41278292084432c87470f2e1e74423917708fa16642d78b3f01fe04dc1c9885b05f601cc03881e081f3053410c87ab0cb20eac37e81d71192273c4ea80f9101a2024423847d0c4a187c14f803701fe1a4c34b81de81f315448c8907909fe275c04d80fe81ef2c041938b06812316ac0778a5108be17a4001407b960225ac4ed8ac701ee2162026c5ab0006013422f80ef0bd22942026c5ab014204bc2f2832b0622) (ReplayFast.packedGroup 6 0x27c1858089097210c47208515079e392c1cd8e4d0036188c71c8c5f17d237bc2d883d1253e00d40b1822f02521ef43df88b300a21c5402788c5136e28146b4830c807f02f411885ab00923ee413b8dd103821124015900d046216ac0248fb9021209dc6e880b708da094c3a982d1048a00fc1be410f84ee046480692d70142094c197810f04bd046600e807b01560e940638f4b01fe0f3c94392f9089e099c2838bd103ca0cf408c4109848e15a42b28fb9238216ac0248015018e056c00a8f4b04ee10c48f58ff1250e099c04881090931056e2d58015013e470421b41478c463b8a05cd06b07d60a2c4d0408395d6136c4e94069890201a2028c051022e1c3a035c001031e420c7a54069804218f2008c2690021018e09281110096048405c403f913a0e7a010c02109020fba010c4811d5217c42fb806900020234274814702b609e4139808300c616a42be803f06ae00840b7855e807f17c42fb8069000216a42be91dd0c1a01ac2d482a5250e00fc103406b804e02340348691140e058418b8e830c1a12040348001037a2c7c010806b055614bc3bc849a82c3000404689ef1d0621440de415b828e120403485a4828f023410585f10bee01a400084e9011a09cc2d4857d004e1a440a3825b1d05051e50388bd163d05160a281470e350556218906a82a73e3c4058835101a211c19e84db07120e0c312821682a3278409b8a308297061c1c783be82731c2c09c8ae0827f023434841199396487c4954029868e0d040144113900241b47d4410d9cf6240a085c0cd057623d2042c0851626176c0428b428153000c1a380a88083003c97c81e50082119c15d89cb06c22a9a084c0150ba62f8c64041078d52064a07bc2f317522e2a07ac99706da006409b833d00b1027e04f87f0807700ec66f40eb988a0bac63040e7843221d2070c3470de1037617f896c81b70dd435580d08153000c012807b01fe0d0497c816b08ce04ba013c08d1f1202a410580db043e138c01383bc8153082c06d80a90971036e203842f097236940d040a980123e240f68f890a5a10bc2ad842901ba01fc0f583cb01c2039c31d856f0106009c1ff87630152131c25a40a983d607a42d58001085210d421783af099e069406d836f0151039e2d58001085e00741ff88b7008617dc26188aa81c310bc214852d004e268c3bb86ef003a054408840dd80123e2403f81ed07fe1a3c83d88d6804f0234297852d095a10bc21485ab0416492403f802707fe03740fb856f241503762ad8f412462137c8ee901b2462021c53c81608087241c7204027841601fc02185ab00020fcc1e581af1e460fc491881f709be4774013856701ba214414640dd81ba214408440dd8dde03847c44027810e497c06e891b004e0e8a070c06d03d607b409f91ba81b70fe4070403180620234258408592e62c5415b8986807301348e283cf01ce030472288b1010a1a4401c80eb01b6265c8e283cf0d220ffc1f8874e81d70ff471c86271c7900e672291c51c4a01343118e4107fa38e471e859701d632c401c844a81d70214170886c81cf02148e286911dca392c001807b04d618a458f8ddf1dbe12ec59d83fd03323b4415d92f681b73b7c72080c18c4a01ea026cecd0182369c02692631d1202141708cdb00723bac06d8ee107fa3b9c0838ed281b703046d3804d1c9a3bac04282e119b600e44d480f51dc612fc1358de0809b03046d388231bc2006c7738ecd007a00241378e89009a3baa060cbbb1d99026e07681f88023044c0088578801f036c0608b0101361c140078af30cae276c26b82151db609fc0da845f183d036e6dc809b960e276c0608b0101b6039c1978ac70cd2026a073c9db001e2bcc26b8e8281b7036c0078af313b6030458084d700f62b7c073845f06722202073c0eb01ce06ec56f40eb81ce03045808adf001e2bcc4ed84d700f63fb40758afb0a0206e2075c0e7080e29a428e806b0f51039e0608b0107ae03fc07385070a062c2411d8afa81cf2b7c0078af313b6135c03d81671fd9030623f90a9161214942ad855501fe11ec56f851115f61c0403d89db04120f0c3db87ad0eaa05e42828a370352124409884b2801f003c4ed405f8a5e015a007c05f0182117c00780ef07e24a2c53480e182aa1822060c0c114d1034e52391628183017c5808c4d160e01ec39d8adf0302017c5808c4d160e06fc62681dc801f139c007405f8a4a003e07f805f1612030456f847b001e2b1c19980e11602034c07340e18a0e06c2069c07b21ae1edc3d687550a0a28dc921820c801f017c58480ff00f6030456f90d70f6e1eb40ad800f160e090c069400f80be2c2407f807b01822b7c86b87b710220a7419f8b01097a3d040078afa8183038406080db160d0306060805f161203fc08c80e7897a2bea070c3cf0181034e7a0852715f5030658080ff00be2c240db80e7160d026e195868e80bf42a407f813700be034c04d80c116020384075864c81c3183c57d80e101d7463453440e18a06125c0708c0c81832c0409b86730cce2b1c583864d0292042c29480c115a1026e854805f01fe026c1bf838715a21aac64240d3865e0cf45348ac70b422c1a04dcb01026e026c22f80d315f6089424b80e78cce1a3406dc34714d1026e04d80da81a7034c24e8f4101ed036e03d8e40813725ac58083d701b6))) (q (q (ReplayFast.packedGroup 6 0xa5c2918090812f003c1c8809681b7179c2b087e681b30cf478540d784d20992068c0df0545032e00780d308ce2aca034c0690351013e034804e818301a407a404180d20102042c0690109010e0348042816f01a4060407b80d201ea01cc0690071003e034800e814301a4050402580d2009205ac06901ad0066034801880f301a403c40a980d24b2204fc06902c102560348b20811f01a44f5408b80d22c9a025c069165900f60348b38807701a4519401b80d22cc2008c01101fe0e4c00d812500d203fc1c9800f001603440948fb3160a119c014863e803701a400d800d1f66063c06d86d080370bb400b80f2802301a400a801b0022000c00e803b1fa23a9c07981cb15aa048400b8191034900ee00d8011002a00d47d9822115a900d60348003001e009402181a30d020d0406e8467025d006e034801503ce05f40c78fb3004a3f42008c52f06410036034800c801742a429684af00ea3cdc0918f6b00150036054804280170084296844123d6002c0068307002a006c01d80108037048c00a83fd1f820b32008c1ff0a82012a006c52d011a1424046852d08d2005442883f68017018c28f400783ce38e47258583003600f41e8800705e203bc717808d00220b1c7268daf045a051c720800b238a109c62f8e3f00a61d6c08e88b30f7a0844099870f012a00d2005ce4d1c96006c71c803d0b32160c65883e3033a1f5c22687bd0f8244a430e8f09016a002c006808b24ea0fec150878308aa027a003c0f9000e0b1c05b837f03ce08e471c8e4b0b06006c01e808f1f7200fc8e282690656317c6d782f7089a040c3ca919a811f37bc2e28e39007a32c4065808f10d248a48948699033e436453f8fbc800f02dc6f7801b000e0b94712808d1c9a171471c8e4b0b0600f40838cb10196023c434835301b244a2083c01b05ca38940f391c518be023472680b71bde38e4725858307a220ac6d785992022040c3de82cb0405032e71c8711196102de0f3801b016e001c172811b1c4a09ec0f38e391c96160c00d803d07a202348e28e4d18be041c6d7822d00a64044771844d23fe22cc3de861d0c420594784870f0206485c06582990f060a82083c1e704d209940f8823f06360a9c0098ceb075d03e60318e4c81df06cc00340bb884e0552049c02310a2056a038cc6500e2018c6344071812630e462e8071031a15843f38c66816f0d9c16c82890f9a09044a480b6812715dc0d38c6701823172038c62518cd00c630180cd075a0864973803101762ecc00f8809102a01c40398f951f6219042e2808f01f2024c077832281f305740529213028a1dd2077c0cd01dd037e02980de81df05dc0ba80f880ab180c0668709043247f4942850700a9037e2e2808f005e01dc26487230e4e3c5c3b080b5059e0a02061cb5f25ce1b8c1ee40b18dc6266a053c61b0271028e2388b8680eb018c5ab40058cba001201ac03500e9025e1d2847f07bd021e03481ca80ff2134083401f88ce065400f406b8a5a1bd2031ca07004100c623387eb1741009e65c82d719a9008601885f3011a14b42fd802700c604fc0d58021095e01ac13985a30b4e114c061406b83c6012a013c063006206ac010808d003a14b401381cb080221842574063806204fc01080c30d9a14da018c0630062009c09f81ab0042023403c81cb034244f481a80a301de23240504063804200c403d813f0356023492f882d030e01fc061806301f6009c05380df074a025c0b840638042021c1b387a11416252416d4031804202340358063105a044409f8021035601ac031925f030e030c03f808d004e029c1d28031012f14bc8ac813c80d704fc010808d086639040588047004e01ac0cc8e2480d710d41de842d004210cc04383ff07e2025c2b686e900d502c621a84b880c704fc01080870356023401380631c82389471c8def196206643bd844307fe0fc43de80b11e3610a42088e3e816302c421c406380420234053842f199e12e4918806304e506ae046820a817323e405c40d98d72065c1d1403b802e1b1a019c0d9006600ea0d4d27101820f220acc5ab058101ae2d5806a81bb16ac06e40f58b5603d2020c5ab008102162d58084815316ac05440438b560562018c5ab008500060008030834b00040d541a38b564be20d0c5ab0bc906662d581ee814716ac051412f8b5604ba0c9c00110ed063e2d5854281af16ac06b409d8b5602720c3c5ab06f506162d582e0830716ac2e041818b5613f209ec0010279025e000809682e316ac0b840c38b56030a0bec5ab089d00662d5801882f316ac5f1407d8b5601f205fc001017d05be2d587f082d716ac18541698b5611aa077c5ab01dd059e2d5930a82c716ac6e041618b56454a0adc5ab09b9053e000828680570004015413b8b562532094c5ab12dd04662d58968821f16ac49541098b5625b2083c5ab12bd034e2d5895a818f16ac4b240018b56000205ec519029d027e01e813b0e7e1f0c94f8fa71c9102262b0858880a33e3c407873901a501262d582e1007e47140c1403fa382069c01f8049009f3a240608e868093389401fc2470ad23ee42d580491ba20b8401f826b009e00540638be30616041c02888fd05ba2cec1bc4051807e47040d38038809f00fc8e081a710c600e41d2403f848e15947dc91c10b56012417081a70212043c01f83a5018e) (ReplayFast.packedGroup 6 0xc37e802f137a00ac0b38021001202640c580912182298411f80cf006e29ac74584db00a2007c0398060806f000c0158c4d1229008e09d8003005e00ac010800f08ce03fc011852f097201bc0e2850914c1008e01d89bd002a00bc07f802314ba1a641d4800f1f5220243ee880d0fea204437e805317ee012c5358a6317ca195c1f380370102180400d842b14c1014e01d89bd002a00bc07f8023001e3ea440487a314b6297401780ff0076005405e86dd14c9008e10f800f1f5220243ee81890046017c0e8813100fa0414195925114c6012c52d81490a523134535404b801e407c54983e723fa298201dc00914d900be0048a6d0276065c0158021001226f40078a6701920a444bc800f1f52202c3a88467000629740bf8a6500de1fe4530402ba0ca005650389bd001200540018a6714be0ce452f8213001e0f143db88110276144c7d484d709fe04ac2574015801e0054533846702750056701800f029a299c0358d3c801300248548a6680130054004800f0e1242a44de807506fe04ec06480ff08ce04dc1128a65000201fc53585bf14c500965d0881100f1006683280210036043c00784eb13b2277c43d887f13ba029c01780ff043e00ec27f850113ae00645a282f9031602e486089bf05be273c0eb89cd0682055c012802a8077180c15d86c30076487a017c2bb0a0e012c1c5802e8097119c38482bb019a0eb42839079005e042c073880902ee02bc0568067070100be30180cd0d86042c90f8fa90bc200bc4048f9505460a840298fc90efe01da01dc0cd0c063ea491d810b101216042d68f950f4603447d8401b8036419401d403d9d06059402d401b807a2aac4e5801b14b20d1c55980e10d1e19a455784d71d060cbc553403b807a2aaa00dcab300962cdc01d801a807b00f4045807500c62ae41c7808481170dfc01e8063010b151400783b7010e034c06580a51c8211c4556403d940e2aca01dc03b0632012c55b403b8076022c0698ab70e0a012c4f084db1f1e23244068809161a1d1c3ee801514620544184840d02862c6c33980951f562c64242901e807700ec00a8a35076e06044f6803d0e1a022c06990a9004204dc1c68225014a2ccc0c98b2880770054069808b0076023c1db80a9215200844d78319071a025c42f808509aa13fc28180a50dce1bbc337866b13ce278c82880bf082e3fac840403b8e1a136c7c7833f0a26205400a87b902e600ea045c0d308ce003a042d0a9173a34bc26a860f010a140c51a84db135d021659984db13cd01fe0108ff10c1d006e00d8ab88097151452c89cb09b60cf474183410196049a00dc0d3156e01fc04280a1011e025419f849509b61cec934804b011613fc28080a300350286042807f0432119c05088ef11da278426d8f8f101a202442387dd0632222c0b6805101863b6c5868b1b0b5e16b43718655148617843af87cf236247f45498b188143021403f831908ce086437f83a71716144c42f814b01421ebc35d86790161021652c800f08ce272c26d833d11922a9c1a08e8280ff01ec23382bd017620344058847106a02d431280b700fe02a400e81530166036404285010ca63dc458e407f8156119c2a2803513963f440a9839500fd02ee2338f8f139502d605a80b789b6272a05ac54505ea0cf405a40ab815603fa059c2ad01b102c630e803681572adc0db89ca8117119c231808a814f086410a810e814b415c84e81d90f6e13fc05587e5098210fa050c0b101ed0276854852520ee0e92035c0150a8a297c001813b0416119c195885f013e0262030c2190c0241cc030853507a901a630091fd0d4e3c32033c0e9014a057c08b821a80af16445d04049835a274201fc3f108e2100a012c0c50505008e03580250006008c00489771f72101c21880bb01661232012c025072a05e4024803f1f7e13cc02b837d17a2198a02bc09d02d60b3201fc02502c60124012839520ca00fc07d84b510da047c7b785b315260302024c02506820e540248163011a015c034830080af01240bc851b003a079a012c0250047008c02f4025879605e46ee802503223ecc0b7800d0b3d00960bc8ddd01fe12841db80ab1396028408780cd001e0aec301854508ce0864033921f00421cdc39c84ff06ba3e5440789df0542464483c827b13ae26fc07f40198ab6015c00c8021001e043c72082bb0006272c3408949004a070c08640578ab614bc007810f13b2119c72082bb1396038c4928a51206a015c0b483e88143276483289d0813f062c28c90db03d643040a740978676144a048c47101f901e615d86030f0a1904124807184e6009c13b406f819e1c24089905301cd016e01c8070808b313423b40418566021a01cce73177639cc01c8027008a0ff46ac8d5f0b2e01043f34045804e356c7398039004e350c31480db1abd01063128d42807339cc013806317763582015c3770055009e03191c50d2200e464e8f9704d622c40078629016e16741fe8027010e028412d82931d0639d41aa8db6804f4714458826b0d2201141e78041193a003c45886290b3a02dc348805b004e10c40c284b8808300744798b1f104e2cec020405b801e10740968ecf1bb21dec02d87bd1e12093c128829305fa010201cc0630072471434880790122027c720800f014e2b8403c810900de11c4575825b140102460318525012e)) (q (ReplayFast.packedGroup 5 0x274c30080cf23fa4a143f186bb02f5001600784670432003437e8e45163e020c26d90b90c02033c00a4003800e003c008834700420034726801f08ce390410c86b90006009c00c8471080a004c26d8aeb07ce015408084a90fde38e2001c00f000e180c1d68011068e00840068e4d0682007c2f085e306561bf435c8a490032136c00188e111ca2b2492681490f7a001400b865f0ec1007e003800f004200440068e4d0bc2178c1a0834706561bf446c88d513b22c0c56283ab0292196471c924d0f7a005c00e802701ae152c202801b08be0f9c57380690c0216b40028760803b00340f34017801e0eac37e8603090e00141254011800e003c0108691003a119c00f801703863a0c58f805b1c4a03c400880930045004600381c3002227744e681d7139e017c25380ff1f0e275a00fc00f000e1a4400e846704321ae40128079163e204400c90792322136c07f809f15f900764ec8b03067a00e400880931326389200ac01515f9004e0078ba110121f7440687f500ae08bc233803107a623948fe8be5118e00fc46640078012001c0098043003a09b4774401d8086271c00e4013800e007c03880130056018c0274007805a079c0138269000e024c7258daf19620234726841318be38e407283e2805b3894348825a8057012419c8258804732d465b40198526006200fc293010d006e528801a802f252400d40038006351a009c2530035004601e805880070044001819a802308e400f827900222eec7654011802208e4009922f00b9004e00b808d003e004c0118f6b02463d942574023876e161400f8239187a066c40984050ed20b4c3c682930f160afc3128dbc802f066c11c801f04ea10142d4806d010e003402292e0802702340098239003e00cc40987670e2a1dac3e28011252618c4442862501123d3a009cbbb0022007c0754011801200bc046802b0026007c11c850b04ea0954011902f012606440088237002e0352015c009005e007c11c82750faa1012009c02b006a3dbc01d8037005600d4817836714f204840a08013005a011c00b80631c9a40d4149823913ea08ac3b28f170aea111c5dd84211bce3c4408a403b839212ba01bc02b006a00ec01b8008807729e42b8902f04ce0c74032809a806f007c11c8274806b0024015801f047200dc01a825304e20c5409a80ec806b08e401a8341010e079a01bc0350682002c1d240358472007c13c402f803e08e4166402b8056066c0068521013900ae5dd83d880472eec0e6401f9776066c031807b1d961894026400d806a003200ec01d008100562809284801300ac533802f01fe005410f800f0276119c01d80230a02) (q (ReplayFast.packedGroup 2 0x3fc001810f026e0d1c08c81290de2031c44a891f0305000e0048003000a002c4ef4005801e001c0068467000600140058028800b003400280031aae002c585400d8006002c582400589d6001a001c007001e008437e8011001a0d1c1a08e4d003e08642338003003a009c06b801b080a0f9c00289dd139a) (ReplayFast.packedGroup 1 0x140e000c09d80070006043c08c8001021205641a08d568003002400080070d02)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29566 : (runProg 6 (evenMask 217) (s29566,get4 s29566 0) p29566).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.H1 := by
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
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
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
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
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
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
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
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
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
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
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
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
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
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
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
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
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
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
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
  have Z811 := (m.sepC 16 (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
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
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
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
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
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
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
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
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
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
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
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
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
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
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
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
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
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
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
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
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2392 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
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
  have Z2471 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [49, 50] (by decide))
  have Z2526 := (m.upC 48 1 [49, 52] (by decide))
  have Z2527 := (m.upC 48 1 [49, 56] (by decide))
  have Z2528 := (m.upC 48 1 [49, 32] (by decide))
  have Z2529 := (m.upC 48 1 [49, 16] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2533 := (m.upC 48 1 [50, 16] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2536 := (m.upC 48 1 [52, 16] (by decide))
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
  have Z2538 := (m.upC 48 1 [56, 16] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2608 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2609 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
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
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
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
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2930 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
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
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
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
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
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
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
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
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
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
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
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
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3907 := (m.poolC true [19] [16, 32] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4054 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4057 := (m.poolC true [11, 21] [16] 0 0 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4059 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4125 := (m.poolC true [13, 21] [16] 0 0 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4127 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4189 := (m.poolC true [19, 21] [16] 0 0 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4191 := (m.poolC true [19, 21] [32] 0 0 (by decide))
  have Z4192 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4222 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4230 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4269 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4271 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4283 := (m.poolC true [21, 38] [32] 0 0 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4291 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4297 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4299 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4305 := (m.poolC true [21, 59] [16] 0 0 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4307 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4325 := (m.poolC true [22, 31] [16] 0 0 (by decide))
  have Z4327 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4438 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4642 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4686 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4721 := (m.poolC true [55, 59] [16] 0 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 22, 44] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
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
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6116 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6180 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6309 := (m.poolC false [20, 33] [30] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6353 := (m.poolC false [23, 27] [30] 0 0 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6355 := (m.poolC false [23, 27] [46] 0 0 (by decide))
  have Z6359 := (m.poolC false [23, 29] [46] 0 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6376 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6397 := (m.poolC false [23, 57] [30] 0 0 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6400 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6447 := (m.poolC false [24, 57] [46] 0 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6466 := (m.poolC false [27, 39] [30] 1 0 (by decide))
  have Z6478 := (m.poolC false [27, 45] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6557 := (m.poolC false [33, 51] [30] 0 0 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6638 := (m.poolC false [39, 45] [30] 1 0 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [18, 24, 39] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [18, 29, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [18, 45, 57] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [20, 24, 39] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [39, 40, 53] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h20 h22 h26 h58 h76 h86 h88 h90 h100 h102 h106 h108 h116 h122 h128
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u98 := (R u106 (R u102 (R u100 Z1749 100) 102) 106)
  have u36 := (R u100 Z1818 100)
  have u38 := (R u102 Z1924 102)
  have u42 := (R u106 Z2136 106)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s29566 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3745,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u79 Z754 79),(R Z5044 u76 76),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R (R u100 (R Z1866 u98 98) 100) u108 108),Z6478,(R (R u100 (R Z1866 u98 98) 100) u108 108),(R (R u100 (R Z1866 u98 98) 100) u108 108)⟩,⟨(R u63 Z2814 63),(R Z7451 u98 98),(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u100 Z180 100),(R (R (R Z4060 u22 22) u76 76) u86 86),(R u100 Z180 100),(R u100 Z180 100)⟩,⟨(R Z1048 u22 22),(R Z5255 u20 20),(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨(R u102 (R u100 Z2068 100) 102),(R (R Z6868 u58 58) u122 122),(R u102 (R u100 Z2068 100) 102),(R u102 (R u100 Z2068 100) 102)⟩,⟨(R Z3094 u58 58),(R Z7680 u108 108),(R Z3094 u58 58),(R Z3094 u58 58)⟩⟩,⟨⟨Z380,Z4482,Z380,Z380⟩,⟨Z1349,(R (R Z5412 u22 22) u86 86),Z1349,Z1349⟩,⟨Z2351,(R (R Z7106 u58 58) u122 122),Z2351,Z2351⟩,(R u63 Z3268 63)⟩,⟨⟨(R u15 Z634 15),Z4835,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u26 Z1501 26),Z6054,(R u26 Z1501 26),(R u26 Z1501 26)⟩,⟨(R u49 Z2542 49),(R (R (R Z7256 u58 58) u98 98) u122 122),(R u49 Z2542 49),(R u49 Z2542 49)⟩,Z3536⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3793,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u79 Z788 79),(R (R Z5077 u22 22) u86 86),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z1923,Z6638,Z1923,Z1923⟩,⟨Z2870,(R (R Z7509 u88 88) u116 116),Z2870,Z2870⟩⟩,⟨⟨(R u65 Z232 65),(R Z4202 u20 20),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1153,(R Z5309 u20 20),Z1153,Z1153⟩,⟨(R u106 Z2113 106),Z6921,(R u106 Z2113 106),(R u106 Z2113 106)⟩,⟨(R u63 Z3140 63),(R (R (R Z7726 u58 58) u108 108) u122 122),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u65 Z440 65),Z4714,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1388,Z5461,Z1388,Z1388⟩,⟨(R u106 (R u102 Z2385 102) 106),Z7156,(R u106 (R u102 Z2385 102) 106),(R u106 (R u102 Z2385 102) 106)⟩,Z3328⟩,⟨⟨Z690,Z4896,Z690,Z690⟩,⟨(R Z1550 u86 86),(R Z6180 u88 88),(R Z1550 u86 86),(R Z1550 u86 86)⟩,⟨(R u113 Z2632 113),(R (R Z7289 u58 58) u122 122),(R u113 Z2632 113),(R u113 Z2632 113)⟩,Z3579⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3832,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R (R Z912 u86 86) u90 90),Z5137,(R (R Z912 u86 86) u90 90),(R (R Z912 u86 86) u90 90)⟩,⟨(R u102 (R Z1976 u98 98) 102),Z6731,(R u102 (R Z1976 u98 98) 102),(R u102 (R Z1976 u98 98) 102)⟩,⟨(R u49 Z2927 49),(R (R (R Z7551 u58 58) u88 88) u122 122),(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨(R u102 Z286 102),(R (R Z4271 u22 22) u86 86),(R u102 Z286 102),(R u102 Z286 102)⟩,⟨(R (R Z1204 u20 20) u22 22),(R (R Z5346 u22 22) u86 86),(R (R Z1204 u20 20) u22 22),(R (R Z1204 u20 20) u22 22)⟩,⟨Z2211,Z6990,Z2211,Z2211⟩,⟨(R Z3199 u58 58),(R (R Z7761 u98 98) u108 108),(R Z3199 u58 58),(R Z3199 u58 58)⟩⟩,⟨⟨(R (R Z506 u76 76) u90 90),Z4757,(R (R Z506 u76 76) u90 90),(R (R Z506 u76 76) u90 90)⟩,⟨Z1425,Z5650,Z1425,Z1425⟩,⟨(R u127 (R u79 Z2446 79) 127),Z7200,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,Z3420⟩,⟨⟨Z711,(R (R Z4926 u20 20) u76 76),Z711,Z711⟩,⟨Z1629,(R (R Z6231 u58 58) u122 122),Z1629,Z1629⟩,⟨(R u49 Z2705 49),Z7346,(R u49 Z2705 49),(R u49 Z2705 49)⟩,Z3635⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3881,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z964,(R (R (R Z5200 u20 20) u22 22) u86 86),Z964,Z964⟩,⟨Z2038,(R Z6808 u98 98),Z2038,Z2038⟩,⟨(R u63 Z3037 63),(R (R Z7629 u58 58) u122 122),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u79 Z344 79),(R (R Z4305 u22 22) u86 86),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R u26 Z1289 26),(R (R Z5371 u22 22) u86 86),(R u26 Z1289 26),(R u26 Z1289 26)⟩,⟨Z2300,(R Z7050 u116 116),Z2300,Z2300⟩,⟨(R u63 Z3238 63),(R (R Z7832 u58 58) u122 122),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨Z574,(R (R Z4788 u22 22) u86 86),Z574,Z574⟩,⟨Z1469,Z5857,Z1469,Z1469⟩,⟨(R u49 Z2514 49),Z7236,(R u49 Z2514 49),(R u49 Z2514 49)⟩,Z3465⟩,⟨⟨(R u15 Z734 15),(R Z4955 u76 76),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R (R (R Z1734 u36 36) u38 38) u42 42),(R Z6359 u88 88),(R (R (R Z1734 u36 36) u38 38) u42 42),(R (R (R Z1734 u36 36) u38 38) u42 42)⟩,⟨Z2755,(R (R Z7397 u58 58) u122 122),Z2755,Z2755⟩,Z3683⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3758,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u15 Z759 15),(R Z5051 u76 76),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z1871,(R Z6544 u98 98),Z1871,Z1871⟩,⟨(R u127 Z2837 127),(R Z7486 u116 116),(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨Z194,(R Z4090 u76 76),Z194,Z194⟩,⟨(R Z1070 u86 86),(R Z5266 u20 20),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨(R u102 Z2072 102),Z6889,(R u102 Z2072 102),(R u102 Z2072 102)⟩,⟨(R (R (R (R Z3118 u108 108) u116 116) u122 122) u128 128),(R (R Z7687 u58 58) u122 122),(R (R (R (R Z3118 u108 108) u116 116) u122 122) u128 128),(R (R (R (R Z3118 u108 108) u116 116) u122 122) u128 128)⟩⟩,⟨⟨Z394,Z4502,Z394,Z394⟩,⟨Z1361,(R (R Z5416 u22 22) u86 86),Z1361,Z1361⟩,⟨(R (R Z2369 u38 38) u42 42),Z7111,(R (R Z2369 u38 38) u42 42),(R (R Z2369 u38 38) u42 42)⟩,(R u63 Z3272 63)⟩,⟨⟨(R u79 Z647 79),Z4847,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R u26 Z1507 26),(R (R Z6100 u58 58) u122 122),(R u26 Z1507 26),(R u26 Z1507 26)⟩,⟨(R u49 Z2548 49),Z7268,(R u49 Z2548 49),(R u49 Z2548 49)⟩,Z3545⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3800,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z811,(R (R Z5084 u22 22) u86 86),Z811,Z811⟩,⟨(R u102 Z1958 102),(R (R (R Z6688 u58 58) u108 108) u122 122),(R u102 Z1958 102),(R u102 Z1958 102)⟩,⟨Z2875,(R Z7515 u88 88),Z2875,Z2875⟩⟩,⟨⟨Z244,(R Z4230 u20 20),Z244,Z244⟩,⟨Z1171,(R (R Z5315 u22 22) u86 86),Z1171,Z1171⟩,⟨Z2125,(R Z6946 u88 88),Z2125,Z2125⟩,⟨(R u127 Z3153 127),(R (R (R Z7731 u58 58) u116 116) u122 122),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u65 Z449 65),(R (R Z4734 u20 20) u76 76),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1393,Z5486,Z1393,Z1393⟩,⟨(R u102 Z2389 102),(R Z7170 u116 116),(R u102 Z2389 102),(R u102 Z2389 102)⟩,Z3357⟩,⟨⟨Z694,Z4902,Z694,Z694⟩,⟨(R u63 (R u15 Z1569 15) 63),Z6190,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2636 113),(R Z7308 u88 88),(R u113 Z2636 113),(R u113 Z2636 113)⟩,Z3595⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3861,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z917,Z5147,Z917,Z917⟩,⟨Z2002,Z6752,Z2002,Z2002⟩,⟨(R u113 Z2953 113),(R (R Z7564 u88 88) u116 116),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨Z300,(R (R Z4284 u22 22) u86 86),Z300,Z300⟩,⟨(R u26 Z1236 26),(R (R Z5350 u22 22) u86 86),(R u26 Z1236 26),(R u26 Z1236 26)⟩,⟨Z2230,(R Z6997 u98 98),Z2230,Z2230⟩,⟨Z3211,(R (R Z7766 u98 98) u116 116),Z3211,Z3211⟩⟩,⟨⟨(R u15 Z518 15),Z4766,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R (R Z1441 u76 76) u90 90),Z5705,(R (R Z1441 u76 76) u90 90),(R (R Z1441 u76 76) u90 90)⟩,⟨Z2471,(R Z7208 u88 88),Z2471,Z2471⟩,Z3436⟩,⟨⟨Z716,(R (R Z4935 u20 20) u76 76),Z716,Z716⟩,⟨(R Z1653 u88 88),Z6298,(R Z1653 u88 88),(R Z1653 u88 88)⟩,⟨(R u49 Z2719 49),(R (R Z7359 u98 98) u116 116),(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3642⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3885,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z998,(R (R (R Z5205 u20 20) u22 22) u86 86),Z998,Z998⟩,⟨(R (R Z2051 u36 36) u38 38),Z6827,(R (R Z2051 u36 36) u38 38),(R (R Z2051 u36 36) u38 38)⟩,⟨(R u127 Z3051 127),(R (R Z7642 u58 58) u122 122),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨Z354,(R (R Z4310 u22 22) u86 86),Z354,Z354⟩,⟨(R u26 Z1294 26),(R (R Z5394 u22 22) u86 86),(R u26 Z1294 26),(R u26 Z1294 26)⟩,⟨Z2313,(R Z7058 u98 98),Z2313,Z2313⟩,⟨(R u127 Z3254 127),(R (R (R Z7850 u58 58) u116 116) u122 122),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z586,(R (R Z4795 u22 22) u86 86),Z586,Z586⟩,⟨Z1479,Z5870,Z1479,Z1479⟩,⟨(R u113 Z2527 113),Z7240,(R u113 Z2527 113),(R u113 Z2527 113)⟩,Z3491⟩,⟨⟨(R u79 Z742 79),(R Z4962 u76 76),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1782,(R (R (R Z6397 u58 58) u88 88) u122 122),Z1782,Z1782⟩,⟨(R (R Z2777 u22 22) u38 38),(R Z7403 u88 88),(R (R Z2777 u22 22) u38 38),(R (R Z2777 u22 22) u38 38)⟩,Z3689⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3762,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u15 Z763 15),(R Z5067 u20 20),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R Z1894 u38 38),(R Z6564 u98 98),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u127 Z2847 127),(R (R (R Z7500 u58 58) u88 88) u122 122),(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u1 Z201 1),(R (R Z4127 u22 22) u86 86),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1075,(R Z5300 u20 20),Z1075,Z1075⟩,⟨Z2083,Z6906,Z2083,Z2083⟩,⟨(R (R (R (R Z3123 u108 108) u116 116) u122 122) u128 128),(R (R Z7694 u98 98) u116 116),(R (R (R (R Z3123 u108 108) u116 116) u122 122) u128 128),(R (R (R (R Z3123 u108 108) u116 116) u122 122) u128 128)⟩⟩,⟨⟨(R Z403 u88 88),Z4538,(R Z403 u88 88),(R Z403 u88 88)⟩,⟨Z1366,Z5441,Z1366,Z1366⟩,⟨(R u102 Z2376 102),(R Z7123 u108 108),(R u102 Z2376 102),(R u102 Z2376 102)⟩,Z3318⟩,⟨⟨(R u79 Z658 79),Z4856,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1516,(R Z6116 u88 88),Z1516,Z1516⟩,⟨Z2594,Z7274,Z2594,Z2594⟩,Z3551⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3816,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u113 (R u65 Z847 65) 113),Z5091,(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨(R u102 Z1965 102),(R (R (R Z6707 u58 58) u116 116) u122 122),(R u102 Z1965 102),(R u102 Z1965 102)⟩,⟨Z2883,(R (R Z7524 u88 88) u98 98),Z2883,Z2883⟩⟩,⟨⟨(R (R Z270 u22 22) u38 38),(R (R Z4254 u22 22) u86 86),(R (R Z270 u22 22) u38 38),(R (R Z270 u22 22) u38 38)⟩,⟨(R Z1179 u88 88),(R (R Z5322 u22 22) u86 86),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨(R (R u106 (R Z2184 u98 98) 106) u108 108),(R (R (R Z6958 u58 58) u88 88) u122 122),(R (R u106 (R Z2184 u98 98) 106) u108 108),(R (R u106 (R Z2184 u98 98) 106) u108 108)⟩,⟨(R u127 Z3164 127),(R (R Z7743 u98 98) u108 108),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z459,(R Z4740 u76 76),Z459,Z459⟩,⟨(R u26 Z1398 26),Z5500,(R u26 Z1398 26),(R u26 Z1398 26)⟩,⟨(R u106 Z2393 106),(R Z7178 u98 98),(R u106 Z2393 106),(R u106 Z2393 106)⟩,Z3375⟩,⟨⟨Z702,(R Z4910 u76 76),Z702,Z702⟩,⟨(R u127 (R u79 Z1595 79) 127),Z6202,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R Z2668 u36 36),Z7321,(R Z2668 u36 36),(R Z2668 u36 36)⟩,Z3615⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3868,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R Z941 u20 20),Z5181,(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z2009,(R Z6759 u108 108),Z2009,Z2009⟩,⟨(R Z2961 u122 122),(R (R Z7587 u58 58) u122 122),(R Z2961 u122 122),(R Z2961 u122 122)⟩⟩,⟨⟨(R u15 Z320 15),(R (R Z4294 u22 22) u86 86),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1273,(R (R Z5360 u22 22) u86 86),Z1273,Z1273⟩,⟨(R Z2240 u108 108),(R Z7027 u108 108),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R (R Z3225 u122 122) u128 128),(R (R (R Z7795 u58 58) u116 116) u122 122),(R (R Z3225 u122 122) u128 128),(R (R Z3225 u122 122) u128 128)⟩⟩,⟨⟨(R u15 Z531 15),(R Z4773 u20 20),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R (R Z1446 u76 76) u90 90),Z5740,(R (R Z1446 u76 76) u90 90),(R (R Z1446 u76 76) u90 90)⟩,⟨Z2478,Z7220,Z2478,Z2478⟩,Z3452⟩,⟨⟨Z721,(R (R (R Z4941 u22 22) u76 76) u86 86),Z721,Z721⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z6312 u98 98),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2733 113),Z7375,(R u113 Z2733 113),(R u113 Z2733 113)⟩,Z3651⟩⟩,⟨⟨⟨Z146,(R (R Z3988 u22 22) u86 86),Z146,Z146⟩,⟨(R Z1017 u88 88),(R Z5216 u20 20),(R Z1017 u88 88),(R Z1017 u88 88)⟩,⟨(R u102 (R u100 Z2057 100) 102),Z6832,(R u102 (R u100 Z2057 100) 102),(R u102 (R u100 Z2057 100) 102)⟩,⟨(R u127 Z3062 127),(R Z7650 u98 98),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨Z365,Z4422,Z365,Z365⟩,⟨(R u26 Z1302 26),(R (R Z5404 u22 22) u86 86),(R u26 Z1302 26),(R u26 Z1302 26)⟩,⟨Z2326,Z7071,Z2326,Z2326⟩,(R u127 Z3258 127)⟩,⟨⟨Z591,Z4800,Z591,Z591⟩,⟨Z1490,Z5978,Z1490,Z1490⟩,⟨(R u113 Z2531 113),Z7246,(R u113 Z2531 113),(R u113 Z2531 113)⟩,Z3500⟩,⟨⟨(R u79 Z746 79),(R Z4988 u76 76),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u100 Z1796 100),Z6402,(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨(R u102 Z2782 102),Z7412,(R u102 Z2782 102),(R u102 Z2782 102)⟩,Z3697⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3767,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u15 Z767 15),(R Z5072 u20 20),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R u102 Z1901 102),(R (R Z6599 u58 58) u122 122),(R u102 Z1901 102),(R u102 Z1901 102)⟩,⟨Z2855,(R Z7504 u88 88),Z2855,Z2855⟩⟩,⟨⟨(R u65 Z221 65),(R (R (R Z4190 u20 20) u22 22) u86 86),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1135,(R Z5304 u20 20),Z1135,Z1135⟩,⟨(R Z2105 u42 42),Z6913,(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨(R u63 Z3128 63),(R Z7715 u116 116),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u1 Z411 1),Z4642,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1375,Z5456,Z1375,Z1375⟩,⟨(R u106 Z2381 106),(R Z7135 u98 98),(R u106 Z2381 106),(R u106 Z2381 106)⟩,Z3323⟩,⟨⟨Z676,Z4890,Z676,Z676⟩,⟨Z1536,(R (R Z6167 u58 58) u122 122),Z1536,Z1536⟩,⟨(R u49 Z2598 49),(R (R Z7284 u108 108) u116 116),(R u49 Z2598 49),(R u49 Z2598 49)⟩,Z3572⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3828,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z864,Z5125,Z864,Z864⟩,⟨(R u102 (R Z1972 u98 98) 102),Z6719,(R u102 (R Z1972 u98 98) 102),(R u102 (R Z1972 u98 98) 102)⟩,⟨(R (R Z2909 u88 88) u128 128),(R (R (R (R Z7530 u58 58) u88 88) u98 98) u122 122),(R (R Z2909 u88 88) u128 128),(R (R Z2909 u88 88) u128 128)⟩⟩,⟨⟨Z275,(R (R Z4266 u22 22) u86 86),Z275,Z275⟩,⟨Z1191,(R (R Z5326 u22 22) u86 86),Z1191,Z1191⟩,⟨(R (R (R u106 (R Z2188 u98 98) 106) u108 108) u122 122),(R (R Z6981 u58 58) u122 122),(R (R (R u106 (R Z2188 u98 98) 106) u108 108) u122 122),(R (R (R u106 (R Z2188 u98 98) 106) u108 108) u122 122)⟩,⟨Z3177,(R (R Z7751 u98 98) u116 116),Z3177,Z3177⟩⟩,⟨⟨(R u26 Z473 26),(R Z4748 u76 76),(R u26 Z473 26),(R u26 Z473 26)⟩,⟨(R u26 Z1406 26),Z5506,(R u26 Z1406 26),(R u26 Z1406 26)⟩,⟨(R u63 (R u15 Z2420 15) 63),Z7191,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,Z3395⟩,⟨⟨Z706,(R Z4919 u76 76),Z706,Z706⟩,⟨Z1617,(R Z6216 u108 108),Z1617,Z1617⟩,⟨(R (R Z2672 u20 20) u36 36),Z7341,(R (R Z2672 u20 20) u36 36),(R (R Z2672 u20 20) u36 36)⟩,Z3619⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3875,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z951,(R (R (R Z5193 u20 20) u22 22) u86 86),Z951,Z951⟩,⟨Z2027,Z6777,Z2027,Z2027⟩,⟨(R u63 Z3025 63),(R Z7615 u116 116),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u79 Z335 79),(R (R Z4299 u22 22) u86 86),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨(R Z1282 u90 90),(R (R Z5367 u22 22) u86 86),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2252,(R (R (R Z7035 u58 58) u116 116) u122 122),Z2252,Z2252⟩,⟨(R u63 Z3232 63),(R (R Z7824 u108 108) u116 116),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u79 Z556 79),(R Z4783 u20 20),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1465,Z5750,Z1465,Z1465⟩,⟨(R Z2504 u128 128),Z7229,(R Z2504 u128 128),(R Z2504 u128 128)⟩,Z3460⟩,⟨⟨(R u15 Z727 15),(R (R (R Z4948 u22 22) u76 76) u86 86),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z6348 u58 58) u122 122),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2744 113),(R (R Z7389 u108 108) u116 116),(R u113 Z2744 113),(R u113 Z2744 113)⟩,Z3668⟩⟩,⟨⟨⟨(R (R Z166 u20 20) u36 36),(R (R Z4054 u20 20) u76 76),(R (R Z166 u20 20) u36 36),(R (R Z166 u20 20) u36 36)⟩,⟨(R (R Z1022 u88 88) u116 116),(R Z5236 u20 20),(R (R Z1022 u88 88) u116 116),(R (R Z1022 u88 88) u116 116)⟩,⟨(R u100 Z2063 100),(R Z6844 u98 98),(R u100 Z2063 100),(R u100 Z2063 100)⟩,⟨Z3079,(R Z7670 u116 116),Z3079,Z3079⟩⟩,⟨⟨Z373,Z4454,Z373,Z373⟩,⟨(R (R u26 Z1311 26) u58 58),(R (R Z5408 u22 22) u86 86),(R (R u26 Z1311 26) u58 58),(R (R u26 Z1311 26) u58 58)⟩,⟨Z2344,(R Z7084 u88 88),Z2344,Z2344⟩,(R (R u127 Z3263 127) u128 128)⟩,⟨⟨(R u15 Z622 15),Z4810,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1496,(R (R Z6027 u58 58) u122 122),Z1496,Z1496⟩,⟨(R u113 Z2537 113),(R (R Z7252 u98 98) u108 108),(R u113 Z2537 113),(R u113 Z2537 113)⟩,Z3517⟩,⟨⟨(R u79 Z750 79),(R Z5009 u76 76),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u100 Z1800 100),(R (R Z6448 u58 58) u122 122),(R u100 Z1800 100),(R u100 Z1800 100)⟩,⟨(R u102 Z2793 102),(R Z7445 u98 98),(R u102 Z2793 102),(R u102 Z2793 102)⟩,Z3729⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3746,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u79 Z755 79),(R Z5047 u76 76),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R (R u100 (R Z1867 u98 98) 100) u116 116),(R (R Z6492 u58 58) u122 122),(R (R u100 (R Z1867 u98 98) 100) u116 116),(R (R u100 (R Z1867 u98 98) 100) u116 116)⟩,⟨(R u63 Z2815 63),(R (R (R Z7452 u58 58) u98 98) u122 122),(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u100 Z183 100),(R Z4070 u76 76),(R u100 Z183 100),(R u100 Z183 100)⟩,⟨Z1063,(R Z5262 u20 20),Z1063,Z1063⟩,⟨(R u102 (R u100 Z2069 100) 102),(R (R Z6880 u58 58) u122 122),(R u102 (R u100 Z2069 100) 102),(R u102 (R u100 Z2069 100) 102)⟩,⟨(R Z3095 u58 58),(R (R (R Z7681 u58 58) u108 108) u122 122),(R Z3095 u58 58),(R Z3095 u58 58)⟩⟩,⟨⟨Z383,Z4490,Z383,Z383⟩,⟨Z1350,(R (R Z5413 u22 22) u86 86),Z1350,Z1350⟩,⟨Z2352,(R Z7108 u98 98),Z2352,Z2352⟩,(R u63 Z3269 63)⟩,⟨⟨Z643,Z4836,Z643,Z643⟩,⟨Z1503,Z6058,Z1503,Z1503⟩,⟨(R u49 Z2544 49),Z7261,(R u49 Z2544 49),(R u49 Z2544 49)⟩,Z3539⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3794,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u79 Z792 79),(R (R Z5080 u22 22) u86 86),(R u79 Z792 79),(R u79 Z792 79)⟩,⟨(R u102 Z1952 102),(R (R Z6651 u58 58) u122 122),(R u102 Z1952 102),(R u102 Z1952 102)⟩,⟨Z2871,(R Z7510 u88 88),Z2871,Z2871⟩⟩,⟨⟨(R u65 Z233 65),(R Z4206 u20 20),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1154,(R Z5310 u20 20),Z1154,Z1154⟩,⟨(R u106 Z2115 106),(R Z6922 u98 98),(R u106 Z2115 106),(R u106 Z2115 106)⟩,⟨Z3149,Z7728,Z3149,Z3149⟩⟩,⟨⟨(R u65 Z441 65),Z4721,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1389,Z5462,Z1389,Z1389⟩,⟨(R u106 Z2386 106),(R (R Z7157 u58 58) u122 122),(R u106 Z2386 106),(R u106 Z2386 106)⟩,Z3351⟩,⟨⟨Z691,Z4898,Z691,Z691⟩,⟨(R (R Z1551 u86 86) u90 90),Z6182,(R (R Z1551 u86 86) u90 90),(R (R Z1551 u86 86) u90 90)⟩,⟨(R u113 Z2633 113),(R Z7290 u116 116),(R u113 Z2633 113),(R u113 Z2633 113)⟩,Z3589⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3854,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z913 u86 86),Z5144,(R Z913 u86 86),(R Z913 u86 86)⟩,⟨Z1977,Z6736,Z1977,Z1977⟩,⟨(R u49 Z2930 49),(R (R (R Z7558 u88 88) u108 108) u116 116),(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R u102 Z288 102),(R (R Z4272 u22 22) u86 86),(R u102 Z288 102),(R u102 Z288 102)⟩,⟨(R (R Z1205 u20 20) u22 22),(R (R Z5347 u22 22) u86 86),(R (R Z1205 u20 20) u22 22),(R (R Z1205 u20 20) u22 22)⟩,⟨Z2212,(R Z6993 u98 98),Z2212,Z2212⟩,⟨(R Z3200 u58 58),(R (R (R (R Z7762 u58 58) u98 98) u108 108) u122 122),(R Z3200 u58 58),(R Z3200 u58 58)⟩⟩,⟨⟨Z512,Z4760,Z512,Z512⟩,⟨Z1427,Z5660,Z1427,Z1427⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z7203 u88 88),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,Z3432⟩,⟨⟨Z712,(R (R Z4931 u20 20) u76 76),Z712,Z712⟩,⟨Z1630,(R (R Z6232 u58 58) u122 122),Z1630,Z1630⟩,⟨(R u49 Z2706 49),Z7351,(R u49 Z2706 49),(R u49 Z2706 49)⟩,Z3637⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3882,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z966,(R (R (R Z5202 u20 20) u22 22) u86 86),Z966,Z966⟩,⟨Z2039,(R (R Z6817 u58 58) u122 122),Z2039,Z2039⟩,⟨(R u127 Z3045 127),(R (R (R Z7631 u58 58) u116 116) u122 122),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u79 Z346 79),(R (R Z4306 u22 22) u86 86),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R u26 Z1290 26),(R (R Z5372 u22 22) u86 86),(R u26 Z1290 26),(R u26 Z1290 26)⟩,⟨Z2303,(R (R Z7052 u58 58) u122 122),Z2303,Z2303⟩,⟨(R u63 Z3241 63),(R (R Z7846 u108 108) u116 116),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨Z579,(R (R Z4791 u22 22) u86 86),Z579,Z579⟩,⟨Z1470,Z5860,Z1470,Z1470⟩,⟨(R u49 Z2524 49),(R (R Z7237 u58 58) u122 122),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3467⟩,⟨⟨(R u15 Z735 15),(R Z4958 u76 76),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R (R Z1735 u36 36) u38 38),(R (R Z6364 u88 88) u98 98),(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨Z2764,(R Z7399 u88 88),Z2764,Z2764⟩,Z3684⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3759,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u15 Z760 15),(R Z5053 u76 76),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1885,(R (R Z6557 u98 98) u116 116),Z1885,Z1885⟩,⟨(R u127 Z2840 127),(R Z7490 u88 88),(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u1 Z195 1),(R Z4106 u76 76),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R Z1071 u86 86),(R Z5288 u20 20),(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨(R u100 Z2073 100),(R Z6896 u108 108),(R u100 Z2073 100),(R u100 Z2073 100)⟩,⟨(R (R (R Z3119 u116 116) u122 122) u128 128),(R Z7689 u98 98),(R (R (R Z3119 u116 116) u122 122) u128 128),(R (R (R Z3119 u116 116) u122 122) u128 128)⟩⟩,⟨⟨(R Z400 u88 88),Z4506,(R Z400 u88 88),(R Z400 u88 88)⟩,⟨Z1362,(R (R Z5417 u22 22) u86 86),Z1362,Z1362⟩,⟨(R (R Z2370 u38 38) u42 42),(R Z7115 u116 116),(R (R Z2370 u38 38) u42 42),(R (R Z2370 u38 38) u42 42)⟩,(R u63 Z3273 63)⟩,⟨⟨(R u79 Z648 79),Z4851,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1510,Z6102,Z1510,Z1510⟩,⟨(R u49 Z2551 49),(R Z7269 u116 116),(R u49 Z2551 49),(R u49 Z2551 49)⟩,Z3546⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3810,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u49 (R u1 Z821 1) 49),(R (R Z5085 u22 22) u86 86),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R u102 Z1959 102),(R Z6690 u116 116),(R u102 Z1959 102),(R u102 Z1959 102)⟩,⟨Z2877,(R (R Z7519 u88 88) u116 116),Z2877,Z2877⟩⟩,⟨⟨Z247,(R Z4238 u20 20),Z247,Z247⟩,⟨Z1174,(R (R Z5316 u22 22) u86 86),Z1174,Z1174⟩,⟨Z2135,(R Z6947 u88 88),Z2135,Z2135⟩,⟨(R u127 Z3154 127),(R (R Z7732 u58 58) u122 122),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u65 Z450 65),(R (R (R Z4735 u22 22) u76 76) u86 86),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1394,Z5495,Z1394,Z1394⟩,⟨Z2390,(R (R (R Z7171 u58 58) u116 116) u122 122),Z2390,Z2390⟩,Z3359⟩,⟨⟨Z695,(R (R Z4904 u20 20) u76 76),Z695,Z695⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z6194 u98 98),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R Z2645 u116 116),(R Z7309 u88 88),(R Z2645 u116 116),(R Z2645 u116 116)⟩,Z3596⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3863,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z935,Z5168,Z935,Z935⟩,⟨Z2003,Z6753,Z2003,Z2003⟩,⟨(R u113 Z2955 113),(R (R (R (R Z7565 u58 58) u88 88) u116 116) u122 122),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u15 Z302 15),(R (R Z4290 u22 22) u86 86),(R u15 Z302 15),(R u15 Z302 15)⟩,⟨(R u26 Z1239 26),(R (R Z5351 u22 22) u86 86),(R u26 Z1239 26),(R u26 Z1239 26)⟩,⟨(R Z2236 u108 108),(R (R Z6998 u98 98) u116 116),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z3212,(R (R (R (R Z7767 u58 58) u98 98) u116 116) u122 122),Z3212,Z3212⟩⟩,⟨⟨(R u15 Z519 15),Z4767,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R (R Z1443 u76 76) u90 90),Z5728,(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,⟨Z2475,(R (R Z7210 u88 88) u108 108),Z2475,Z2475⟩,Z3437⟩,⟨⟨Z717,(R (R (R Z4937 u22 22) u76 76) u86 86),Z717,Z717⟩,⟨(R (R Z1654 u88 88) u128 128),Z6302,(R (R Z1654 u88 88) u128 128),(R (R Z1654 u88 88) u128 128)⟩,⟨(R u113 Z2727 113),(R Z7360 u98 98),(R u113 Z2727 113),(R u113 Z2727 113)⟩,Z3644⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3886,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z999,(R (R (R Z5206 u20 20) u22 22) u86 86),Z999,Z999⟩,⟨(R (R Z2052 u36 36) u38 38),(R (R Z6828 u58 58) u122 122),(R (R Z2052 u36 36) u38 38),(R (R Z2052 u36 36) u38 38)⟩,⟨(R u127 Z3056 127),(R Z7645 u98 98),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨Z356,(R (R Z4312 u22 22) u86 86),Z356,Z356⟩,⟨(R u26 Z1296 26),(R (R Z5395 u22 22) u86 86),(R u26 Z1296 26),(R u26 Z1296 26)⟩,⟨Z2315,(R Z7063 u108 108),Z2315,Z2315⟩,⟨(R u127 Z3255 127),(R (R (R Z7852 u58 58) u116 116) u122 122),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨Z588,(R (R Z4796 u22 22) u86 86),Z588,Z588⟩,⟨Z1480,Z5872,Z1480,Z1480⟩,⟨(R u113 Z2528 113),Z7241,(R u113 Z2528 113),(R u113 Z2528 113)⟩,Z3495⟩,⟨⟨(R u79 Z743 79),(R Z4963 u76 76),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1783,(R (R (R Z6398 u58 58) u88 88) u122 122),Z1783,Z1783⟩,⟨(R (R Z2778 u22 22) u38 38),(R Z7404 u88 88),(R (R Z2778 u22 22) u38 38),(R (R Z2778 u22 22) u38 38)⟩,Z3690⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3763,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u15 Z764 15),(R Z5068 u20 20),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R Z1896 u38 38),(R (R (R Z6566 u58 58) u98 98) u122 122),(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R u127 Z2849 127),(R Z7501 u88 88),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u1 Z211 1),(R (R Z4128 u22 22) u86 86),(R u1 Z211 1),(R u1 Z211 1)⟩,⟨Z1129,(R Z5301 u20 20),Z1129,Z1129⟩,⟨Z2095,(R Z6907 u98 98),Z2095,Z2095⟩,⟨Z3124,(R Z7695 u98 98),Z3124,Z3124⟩⟩,⟨⟨(R Z404 u88 88),Z4630,(R Z404 u88 88),(R Z404 u88 88)⟩,⟨Z1369,Z5443,Z1369,Z1369⟩,⟨Z2377,Z7126,Z2377,Z2377⟩,Z3319⟩,⟨⟨(R u79 Z659 79),Z4857,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u26 Z1519 26),(R Z6130 u98 98),(R u26 Z1519 26),(R u26 Z1519 26)⟩,⟨(R u49 Z2595 49),(R Z7275 u116 116),(R u49 Z2595 49),(R u49 Z2595 49)⟩,Z3563⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3817,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u113 (R u65 Z853 65) 113),Z5099,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u102 Z1966 102),(R (R (R Z6708 u58 58) u116 116) u122 122),(R u102 Z1966 102),(R u102 Z1966 102)⟩,⟨Z2884,(R (R (R Z7526 u88 88) u98 98) u108 108),Z2884,Z2884⟩⟩,⟨⟨(R (R Z271 u22 22) u38 38),(R (R Z4256 u22 22) u86 86),(R (R Z271 u22 22) u38 38),(R (R Z271 u22 22) u38 38)⟩,⟨(R Z1180 u88 88),(R (R Z5323 u22 22) u86 86),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨(R (R (R u106 Z2185 106) u108 108) u122 122),(R (R Z6970 u58 58) u122 122),(R (R (R u106 Z2185 106) u108 108) u122 122),(R (R (R u106 Z2185 106) u108 108) u122 122)⟩,⟨(R u127 Z3165 127),(R (R Z7745 u98 98) u116 116),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u26 Z462 26),(R Z4743 u76 76),(R u26 Z462 26),(R u26 Z462 26)⟩,⟨Z1400,Z5501,Z1400,Z1400⟩,⟨(R u102 Z2394 102),Z7181,(R u102 Z2394 102),(R u102 Z2394 102)⟩,Z3378⟩,⟨⟨Z703,(R Z4916 u76 76),Z703,Z703⟩,⟨(R u127 (R u79 Z1598 79) 127),Z6206,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R Z2669 u20 20),Z7325,(R Z2669 u20 20),(R Z2669 u20 20)⟩,Z3616⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3869,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z948,Z5185,Z948,Z948⟩,⟨Z2016,Z6760,Z2016,Z2016⟩,⟨Z3018,(R Z7595 u98 98),Z3018,Z3018⟩⟩,⟨⟨(R u79 Z328 79),(R (R Z4296 u22 22) u86 86),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1274,(R (R Z5361 u22 22) u86 86),Z1274,Z1274⟩,⟨Z2241,(R (R Z7028 u108 108) u116 116),Z2241,Z2241⟩,⟨(R (R Z3226 u122 122) u128 128),(R (R Z7796 u58 58) u122 122),(R (R Z3226 u122 122) u128 128),(R (R Z3226 u122 122) u128 128)⟩⟩,⟨⟨(R u79 Z550 79),(R Z4776 u20 20),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1447,Z5741,Z1447,Z1447⟩,⟨Z2479,Z7225,Z2479,Z2479⟩,Z3454⟩,⟨⟨Z722,(R (R (R Z4944 u22 22) u76 76) u86 86),Z722,Z722⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6334,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2738 113),(R Z7380 u116 116),(R u113 Z2738 113),(R u113 Z2738 113)⟩,Z3661⟩⟩,⟨⟨⟨Z152,Z4018,Z152,Z152⟩,⟨(R (R Z1018 u88 88) u116 116),(R Z5218 u20 20),(R (R Z1018 u88 88) u116 116),(R (R Z1018 u88 88) u116 116)⟩,⟨(R u102 Z2059 102),Z6837,(R u102 Z2059 102),(R u102 Z2059 102)⟩,⟨(R u127 Z3063 127),(R (R (R Z7651 u58 58) u98 98) u122 122),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨Z366,Z4426,Z366,Z366⟩,⟨(R u26 Z1305 26),(R (R Z5405 u22 22) u86 86),(R u26 Z1305 26),(R u26 Z1305 26)⟩,⟨Z2327,(R Z7077 u108 108),Z2327,Z2327⟩,(R u127 Z3259 127)⟩,⟨⟨Z618,Z4801,Z618,Z618⟩,⟨Z1491,Z5986,Z1491,Z1491⟩,⟨(R u113 Z2533 113),(R (R Z7247 u58 58) u122 122),(R u113 Z2533 113),(R u113 Z2533 113)⟩,Z3501⟩,⟨⟨(R u79 Z747 79),(R Z4989 u76 76),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u100 Z1797 100),(R Z6410 u98 98),(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨(R u102 Z2787 102),Z7416,(R u102 Z2787 102),(R u102 Z2787 102)⟩,Z3716⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3769,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u15 Z768 15),(R (R Z5073 u22 22) u86 86),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R u102 Z1905 102),(R (R Z6600 u58 58) u122 122),(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨Z2859,(R Z7505 u88 88),Z2859,Z2859⟩⟩,⟨⟨(R u65 Z225 65),(R (R (R Z4191 u20 20) u22 22) u86 86),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1136,(R Z5306 u20 20),Z1136,Z1136⟩,⟨Z2109,(R Z6914 u116 116),Z2109,Z2109⟩,⟨(R u63 Z3136 63),Z7716,(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩,⟨⟨(R u1 Z414 1),Z4646,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1376,Z5458,Z1376,Z1376⟩,⟨(R u102 Z2382 102),(R (R (R Z7136 u58 58) u98 98) u122 122),(R u102 Z2382 102),(R u102 Z2382 102)⟩,Z3325⟩,⟨⟨Z680,Z4891,Z680,Z680⟩,⟨Z1542,(R (R Z6168 u58 58) u122 122),Z1542,Z1542⟩,⟨(R u49 Z2608 49),(R (R (R Z7286 u58 58) u108 108) u122 122),(R u49 Z2608 49),(R u49 Z2608 49)⟩,Z3574⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3829,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R (R Z887 u20 20) u22 22),Z5127,(R (R Z887 u20 20) u22 22),(R (R Z887 u20 20) u22 22)⟩,⟨(R u102 (R Z1973 u98 98) 102),Z6720,(R u102 (R Z1973 u98 98) 102),(R u102 (R Z1973 u98 98) 102)⟩,⟨(R (R (R Z2910 u88 88) u116 116) u128 128),(R (R Z7534 u88 88) u108 108),(R (R (R Z2910 u88 88) u116 116) u128 128),(R (R (R Z2910 u88 88) u116 116) u128 128)⟩⟩,⟨⟨(R u102 Z277 102),(R (R Z4268 u22 22) u86 86),(R u102 Z277 102),(R u102 Z277 102)⟩,⟨Z1192,(R (R Z5340 u22 22) u86 86),Z1192,Z1192⟩,⟨Z2189,(R Z6982 u98 98),Z2189,Z2189⟩,⟨Z3185,(R Z7752 u98 98),Z3185,Z3185⟩⟩,⟨⟨(R Z481 u42 42),(R Z4749 u76 76),(R Z481 u42 42),(R Z481 u42 42)⟩,⟨(R u26 Z1407 26),Z5507,(R u26 Z1407 26),(R u26 Z1407 26)⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z7192 u98 98),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,Z3397⟩,⟨⟨Z708,(R Z4920 u76 76),Z708,Z708⟩,⟨Z1624,(R Z6222 u116 116),Z1624,Z1624⟩,⟨(R (R Z2673 u20 20) u36 36),(R (R Z7342 u58 58) u122 122),(R (R Z2673 u20 20) u36 36),(R (R Z2673 u20 20) u36 36)⟩,Z3620⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3878,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z952,(R (R (R Z5195 u20 20) u22 22) u86 86),Z952,Z952⟩,⟨Z2028,(R (R Z6778 u58 58) u122 122),Z2028,Z2028⟩,⟨(R u63 Z3030 63),(R (R Z7617 u58 58) u122 122),(R u63 Z3030 63),(R u63 Z3030 63)⟩⟩,⟨⟨(R u79 Z340 79),(R (R Z4300 u22 22) u86 86),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R Z1283 u90 90),(R (R Z5368 u22 22) u86 86),(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨Z2261,(R (R Z7036 u58 58) u122 122),Z2261,Z2261⟩,⟨(R u63 Z3233 63),(R Z7825 u108 108),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u79 Z557 79),(R (R Z4784 u22 22) u86 86),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1466,Z5751,Z1466,Z1466⟩,⟨(R (R Z2505 u108 108) u128 128),Z7231,(R (R Z2505 u108 108) u128 128),(R (R Z2505 u108 108) u128 128)⟩,Z3462⟩,⟨⟨(R u15 Z728 15),(R (R (R Z4949 u22 22) u76 76) u86 86),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z6353 u88 88),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2745 113),(R (R Z7394 u58 58) u122 122),(R u113 Z2745 113),(R u113 Z2745 113)⟩,Z3670⟩⟩,⟨⟨⟨(R (R Z167 u20 20) u36 36),(R (R (R Z4057 u22 22) u76 76) u86 86),(R (R Z167 u20 20) u36 36),(R (R Z167 u20 20) u36 36)⟩,⟨Z1023,(R Z5241 u20 20),Z1023,Z1023⟩,⟨Z2065,(R Z6846 u98 98),Z2065,Z2065⟩,⟨Z3091,Z7671,Z3091,Z3091⟩⟩,⟨⟨Z375,Z4458,Z375,Z375⟩,⟨(R (R u26 Z1314 26) u58 58),(R (R Z5409 u22 22) u86 86),(R (R u26 Z1314 26) u58 58),(R (R u26 Z1314 26) u58 58)⟩,⟨Z2345,(R (R Z7085 u88 88) u98 98),Z2345,Z2345⟩,(R u63 Z3265 63)⟩,⟨⟨(R u15 Z630 15),Z4811,(R u15 Z630 15),(R u15 Z630 15)⟩,⟨Z1497,(R (R Z6028 u58 58) u122 122),Z1497,Z1497⟩,⟨(R u113 Z2538 113),(R Z7253 u98 98),(R u113 Z2538 113),(R u113 Z2538 113)⟩,Z3519⟩,⟨⟨(R u79 Z751 79),(R Z5010 u76 76),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1817,Z6450,Z1817,Z1817⟩,⟨(R u102 Z2796 102),(R Z7446 u98 98),(R u102 Z2796 102),(R u102 Z2796 102)⟩,Z3733⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3749,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u79 Z757 79),(R Z5048 u76 76),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R (R (R u100 (R Z1868 u98 98) 100) u108 108) u116 116),(R Z6522 u116 116),(R (R (R u100 (R Z1868 u98 98) 100) u108 108) u116 116),(R (R (R u100 (R Z1868 u98 98) 100) u108 108) u116 116)⟩,⟨(R u63 Z2826 63),(R (R Z7467 u58 58) u122 122),(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u100 Z186 100),(R Z4074 u76 76),(R u100 Z186 100),(R u100 Z186 100)⟩,⟨Z1064,(R Z5264 u20 20),Z1064,Z1064⟩,⟨(R u102 Z2070 102),(R (R (R Z6882 u58 58) u116 116) u122 122),(R u102 Z2070 102),(R u102 Z2070 102)⟩,⟨Z3096,(R Z7685 u116 116),Z3096,Z3096⟩⟩,⟨⟨Z390,Z4494,Z390,Z390⟩,⟨Z1355,(R (R Z5414 u22 22) u86 86),Z1355,Z1355⟩,⟨Z2358,Z7109,Z2358,Z2358⟩,(R u63 Z3270 63)⟩,⟨⟨(R u79 Z645 79),Z4838,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1504,(R (R Z6098 u58 58) u122 122),Z1504,Z1504⟩,⟨(R u49 Z2545 49),Z7263,(R u49 Z2545 49),(R u49 Z2545 49)⟩,Z3542⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3795,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u79 Z793 79),(R (R Z5082 u22 22) u86 86),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨(R u102 Z1953 102),(R (R Z6671 u58 58) u122 122),(R u102 Z1953 102),(R u102 Z1953 102)⟩,⟨Z2872,(R (R (R Z7511 u58 58) u88 88) u122 122),Z2872,Z2872⟩⟩,⟨⟨(R u65 Z237 65),(R Z4210 u20 20),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1167,(R Z5311 u20 20),Z1167,Z1167⟩,⟨(R u106 Z2116 106),Z6930,(R u106 Z2116 106),(R u106 Z2116 106)⟩,⟨(R u127 Z3151 127),(R (R Z7729 u58 58) u122 122),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u65 Z446 65),Z4723,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1390,Z5463,Z1390,Z1390⟩,⟨(R u106 Z2387 106),(R Z7163 u108 108),(R u106 Z2387 106),(R u106 Z2387 106)⟩,Z3352⟩,⟨⟨Z692,Z4899,Z692,Z692⟩,⟨(R (R Z1552 u86 86) u90 90),Z6184,(R (R Z1552 u86 86) u90 90),(R (R Z1552 u86 86) u90 90)⟩,⟨(R u113 Z2634 113),(R (R (R Z7291 u58 58) u116 116) u122 122),(R u113 Z2634 113),(R u113 Z2634 113)⟩,Z3591⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3858,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z914 u90 90),Z5145,(R Z914 u90 90),(R Z914 u90 90)⟩,⟨Z1978,(R Z6738 u98 98),Z1978,Z1978⟩,⟨(R u49 Z2932 49),(R (R (R (R Z7560 u58 58) u88 88) u108 108) u122 122),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u102 Z291 102),(R (R Z4282 u22 22) u86 86),(R u102 Z291 102),(R u102 Z291 102)⟩,⟨(R (R Z1208 u20 20) u22 22),(R (R Z5348 u22 22) u86 86),(R (R Z1208 u20 20) u22 22),(R (R Z1208 u20 20) u22 22)⟩,⟨Z2214,(R Z6994 u98 98),Z2214,Z2214⟩,⟨Z3201,(R (R Z7763 u98 98) u116 116),Z3201,Z3201⟩⟩,⟨⟨(R u15 Z513 15),Z4764,(R u15 Z513 15),(R u15 Z513 15)⟩,⟨Z1429,Z5661,Z1429,Z1429⟩,⟨Z2454,(R Z7204 u88 88),Z2454,Z2454⟩,Z3433⟩,⟨⟨Z714,(R (R Z4933 u20 20) u76 76),Z714,Z714⟩,⟨Z1631,(R (R Z6290 u58 58) u122 122),Z1631,Z1631⟩,⟨(R u49 Z2707 49),(R (R Z7352 u58 58) u122 122),(R u49 Z2707 49),(R u49 Z2707 49)⟩,Z3639⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3883,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z967,(R (R (R Z5203 u20 20) u22 22) u86 86),Z967,Z967⟩,⟨Z2040,(R Z6819 u98 98),Z2040,Z2040⟩,⟨(R u127 Z3049 127),(R (R Z7632 u58 58) u122 122),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨Z349,(R (R Z4307 u22 22) u86 86),Z349,Z349⟩,⟨(R u26 Z1291 26),(R (R Z5391 u22 22) u86 86),(R u26 Z1291 26),(R u26 Z1291 26)⟩,⟨Z2304,Z7056,Z2304,Z2304⟩,⟨(R u63 Z3247 63),(R (R (R (R Z7847 u58 58) u108 108) u116 116) u122 122),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨Z580,(R (R Z4793 u22 22) u86 86),Z580,Z580⟩,⟨Z1471,Z5866,Z1471,Z1471⟩,⟨(R u113 Z2525 113),(R Z7238 u98 98),(R u113 Z2525 113),(R u113 Z2525 113)⟩,Z3488⟩,⟨⟨(R u15 Z737 15),(R Z4960 u76 76),(R u15 Z737 15),(R u15 Z737 15)⟩,⟨(R (R Z1737 u38 38) u42 42),(R Z6376 u88 88),(R (R Z1737 u38 38) u42 42),(R (R Z1737 u38 38) u42 42)⟩,⟨(R Z2774 u38 38),(R Z7400 u88 88),(R Z2774 u38 38),(R Z2774 u38 38)⟩,Z3686⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3760,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u15 Z761 15),(R Z5054 u76 76),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z1886,(R (R Z6558 u98 98) u116 116),Z1886,Z1886⟩,⟨(R u127 Z2841 127),(R (R Z7491 u88 88) u98 98),(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R u1 Z199 1),(R (R Z4125 u22 22) u86 86),(R u1 Z199 1),(R u1 Z199 1)⟩,⟨(R Z1072 u86 86),(R Z5289 u20 20),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨(R u100 Z2075 100),(R (R Z6900 u58 58) u122 122),(R u100 Z2075 100),(R u100 Z2075 100)⟩,⟨(R (R (R Z3120 u108 108) u122 122) u128 128),(R Z7690 u98 98),(R (R (R Z3120 u108 108) u122 122) u128 128),(R (R (R Z3120 u108 108) u122 122) u128 128)⟩⟩,⟨⟨Z401,Z4522,Z401,Z401⟩,⟨Z1363,Z5432,Z1363,Z1363⟩,⟨(R (R Z2373 u38 38) u42 42),Z7116,(R (R Z2373 u38 38) u42 42),(R (R Z2373 u38 38) u42 42)⟩,(R u63 Z3274 63)⟩,⟨⟨(R u79 Z656 79),Z4853,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u26 Z1512 26),Z6104,(R u26 Z1512 26),(R u26 Z1512 26)⟩,⟨(R u113 Z2574 113),Z7270,(R u113 Z2574 113),(R u113 Z2574 113)⟩,Z3547⟩⟩,⟨⟨⟨Z35,Z3811,Z35,Z35⟩,⟨(R u49 (R u1 Z827 1) 49),(R (R Z5086 u22 22) u86 86),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u102 Z1960 102),(R (R Z6700 u58 58) u122 122),(R u102 Z1960 102),(R u102 Z1960 102)⟩,⟨Z2878,(R Z7520 u88 88),Z2878,Z2878⟩⟩,⟨⟨Z249,(R Z4242 u20 20),Z249,Z249⟩,⟨(R Z1176 u88 88),(R (R Z5319 u22 22) u86 86),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨(R u106 Z2169 106),(R Z6951 u88 88),(R u106 Z2169 106),(R u106 Z2169 106)⟩,⟨(R u127 Z3162 127),(R (R (R Z7740 u58 58) u98 98) u122 122),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u65 Z452 65),(R Z4736 u76 76),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u26 Z1395 26),Z5496,(R u26 Z1395 26),(R u26 Z1395 26)⟩,⟨(R u106 (R u102 Z2391 102) 106),(R (R Z7172 u58 58) u122 122),(R u106 (R u102 Z2391 102) 106),(R u106 (R u102 Z2391 102) 106)⟩,Z3372⟩,⟨⟨Z696,(R (R (R Z4905 u22 22) u76 76) u86 86),Z696,Z696⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z6196 u98 98),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨Z2652,(R Z7313 u88 88),Z2652,Z2652⟩,Z3613⟩⟩,⟨⟨⟨Z88,Z3864,Z88,Z88⟩,⟨(R Z939 u20 20),Z5169,(R Z939 u20 20),(R Z939 u20 20)⟩,⟨Z2006,(R Z6754 u98 98),Z2006,Z2006⟩,⟨(R u113 Z2956 113),(R (R (R Z7566 u58 58) u88 88) u122 122),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u15 Z308 15),(R (R Z4291 u22 22) u86 86),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1247,(R (R Z5352 u22 22) u86 86),Z1247,Z1247⟩,⟨(R Z2237 u108 108),(R Z6999 u98 98),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z3223,(R (R (R Z7768 u58 58) u98 98) u122 122),Z3223,Z3223⟩⟩,⟨⟨(R u15 Z524 15),(R (R (R Z4768 u20 20) u22 22) u86 86),(R u15 Z524 15),(R u15 Z524 15)⟩,⟨(R (R Z1444 u76 76) u90 90),Z5729,(R (R Z1444 u76 76) u90 90),(R (R Z1444 u76 76) u90 90)⟩,⟨Z2476,(R Z7211 u88 88),Z2476,Z2476⟩,Z3445⟩,⟨⟨Z719,(R (R (R Z4939 u22 22) u76 76) u86 86),Z719,Z719⟩,⟨(R (R Z1656 u88 88) u128 128),Z6306,(R (R Z1656 u88 88) u128 128),(R (R Z1656 u88 88) u128 128)⟩,⟨(R u113 Z2731 113),(R (R (R Z7361 u58 58) u98 98) u122 122),(R u113 Z2731 113),(R u113 Z2731 113)⟩,Z3645⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z3907 u20 20),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1004,(R (R (R Z5207 u20 20) u22 22) u86 86),Z1004,Z1004⟩,⟨(R (R Z2053 u36 36) u38 38),(R Z6829 u98 98),(R (R Z2053 u36 36) u38 38),(R (R Z2053 u36 36) u38 38)⟩,⟨(R u127 Z3057 127),(R (R Z7647 u98 98) u108 108),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨Z359,Z4325,Z359,Z359⟩,⟨(R u26 Z1299 26),(R (R Z5396 u22 22) u86 86),(R u26 Z1299 26),(R u26 Z1299 26)⟩,⟨Z2318,(R (R Z7067 u58 58) u122 122),Z2318,Z2318⟩,(R u127 Z3256 127)⟩,⟨⟨Z589,(R (R Z4797 u22 22) u86 86),Z589,Z589⟩,⟨Z1481,Z5962,Z1481,Z1481⟩,⟨(R u113 Z2529 113),(R Z7243 u108 108),(R u113 Z2529 113),(R u113 Z2529 113)⟩,Z3496⟩,⟨⟨(R u79 Z744 79),(R Z4964 u76 76),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R Z1788 u36 36),(R (R (R Z6399 u58 58) u88 88) u122 122),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R (R Z2779 u22 22) u38 38),(R (R Z7406 u88 88) u108 108),(R (R Z2779 u22 22) u38 38),(R (R Z2779 u22 22) u38 38)⟩,Z3691⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3764,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u15 Z765 15),(R Z5069 u20 20),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R u102 Z1899 102),(R (R (R Z6567 u58 58) u98 98) u122 122),(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R u127 Z2850 127),(R (R Z7502 u88 88) u98 98),(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u1 Z212 1),Z4158,(R u1 Z212 1),(R u1 Z212 1)⟩,⟨Z1130,(R Z5302 u20 20),Z1130,Z1130⟩,⟨Z2096,Z6910,Z2096,Z2096⟩,⟨(R u63 Z3125 63),(R (R (R Z7696 u58 58) u98 98) u122 122),(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨(R Z405 u88 88),Z4634,(R Z405 u88 88),(R Z405 u88 88)⟩,⟨Z1370,Z5451,Z1370,Z1370⟩,⟨(R u106 (R u102 Z2379 102) 106),(R (R Z7127 u58 58) u122 122),(R u106 (R u102 Z2379 102) 106),(R u106 (R u102 Z2379 102) 106)⟩,Z3320⟩,⟨⟨(R u79 Z660 79),Z4858,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1529,(R Z6132 u98 98),Z1529,Z1529⟩,⟨(R u49 Z2596 49),Z7276,(R u49 Z2596 49),(R u49 Z2596 49)⟩,Z3564⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3823,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u113 (R u65 Z856 65) 113),Z5100,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u102 Z1970 102),(R (R Z6710 u58 58) u122 122),(R u102 Z1970 102),(R u102 Z1970 102)⟩,⟨Z2888,(R (R Z7527 u88 88) u98 98),Z2888,Z2888⟩⟩,⟨⟨(R (R Z272 u22 22) u38 38),(R (R Z4262 u22 22) u86 86),(R (R Z272 u22 22) u38 38),(R (R Z272 u22 22) u38 38)⟩,⟨Z1181,(R (R Z5324 u22 22) u86 86),Z1181,Z1181⟩,⟨(R (R (R u106 (R Z2186 u98 98) 106) u108 108) u122 122),(R Z6979 u116 116),(R (R (R u106 (R Z2186 u98 98) 106) u108 108) u122 122),(R (R (R u106 (R Z2186 u98 98) 106) u108 108) u122 122)⟩,⟨(R u127 Z3166 127),(R Z7746 u98 98),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u26 Z465 26),(R Z4745 u76 76),(R u26 Z465 26),(R u26 Z465 26)⟩,⟨Z1401,Z5503,Z1401,Z1401⟩,⟨(R u63 (R u15 Z2411 15) 63),Z7184,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,Z3380⟩,⟨⟨Z704,(R Z4917 u76 76),Z704,Z704⟩,⟨(R u127 (R u79 Z1599 79) 127),Z6208,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R (R Z2670 u20 20) u36 36),(R (R Z7331 u58 58) u122 122),(R (R Z2670 u20 20) u36 36),(R (R Z2670 u20 20) u36 36)⟩,Z3617⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3873,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z949,Z5187,Z949,Z949⟩,⟨Z2024,Z6762,Z2024,Z2024⟩,⟨(R u63 Z3019 63),(R (R (R Z7596 u58 58) u98 98) u122 122),(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨(R u79 Z331 79),(R (R Z4297 u22 22) u86 86),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1277,(R (R Z5362 u22 22) u86 86),Z1277,Z1277⟩,⟨Z2248,(R (R (R Z7030 u58 58) u108 108) u122 122),Z2248,Z2248⟩,⟨(R Z3227 u128 128),(R (R Z7817 u58 58) u122 122),(R Z3227 u128 128),(R Z3227 u128 128)⟩⟩,⟨⟨(R u79 Z551 79),(R Z4780 u20 20),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1452,Z5747,Z1452,Z1452⟩,⟨(R (R Z2501 u108 108) u128 128),(R (R Z7226 u58 58) u122 122),(R (R Z2501 u108 108) u128 128),(R (R Z2501 u108 108) u128 128)⟩,Z3456⟩,⟨⟨Z723,(R (R (R Z4946 u22 22) u76 76) u86 86),Z723,Z723⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6342,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2739 113),Z7381,(R u113 Z2739 113),(R u113 Z2739 113)⟩,Z3663⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),Z4034,(R (R Z164 u20 20) u36 36),(R (R Z164 u20 20) u36 36)⟩,⟨(R (R Z1019 u88 88) u116 116),(R Z5219 u20 20),(R (R Z1019 u88 88) u116 116),(R (R Z1019 u88 88) u116 116)⟩,⟨(R u102 Z2060 102),(R (R Z6838 u58 58) u122 122),(R u102 Z2060 102),(R u102 Z2060 102)⟩,⟨Z3068,(R (R Z7659 u58 58) u122 122),Z3068,Z3068⟩⟩,⟨⟨Z369,Z4438,Z369,Z369⟩,⟨(R u26 Z1309 26),(R (R Z5406 u22 22) u86 86),(R u26 Z1309 26),(R u26 Z1309 26)⟩,⟨Z2342,(R (R Z7081 u58 58) u122 122),Z2342,Z2342⟩,(R u127 Z3260 127)⟩,⟨⟨(R u15 Z619 15),Z4807,(R u15 Z619 15),(R u15 Z619 15)⟩,⟨Z1494,Z6014,Z1494,Z1494⟩,⟨(R u113 Z2534 113),(R Z7249 u98 98),(R u113 Z2534 113),(R u113 Z2534 113)⟩,Z3505⟩,⟨⟨(R u79 Z748 79),(R Z5006 u76 76),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u100 Z1798 100),(R Z6438 u116 116),(R u100 Z1798 100),(R u100 Z1798 100)⟩,⟨Z2790,(R (R Z7422 u58 58) u122 122),Z2790,Z2790⟩,Z3719⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3773,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u79 Z786 79),(R (R Z5075 u22 22) u86 86),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R u102 Z1906 102),(R (R Z6627 u58 58) u122 122),(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨Z2860,(R (R Z7507 u88 88) u108 108),Z2860,Z2860⟩⟩,⟨⟨(R u65 Z226 65),(R (R (R Z4192 u20 20) u22 22) u86 86),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1141,(R Z5307 u20 20),Z1141,Z1141⟩,⟨(R u106 Z2110 106),Z6915,(R u106 Z2110 106),(R u106 Z2110 106)⟩,⟨(R u63 Z3137 63),(R (R Z7717 u58 58) u122 122),(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨(R u65 Z434 65),Z4686,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1381,Z5459,Z1381,Z1381⟩,⟨(R u102 Z2383 102),(R (R Z7151 u58 58) u122 122),(R u102 Z2383 102),(R u102 Z2383 102)⟩,Z3326⟩,⟨⟨Z688,Z4892,Z688,Z688⟩,⟨(R (R Z1547 u86 86) u90 90),Z6176,(R (R Z1547 u86 86) u90 90),(R (R Z1547 u86 86) u90 90)⟩,⟨(R u49 Z2609 49),(R Z7287 u116 116),(R u49 Z2609 49),(R u49 Z2609 49)⟩,Z3575⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3830,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z906,Z5135,Z906,Z906⟩,⟨(R u102 Z1974 102),(R Z6721 u98 98),(R u102 Z1974 102),(R u102 Z1974 102)⟩,⟨(R (R (R Z2911 u88 88) u116 116) u128 128),(R (R (R Z7538 u58 58) u88 88) u122 122),(R (R (R Z2911 u88 88) u116 116) u128 128),(R (R (R Z2911 u88 88) u116 116) u128 128)⟩⟩,⟨⟨(R u102 Z282 102),(R (R Z4269 u22 22) u86 86),(R u102 Z282 102),(R u102 Z282 102)⟩,⟨Z1202,(R (R Z5341 u22 22) u86 86),Z1202,Z1202⟩,⟨Z2197,Z6984,Z2197,Z2197⟩,⟨Z3197,(R (R (R Z7753 u58 58) u98 98) u122 122),Z3197,Z3197⟩⟩,⟨⟨(R u106 Z492 106),(R Z4751 u20 20),(R u106 Z492 106),(R u106 Z492 106)⟩,⟨(R u26 Z1410 26),Z5605,(R u26 Z1410 26),(R u26 Z1410 26)⟩,⟨(R u127 (R u79 Z2437 79) 127),Z7198,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,Z3399⟩,⟨⟨Z709,(R (R (R (R Z4921 u20 20) u22 22) u76 76) u86 86),Z709,Z709⟩,⟨Z1627,Z6226,Z1627,Z1627⟩,⟨Z2700,(R Z7343 u98 98),Z2700,Z2700⟩,Z3632⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3879,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z960,(R (R (R Z5196 u20 20) u22 22) u86 86),Z960,Z960⟩,⟨Z2029,(R Z6794 u88 88),Z2029,Z2029⟩,⟨(R u63 Z3031 63),(R Z7623 u108 108),(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨(R u79 Z341 79),(R (R Z4302 u22 22) u86 86),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R Z1285 u90 90),(R (R Z5369 u22 22) u86 86),(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨(R (R Z2266 u36 36) u42 42),Z7041,(R (R Z2266 u36 36) u42 42),(R (R Z2266 u36 36) u42 42)⟩,⟨(R u63 Z3234 63),(R (R (R Z7826 u58 58) u108 108) u122 122),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R Z562 u76 76),(R (R Z4786 u22 22) u86 86),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨Z1467,Z5833,Z1467,Z1467⟩,⟨(R u49 Z2509 49),(R Z7233 u108 108),(R u49 Z2509 49),(R u49 Z2509 49)⟩,Z3463⟩,⟨⟨(R u15 Z731 15),(R (R (R Z4950 u22 22) u76 76) u86 86),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z6354 u88 88),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2750,(R Z7395 u116 116),Z2750,Z2750⟩,Z3680⟩⟩,⟨⟨⟨(R u100 Z174 100),(R (R (R Z4058 u22 22) u76 76) u86 86),(R u100 Z174 100),(R u100 Z174 100)⟩,⟨Z1038,(R Z5244 u20 20),Z1038,Z1038⟩,⟨Z2066,(R (R (R Z6847 u58 58) u98 98) u122 122),Z2066,Z2066⟩,⟨(R Z3092 u58 58),(R (R Z7672 u58 58) u122 122),(R Z3092 u58 58),(R Z3092 u58 58)⟩⟩,⟨⟨Z377,Z4462,Z377,Z377⟩,⟨Z1341,(R (R Z5410 u22 22) u86 86),Z1341,Z1341⟩,⟨Z2347,(R (R Z7090 u88 88) u108 108),Z2347,Z2347⟩,(R u63 Z3266 63)⟩,⟨⟨(R u15 Z631 15),Z4812,(R u15 Z631 15),(R u15 Z631 15)⟩,⟨Z1499,Z6034,Z1499,Z1499⟩,⟨(R u113 Z2540 113),(R (R Z7254 u98 98) u116 116),(R u113 Z2540 113),(R u113 Z2540 113)⟩,Z3521⟩,⟨⟨(R u79 Z752 79),(R Z5032 u76 76),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R u100 Z1851 100),Z6458,(R u100 Z1851 100),(R u100 Z1851 100)⟩,⟨(R Z2801 u86 86),(R (R Z7448 u98 98) u108 108),(R Z2801 u86 86),(R Z2801 u86 86)⟩,Z3735⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3756,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z758,(R Z5050 u76 76),Z758,Z758⟩,⟨(R (R (R u100 (R Z1870 u98 98) 100) u108 108) u116 116),(R (R Z6532 u58 58) u122 122),(R (R (R u100 (R Z1870 u98 98) 100) u108 108) u116 116),(R (R (R u100 (R Z1870 u98 98) 100) u108 108) u116 116)⟩,⟨(R u127 Z2834 127),(R Z7471 u116 116),(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R Z188 u76 76),(R Z4078 u76 76),(R Z188 u76 76),(R Z188 u76 76)⟩,⟨Z1065,(R Z5265 u20 20),Z1065,Z1065⟩,⟨(R u102 Z2071 102),(R (R Z6883 u58 58) u122 122),(R u102 Z2071 102),(R u102 Z2071 102)⟩,⟨(R Z3097 u58 58),(R (R (R Z7686 u58 58) u116 116) u122 122),(R Z3097 u58 58),(R Z3097 u58 58)⟩⟩,⟨⟨Z392,Z4498,Z392,Z392⟩,⟨Z1356,(R (R Z5415 u22 22) u86 86),Z1356,Z1356⟩,⟨Z2364,Z7110,Z2364,Z2364⟩,(R u63 Z3271 63)⟩,⟨⟨(R u79 Z646 79),Z4846,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R u26 Z1506 26),(R (R Z6099 u58 58) u122 122),(R u26 Z1506 26),(R u26 Z1506 26)⟩,⟨(R u49 Z2547 49),Z7265,(R u49 Z2547 49),(R u49 Z2547 49)⟩,Z3543⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3799,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u79 Z794 79),(R (R Z5083 u22 22) u86 86),(R u79 Z794 79),(R u79 Z794 79)⟩,⟨(R u102 Z1954 102),(R (R (R Z6686 u58 58) u108 108) u122 122),(R u102 Z1954 102),(R u102 Z1954 102)⟩,⟨Z2874,(R (R Z7512 u88 88) u98 98),Z2874,Z2874⟩⟩,⟨⟨(R u65 Z239 65),(R Z4222 u20 20),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1168,(R (R Z5314 u22 22) u86 86),Z1168,Z1168⟩,⟨Z2121,(R Z6936 u98 98),Z2121,Z2121⟩,⟨(R u127 Z3152 127),(R Z7730 u116 116),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u65 Z447 65),(R Z4733 u76 76),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1392,Z5485,Z1392,Z1392⟩,⟨(R u102 Z2388 102),(R (R (R Z7166 u58 58) u108 108) u122 122),(R u102 Z2388 102),(R u102 Z2388 102)⟩,Z3353⟩,⟨⟨Z693,Z4901,Z693,Z693⟩,⟨(R u63 (R u15 Z1563 15) 63),Z6186,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2635 113),(R (R Z7292 u58 58) u122 122),(R u113 Z2635 113),(R u113 Z2635 113)⟩,Z3593⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3860,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R (R Z915 u86 86) u90 90),Z5146,(R (R Z915 u86 86) u90 90),(R (R Z915 u86 86) u90 90)⟩,⟨Z2001,(R (R Z6747 u58 58) u122 122),Z2001,Z2001⟩,⟨(R u113 Z2952 113),(R (R (R Z7563 u58 58) u88 88) u122 122),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R Z294 u86 86),(R (R Z4283 u22 22) u86 86),(R Z294 u86 86),(R Z294 u86 86)⟩,⟨Z1235,(R (R Z5349 u22 22) u86 86),Z1235,Z1235⟩,⟨Z2229,(R (R Z6996 u98 98) u108 108),Z2229,Z2229⟩,⟨(R Z3203 u58 58),(R (R (R Z7765 u58 58) u98 98) u122 122),(R Z3203 u58 58),(R Z3203 u58 58)⟩⟩,⟨⟨(R u15 Z517 15),Z4765,(R u15 Z517 15),(R u15 Z517 15)⟩,⟨Z1438,Z5662,Z1438,Z1438⟩,⟨Z2465,(R (R Z7205 u88 88) u98 98),Z2465,Z2465⟩,Z3434⟩,⟨⟨Z715,(R (R Z4934 u20 20) u76 76),Z715,Z715⟩,⟨Z1644,(R (R Z6292 u58 58) u122 122),Z1644,Z1644⟩,⟨(R u49 Z2717 49),(R Z7355 u98 98),(R u49 Z2717 49),(R u49 Z2717 49)⟩,Z3641⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3884,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z969,(R (R (R Z5204 u20 20) u22 22) u86 86),Z969,Z969⟩,⟨Z2050,(R Z6826 u116 116),Z2050,Z2050⟩,⟨(R u127 Z3050 127),Z7641,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨Z353,(R (R Z4308 u22 22) u86 86),Z353,Z353⟩,⟨(R u26 Z1293 26),(R (R Z5393 u22 22) u86 86),(R u26 Z1293 26),(R u26 Z1293 26)⟩,⟨Z2305,Z7057,Z2305,Z2305⟩,⟨(R u127 Z3253 127),(R (R (R Z7848 u58 58) u108 108) u122 122),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨Z581,(R (R Z4794 u22 22) u86 86),Z581,Z581⟩,⟨Z1478,Z5869,Z1478,Z1478⟩,⟨(R u113 Z2526 113),Z7239,(R u113 Z2526 113),(R u113 Z2526 113)⟩,Z3489⟩,⟨⟨(R u15 Z741 15),(R Z4961 u76 76),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1765,(R Z6386 u88 88),Z1765,Z1765⟩,⟨(R (R Z2776 u22 22) u38 38),(R (R Z7401 u88 88) u98 98),(R (R Z2776 u22 22) u38 38),(R (R Z2776 u22 22) u38 38)⟩,Z3688⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3761,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u15 Z762 15),(R (R (R Z5057 u20 20) u22 22) u86 86),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R Z1893 u38 38),(R (R Z6559 u98 98) u116 116),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u127 Z2846 127),(R Z7494 u88 88),(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u1 Z200 1),(R (R Z4126 u22 22) u86 86),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R Z1074 u86 86),(R Z5299 u20 20),(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨Z2076,(R Z6903 u88 88),Z2076,Z2076⟩,⟨(R (R (R Z3122 u108 108) u116 116) u128 128),(R (R Z7692 u98 98) u108 108),(R (R (R Z3122 u108 108) u116 116) u128 128),(R (R (R Z3122 u108 108) u116 116) u128 128)⟩⟩,⟨⟨(R Z402 u88 88),Z4530,(R Z402 u88 88),(R Z402 u88 88)⟩,⟨Z1364,Z5440,Z1364,Z1364⟩,⟨(R u106 Z2375 106),(R (R Z7117 u58 58) u122 122),(R u106 Z2375 106),(R u106 Z2375 106)⟩,Z3317⟩,⟨⟨(R u79 Z657 79),Z4855,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u26 Z1513 26),Z6112,(R u26 Z1513 26),(R u26 Z1513 26)⟩,⟨(R (R (R Z2593 u98 98) u116 116) u122 122),(R Z7273 u108 108),(R (R (R Z2593 u98 98) u116 116) u122 122),(R (R (R Z2593 u98 98) u116 116) u122 122)⟩,Z3550⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3813,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u49 (R u1 Z830 1) 49),(R (R Z5087 u22 22) u86 86),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u102 Z1964 102),(R (R (R Z6706 u58 58) u116 116) u122 122),(R u102 Z1964 102),(R u102 Z1964 102)⟩,⟨Z2880,(R (R (R Z7521 u58 58) u88 88) u122 122),Z2880,Z2880⟩⟩,⟨⟨Z258,(R Z4246 u20 20),Z258,Z258⟩,⟨(R Z1177 u88 88),(R (R Z5321 u22 22) u86 86),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨(R (R (R u106 (R Z2183 u98 98) 106) u108 108) u122 122),(R (R Z6954 u88 88) u108 108),(R (R (R u106 (R Z2183 u98 98) 106) u108 108) u122 122),(R (R (R u106 (R Z2183 u98 98) 106) u108 108) u122 122)⟩,⟨(R u127 Z3163 127),(R Z7741 u98 98),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z455,(R Z4738 u76 76),Z455,Z455⟩,⟨(R u26 Z1397 26),Z5497,(R u26 Z1397 26),(R u26 Z1397 26)⟩,⟨(R u106 (R u102 Z2392 102) 106),Z7177,(R u106 (R u102 Z2392 102) 106),(R u106 (R u102 Z2392 102) 106)⟩,Z3373⟩,⟨⟨Z697,(R Z4906 u76 76),Z697,Z697⟩,⟨(R u127 (R u79 Z1589 79) 127),Z6198,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨Z2658,(R (R (R Z7319 u58 58) u88 88) u122 122),Z2658,Z2658⟩,Z3614⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3866,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R Z940 u20 20),Z5170,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z2007,Z6757,Z2007,Z2007⟩,⟨(R u113 Z2958 113),(R (R Z7577 u58 58) u122 122),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u15 Z309 15),(R (R Z4292 u22 22) u86 86),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1254,(R (R Z5359 u22 22) u86 86),Z1254,Z1254⟩,⟨(R Z2238 u108 108),(R Z7019 u116 116),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R (R Z3224 u122 122) u128 128),(R (R Z7788 u108 108) u116 116),(R (R Z3224 u122 122) u128 128),(R (R Z3224 u122 122) u128 128)⟩⟩,⟨⟨(R u15 Z529 15),(R Z4769 u20 20),(R u15 Z529 15),(R u15 Z529 15)⟩,⟨(R Z1445 u76 76),Z5739,(R Z1445 u76 76),(R Z1445 u76 76)⟩,⟨Z2477,(R (R (R Z7214 u58 58) u88 88) u122 122),Z2477,Z2477⟩,Z3451⟩,⟨⟨Z720,(R (R (R Z4940 u22 22) u76 76) u86 86),Z720,Z720⟩,⟨(R (R Z1657 u88 88) u128 128),(R Z6309 u98 98),(R (R Z1657 u88 88) u128 128),(R (R Z1657 u88 88) u128 128)⟩,⟨(R u113 Z2732 113),(R Z7365 u108 108),(R u113 Z2732 113),(R u113 Z2732 113)⟩,Z3649⟩⟩,⟨⟨⟨Z141,(R (R Z3986 u22 22) u86 86),Z141,Z141⟩,⟨Z1010,(R Z5211 u20 20),Z1010,Z1010⟩,⟨(R (R Z2056 u36 36) u38 38),Z6831,(R (R Z2056 u36 36) u38 38),(R (R Z2056 u36 36) u38 38)⟩,⟨(R u127 Z3061 127),(R (R Z7649 u98 98) u116 116),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨Z363,Z4327,Z363,Z363⟩,⟨(R u26 Z1300 26),(R (R Z5403 u22 22) u86 86),(R u26 Z1300 26),(R u26 Z1300 26)⟩,⟨Z2319,Z7070,Z2319,Z2319⟩,(R u127 Z3257 127)⟩,⟨⟨Z590,(R (R Z4798 u22 22) u86 86),Z590,Z590⟩,⟨Z1482,Z5970,Z1482,Z1482⟩,⟨(R u113 Z2530 113),(R Z7245 u116 116),(R u113 Z2530 113),(R u113 Z2530 113)⟩,Z3498⟩,⟨⟨(R u79 Z745 79),(R Z4980 u76 76),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R Z1789 u36 36),(R (R (R Z6400 u58 58) u88 88) u122 122),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨Z2781,(R (R (R Z7410 u58 58) u88 88) u122 122),Z2781,Z2781⟩,Z3694⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3765,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u15 Z766 15),(R Z5071 u20 20),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R u102 Z1900 102),(R (R (R Z6568 u58 58) u98 98) u122 122),(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨(R u127 Z2852 127),(R Z7503 u88 88),(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u1 Z213 1),(R (R (R Z4189 u20 20) u22 22) u86 86),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1132,(R Z5303 u20 20),Z1132,Z1132⟩,⟨Z2099,(R Z6912 u108 108),Z2099,Z2099⟩,⟨(R u63 Z3127 63),Z7703,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u1 Z408 1),Z4638,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1371,Z5453,Z1371,Z1371⟩,⟨(R u106 Z2380 106),(R (R Z7134 u98 98) u116 116),(R u106 Z2380 106),(R u106 Z2380 106)⟩,Z3321⟩,⟨⟨Z671,Z4881,Z671,Z671⟩,⟨Z1530,Z6144,Z1530,Z1530⟩,⟨(R u49 Z2597 49),(R (R Z7277 u58 58) u122 122),(R u49 Z2597 49),(R u49 Z2597 49)⟩,Z3566⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3826,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u113 (R u65 Z857 65) 113),Z5101,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u102 (R Z1971 u98 98) 102),(R (R Z6712 u58 58) u122 122),(R u102 (R Z1971 u98 98) 102),(R u102 (R Z1971 u98 98) 102)⟩,⟨(R (R (R Z2907 u88 88) u116 116) u128 128),(R (R Z7529 u88 88) u98 98),(R (R (R Z2907 u88 88) u116 116) u128 128),(R (R (R Z2907 u88 88) u116 116) u128 128)⟩⟩,⟨⟨(R (R Z273 u22 22) u38 38),(R (R Z4264 u22 22) u86 86),(R (R Z273 u22 22) u38 38),(R (R Z273 u22 22) u38 38)⟩,⟨Z1190,(R (R Z5325 u22 22) u86 86),Z1190,Z1190⟩,⟨(R (R u106 (R Z2187 u98 98) 106) u122 122),Z6980,(R (R u106 (R Z2187 u98 98) 106) u122 122),(R (R u106 (R Z2187 u98 98) 106) u122 122)⟩,⟨Z3175,(R (R Z7749 u98 98) u108 108),Z3175,Z3175⟩⟩,⟨⟨(R u26 Z471 26),(R Z4747 u76 76),(R u26 Z471 26),(R u26 Z471 26)⟩,⟨Z1404,Z5504,Z1404,Z1404⟩,⟨(R u63 (R u15 Z2417 15) 63),Z7186,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,Z3392⟩,⟨⟨Z705,(R Z4918 u76 76),Z705,Z705⟩,⟨Z1606,(R Z6214 u108 108),Z1606,Z1606⟩,⟨(R (R Z2671 u20 20) u36 36),(R Z7340 u116 116),(R (R Z2671 u20 20) u36 36),(R (R Z2671 u20 20) u36 36)⟩,Z3618⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3874,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z950,Z5190,Z950,Z950⟩,⟨Z2025,Z6768,Z2025,Z2025⟩,⟨(R u63 Z3024 63),(R (R Z7611 u58 58) u122 122),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u79 Z334 79),(R (R Z4298 u22 22) u86 86),(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1280,(R (R Z5365 u22 22) u86 86),Z1280,Z1280⟩,⟨Z2249,(R Z7031 u116 116),Z2249,Z2249⟩,⟨(R (R Z3229 u122 122) u128 128),Z7821,(R (R Z3229 u122 122) u128 128),(R (R Z3229 u122 122) u128 128)⟩⟩,⟨⟨(R u79 Z555 79),(R Z4781 u20 20),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1464,Z5748,Z1464,Z1464⟩,⟨(R (R Z2503 u108 108) u128 128),(R Z7228 u98 98),(R (R Z2503 u108 108) u128 128),(R (R Z2503 u108 108) u128 128)⟩,Z3458⟩,⟨⟨(R u15 Z726 15),(R (R (R Z4947 u22 22) u76 76) u86 86),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z6346 u58 58) u122 122),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2743 113),(R (R Z7382 u58 58) u122 122),(R u113 Z2743 113),(R u113 Z2743 113)⟩,Z3665⟩⟩,⟨⟨⟨(R (R Z165 u20 20) u36 36),Z4038,(R (R Z165 u20 20) u36 36),(R (R Z165 u20 20) u36 36)⟩,⟨(R (R Z1021 u88 88) u116 116),(R Z5220 u20 20),(R (R Z1021 u88 88) u116 116),(R (R Z1021 u88 88) u116 116)⟩,⟨(R u100 Z2061 100),(R (R Z6843 u98 98) u108 108),(R u100 Z2061 100),(R u100 Z2061 100)⟩,⟨Z3071,(R Z7668 u108 108),Z3071,Z3071⟩⟩,⟨⟨Z372,Z4446,Z372,Z372⟩,⟨(R (R u26 Z1310 26) u58 58),(R (R Z5407 u22 22) u86 86),(R (R u26 Z1310 26) u58 58),(R (R u26 Z1310 26) u58 58)⟩,⟨Z2343,(R Z7083 u88 88),Z2343,Z2343⟩,(R u127 Z3261 127)⟩,⟨⟨(R u15 Z621 15),Z4809,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1495,(R (R Z6026 u58 58) u122 122),Z1495,Z1495⟩,⟨(R u113 Z2536 113),(R Z7250 u98 98),(R u113 Z2536 113),(R u113 Z2536 113)⟩,Z3506⟩,⟨⟨(R u79 Z749 79),(R Z5008 u76 76),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u100 Z1799 100),(R (R Z6447 u58 58) u122 122),(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨(R u102 Z2791 102),(R (R Z7443 u58 58) u122 122),(R u102 Z2791 102),(R u102 Z2791 102)⟩,Z3722⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3774,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u79 Z787 79),(R (R Z5076 u22 22) u86 86),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R u102 Z1907 102),(R (R Z6628 u58 58) u122 122),(R u102 Z1907 102),(R u102 Z1907 102)⟩,⟨Z2866,(R Z7508 u88 88),Z2866,Z2866⟩⟩,⟨⟨(R u65 Z227 65),(R Z4194 u20 20),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1142,(R Z5308 u20 20),Z1142,Z1142⟩,⟨(R u106 Z2112 106),(R (R Z6916 u58 58) u122 122),(R u106 Z2112 106),(R u106 Z2112 106)⟩,⟨(R u63 Z3139 63),(R Z7723 u108 108),(R u63 Z3139 63),(R u63 Z3139 63)⟩⟩,⟨⟨(R u65 Z437 65),Z4710,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1382,Z5460,Z1382,Z1382⟩,⟨Z2384,(R Z7155 u116 116),Z2384,Z2384⟩,Z3327⟩,⟨⟨Z689,Z4895,Z689,Z689⟩,⟨(R (R Z1548 u86 86) u90 90),(R Z6178 u88 88),(R (R Z1548 u86 86) u90 90),(R (R Z1548 u86 86) u90 90)⟩,⟨(R u49 Z2610 49),Z7288,(R u49 Z2610 49),(R u49 Z2610 49)⟩,Z3578⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3831,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R (R Z911 u86 86) u90 90),Z5136,(R (R Z911 u86 86) u90 90),(R (R Z911 u86 86) u90 90)⟩,⟨(R u102 (R Z1975 u98 98) 102),(R (R Z6730 u58 58) u122 122),(R u102 (R Z1975 u98 98) 102),(R u102 (R Z1975 u98 98) 102)⟩,⟨Z2912,(R (R (R Z7545 u58 58) u88 88) u122 122),Z2912,Z2912⟩⟩,⟨⟨Z284,(R (R Z4270 u22 22) u86 86),Z284,Z284⟩,⟨(R (R Z1203 u20 20) u22 22),(R (R Z5344 u22 22) u86 86),(R (R Z1203 u20 20) u22 22),(R (R Z1203 u20 20) u22 22)⟩,⟨Z2198,(R Z6987 u108 108),Z2198,Z2198⟩,⟨(R Z3198 u58 58),(R (R (R Z7760 u98 98) u108 108) u116 116),(R Z3198 u58 58),(R Z3198 u58 58)⟩⟩,⟨⟨(R u106 Z503 106),(R (R Z4752 u22 22) u86 86),(R u106 Z503 106),(R u106 Z503 106)⟩,⟨Z1413,Z5606,Z1413,Z1413⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z7199 u116 116),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,Z3417⟩,⟨⟨Z710,(R (R Z4922 u20 20) u76 76),Z710,Z710⟩,⟨Z1628,(R (R Z6230 u58 58) u122 122),Z1628,Z1628⟩,⟨(R u49 Z2701 49),Z7345,(R u49 Z2701 49),(R u49 Z2701 49)⟩,Z3633⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3880,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z961,(R (R (R Z5197 u20 20) u22 22) u86 86),Z961,Z961⟩,⟨Z2030,(R (R (R Z6805 u58 58) u88 88) u122 122),Z2030,Z2030⟩,⟨(R u63 Z3036 63),(R (R (R Z7626 u58 58) u108 108) u122 122),(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨(R u79 Z343 79),(R (R Z4304 u22 22) u86 86),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R Z1286 u90 90),(R (R Z5370 u22 22) u86 86),(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨Z2295,(R Z7043 u98 98),Z2295,Z2295⟩,⟨(R u63 Z3237 63),(R (R (R Z7831 u58 58) u116 116) u122 122),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨Z567,(R (R Z4787 u22 22) u86 86),Z567,Z567⟩,⟨Z1468,Z5835,Z1468,Z1468⟩,⟨(R u49 Z2510 49),(R Z7235 u116 116),(R u49 Z2510 49),(R u49 Z2510 49)⟩,Z3464⟩,⟨⟨(R u15 Z732 15),(R (R (R Z4951 u22 22) u76 76) u86 86),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R (R (R Z1733 u36 36) u38 38) u42 42),(R Z6355 u88 88),(R (R (R Z1733 u36 36) u38 38) u42 42),(R (R (R Z1733 u36 36) u38 38) u42 42)⟩,⟨Z2753,(R (R (R Z7396 u58 58) u116 116) u122 122),Z2753,Z2753⟩,Z3682⟩⟩,⟨⟨⟨(R u100 Z177 100),(R (R (R Z4059 u22 22) u76 76) u86 86),(R u100 Z177 100),(R u100 Z177 100)⟩,⟨(R Z1046 u22 22),(R Z5245 u20 20),(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨(R u102 (R u100 Z2067 100) 102),Z6867,(R u102 (R u100 Z2067 100) 102),(R u102 (R u100 Z2067 100) 102)⟩,⟨(R Z3093 u58 58),(R (R Z7679 u108 108) u116 116),(R Z3093 u58 58),(R Z3093 u58 58)⟩⟩,⟨⟨Z378,Z4470,Z378,Z378⟩,⟨Z1343,(R (R Z5411 u22 22) u86 86),Z1343,Z1343⟩,⟨Z2348,(R (R (R Z7094 u58 58) u88 88) u122 122),Z2348,Z2348⟩,(R u63 Z3267 63)⟩,⟨⟨(R u15 Z632 15),Z4827,(R u15 Z632 15),(R u15 Z632 15)⟩,⟨Z1500,Z6036,Z1500,Z1500⟩,⟨Z2541,(R Z7255 u98 98),Z2541,Z2541⟩,Z3524⟩,⟨⟨(R u79 Z753 79),(R Z5033 u76 76),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R (R (R u100 (R Z1865 u98 98) 100) u108 108) u116 116),Z6466,(R (R (R u100 (R Z1865 u98 98) 100) u108 108) u116 116),(R (R (R u100 (R Z1865 u98 98) 100) u108 108) u116 116)⟩,⟨Z2806,(R (R Z7450 u98 98) u116 116),Z2806,Z2806⟩,Z3739⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29566 ok29566)
