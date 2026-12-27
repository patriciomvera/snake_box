import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1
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
private def s37277 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3277139) (lf 1098979473543856140) (lf 57349)) (node (lf 160532187676676) (lf 10469408796) (lf 134153975431242) (lf 160532187676676)) (node (lf 14497161412) (lf 109964048367680) (lf 14497161412) (lf 14497161412)) (node (lf 16040714415) (lf 882810541734133802) (lf 16040714415) (lf 16040714415))) (node (node (lf 11476885643) (lf 10939924496) (lf 8117414150532183326740) (lf 11476885643)) (node (lf 8781505959233624260750) (lf 109963377033260) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 12544200349672429731908) (lf 1117015866312949856) (lf 12544200349672429731908) (lf 12544200349672429731908)) (node (lf 1121531563521802424) (lf 1004423675799896124) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 46732801187861) (lf 123158725419104) (lf 1098981674580410410) (lf 46732801187861)) (node (lf 66524816023605) (lf 864786790262145070) (lf 66524816023605) (lf 66524816023605)) (node (lf 68725987057749) (lf 9150593986731289870426) (lf 68725987057749) (lf 68725987057749)) (node (lf 2056431) (lf 1062968266563772504) (lf 2056431) (lf 2056431))) (node (node (lf 103914386186389) (lf 864770298930003984) (lf 1098987173078155320) (lf 103914386186389)) (node (lf 138551351550108) (lf 981897974504865844) (lf 138551351550108) (lf 138551351550108)) (node (lf 134156258156740) (lf 105012756545548) (lf 134156258156740) (lf 134156258156740)) (node (lf 3227941) (lf 134152767078408) (lf 3227941) (lf 3227941)))) (node (node (node (lf 1335443) (lf 3440993) (lf 909804097522712588) (lf 1335443)) (node (lf 12282290311) (lf 8265006121918684200988) (lf 12282290311) (lf 12282290311)) (node (lf 1053962173196812426) (lf 8265069192104676802624) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 16577880275) (lf 1004403883919212594) (lf 16577880275) (lf 16577880275))) (node (node (lf 702640716170477700) (lf 1134996726765027356) (lf 1098997066267033620) (lf 702640716170477700)) (node (lf 32439284424723) (lf 105558753935404) (lf 32439284424723) (lf 32439284424723)) (node (lf 135804116164807) (lf 16643981396) (lf 135804116164807) (lf 135804116164807)) (node (lf 16846250171) (lf 107764958167108) (lf 16846250171) (lf 16846250171))) (node (node (lf 12282159251) (lf 1135039058432458864) (lf 1062942977796407338) (lf 12282159251)) (node (lf 94905178124558541550665770) (lf 11677630510) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 794719) (lf 105015306240008) (lf 794719) (lf 794719)) (node (lf 8658034753) (lf 134156257165407) (lf 8658034753) (lf 8658034753))) (node (node (lf 8117288054694580748428) (lf 113259361976336) (lf 8117450201319434911804) (lf 8117288054694580748428)) (node (lf 141300197728441) (lf 1135039055815114804) (lf 141300197728441) (lf 141300197728441)) (node (lf 1621361843598311524) (lf 1004406080929234964) (lf 1621361843598311524) (lf 1621361843598311524)) (node (lf 3506479) (lf 111057654333448) (lf 3506479) (lf 3506479)))) (node (node (node (lf 13221666949) (lf 3309933) (lf 6567788569145960087572) (lf 13221666949)) (node (lf 129204361715851) (lf 131951865233436) (lf 129204361715851) (lf 129204361715851)) (node (lf 7584096273) (lf 9150593972437638709312) (lf 7584096273) (lf 7584096273)) (node (lf 8121147495) (lf 122607492726834) (lf 8121147495) (lf 8121147495))) (node (node (lf 13892722831) (lf 138549404860460) (lf 7231970444888118886438) (lf 13892722831)) (node (lf 33538661834773) (lf 13825065004) (lf 33538661834773) (lf 33538661834773)) (node (lf 136903762043081) (lf 981897974504915022) (lf 136903762043081) (lf 136903762043081)) (node (lf 139105067180221) (lf 134153707708486) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 118759605141654) (lf 927820693310373904) (lf 1098981675117281330) (lf 118759605141654)) (node (lf 9224227823600260169882) (lf 12482723892) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1153045214564941984) (lf 12818645000) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 3195139) (lf 846758097832804360) (lf 3195139) (lf 3195139))) (node (node (lf 1564833) (lf 1008885487811330064) (lf 8707836083671761879100) (lf 1564833)) (node (lf 1459212463387459588) (lf 7896134305132256542774) (lf 1459212463387459588) (lf 1459212463387459588)) (node (lf 9224444023324234301610) (lf 1062972117538930708) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3522875) (lf 6936642381429482881036) (lf 3522875) (lf 3522875)))) (node (node (node (lf 1188959098322862084) (lf 3359103) (lf 801722104512135188) (lf 1188959098322862084)) (node (lf 59927477723149) (lf 819750793317302316) (lf 59927477723149) (lf 59927477723149)) (node (lf 133605092909203) (lf 1080977173689270350) (lf 133605092909203) (lf 133605092909203)) (node (lf 13872528070710259417176) (lf 122607895380024) (lf 13872528070710259417176) (lf 13872528070710259417176))) (node (node (lf 3422724115) (lf 927843788759089210) (lf 6936777505910978658346) (lf 3422724115)) (node (lf 101717107957911) (lf 131948912214060) (lf 101717107957911) (lf 101717107957911)) (node (lf 121510733373595) (lf 1117010363385823316) (lf 121510733373595) (lf 121510733373595)) (node (lf 9335178535360133824700) (lf 972892981051457618) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 14698373275) (lf 79170474770448) (lf 7231970454783723536440) (lf 14698373275)) (node (lf 68723839311917) (lf 13422460980) (lf 68723839311917) (lf 68723839311917)) (node (lf 1892515) (lf 1004403881369075724) (lf 1892515) (lf 1892515)) (node (lf 3293453) (lf 846774590507466760) (lf 3293453) (lf 3293453))) (node (node (lf 6509830161) (lf 837755296490553372) (lf 1062957271447568452) (lf 6509830161)) (node (lf 127007486189767) (lf 8043645209526441345082) (lf 127007486189767) (lf 127007486189767)) (node (lf 131957302051044) (lf 1004418176765280294) (lf 131957302051044) (lf 131957302051044)) (node (lf 3162439) (lf 6789167508031340363788) (lf 3162439) (lf 3162439))))) (node (node (node (node (lf 90119) (lf 3539285) (lf 7748479264659274694668) (lf 90119)) (node (lf 1315106070263595012) (lf 900819991501651996) (lf 1098999269451071570) (lf 1315106070263595012)) (node (lf 58829174300683) (lf 1080973874617516096) (lf 58829174300683) (lf 58829174300683)) (node (lf 7584194665) (lf 1004413778987139114) (lf 7584194665) (lf 7584194665))) (node (node (lf 1155085) (lf 1116982327450206224) (lf 7748515297854340235284) (lf 1155085)) (node (lf 12953444497) (lf 1080963973643681836) (lf 12953444497) (lf 12953444497)) (node (lf 48934106587207) (lf 1135043458961997944) (lf 48934106587207) (lf 48934106587207)) (node (lf 8389615707) (lf 1062972120223285308) (lf 8389615707) (lf 8389615707))) (node (node (lf 83418980840616371454885892) (lf 15033720928) (lf 7748524317148222898218) (lf 83418980840616371454885892)) (node (lf 12953526455) (lf 1008901980485484590) (lf 12953526455) (lf 12953526455)) (node (lf 12839492372788973043740) (lf 9298240000213807661152) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 2023647) (lf 134155385634904) (lf 2023647) (lf 2023647))) (node (node (lf 121508719730843) (lf 8855301925681393827856) (lf 1098993770148020280) (lf 121508719730843)) (node (lf 516143) (lf 117653516222516) (lf 516143) (lf 516143)) (node (lf 7047274567) (lf 1062972117002059788) (lf 7047274567) (lf 7047274567)) (node (lf 3162407) (lf 990895278289027080) (lf 3162407) (lf 3162407)))) (node (node (node (lf 872488965) (lf 3162467) (lf 8707809035685718540300) (lf 872488965)) (node (lf 1515687) (lf 927851484870721564) (lf 1515687) (lf 1515687)) (node (lf 131405532717255) (lf 981890277923520576) (lf 131405532717255) (lf 131405532717255)) (node (lf 16309182643) (lf 1004410480989077554) (lf 16309182643) (lf 16309182643))) (node (node (lf 85771370446980) (lf 100060054863916) (lf 1062930883168501780) (lf 85771370446980)) (node (lf 102816619585683) (lf 1080969471201902636) (lf 102816619585683) (lf 102816619585683)) (node (lf 9076798002144061571222) (lf 136353804124246) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 68727732019261) (lf 1062957271447494724) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 14429905047) (lf 85771570872336) (lf 7231952437086679138354) (lf 14429905047)) (node (lf 103916399648923) (lf 9150548926545760272430) (lf 103916399648923) (lf 103916399648923)) (node (lf 1843423) (lf 122608163454984) (lf 1843423) (lf 1843423)) (node (lf 17249050865) (lf 765688905285599240) (lf 17249050865) (lf 17249050865))) (node (node (lf 8117414157133615890572) (lf 123154966773776) (lf 8117459208518689669180) (lf 8117414157133615890572)) (node (lf 17248559289) (lf 864791189650931766) (lf 17248559289) (lf 17248559289)) (node (lf 7315742795) (lf 1004411578487455764) (lf 7315742795) (lf 7315742795)) (node (lf 3375413) (lf 1062964968028782600) (lf 3375413) (lf 3375413)))) (node (node (node (lf 1543577607) (lf 3252619) (lf 8707610881700160389140) (lf 1543577607)) (node (lf 1053937981793255562) (lf 8265069172313467502620) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 1728595) (lf 13826064462) (lf 1728595) (lf 1728595)) (node (lf 16712130803) (lf 134152364744754) (lf 16712130803) (lf 16712130803))) (node (node (lf 13892706439) (lf 1335348) (lf 1098981674311974950) (lf 13892706439)) (node (lf 4094074901) (lf 15033172012) (lf 4094074901) (lf 4094074901)) (node (lf 15101272265) (lf 8265105228598277226574) (lf 15101272265) (lf 15101272265)) (node (lf 141304224719037) (lf 972888583004946506) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 3959660571) (lf 1116971880478507024) (lf 1098987172675502130) (lf 3959660571)) (node (lf 35738222026781) (lf 1135009369000722484) (lf 35738222026781) (lf 35738222026781)) (node (lf 876647) (lf 16376127496) (lf 876647) (lf 876647)) (node (lf 3293443) (lf 990873288056143880) (lf 3293443) (lf 3293443))) (node (node (lf 1564827) (lf 8265105194513416765456) (lf 1098999267974676540) (lf 1564827)) (node (lf 125907571875973) (lf 1008906378532257846) (lf 125907571875973) (lf 125907571875973)) (node (lf 68727060930605) (lf 1004396186532397094) (lf 68727060930605) (lf 68727060930605)) (node (lf 3408193) (lf 8707529812508821061644) (lf 3408193) (lf 3408193)))) (node (node (node (lf 1138699) (lf 3539327) (lf 7231952420594004721684) (lf 1138699)) (node (lf 11142328850567594852390) (lf 102258474123308) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 1089990970752647314) (lf 123158724870228) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 113643749955258445145505848) (lf 134155385372728) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 10403094675) (lf 1116994973108994106) (lf 7453313361573549899818) (lf 10403094675)) (node (lf 135801968418983) (lf 1080981565829988396) (lf 135801968418983) (lf 135801968418983)) (node (lf 9224371956933029675210) (lf 1117012562409111636) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 1056879) (lf 122609640210514) (lf 1056879) (lf 1056879))) (node (node (lf 33537319477269) (lf 7084369458605781860368) (lf 7969840217733447778360) (lf 33537319477269)) (node (lf 68723570810909) (lf 131954818023476) (lf 68723570810909) (lf 68723570810909)) (node (lf 1990819) (lf 1004410478438940684) (lf 1990819) (lf 1990819)) (node (lf 3293461) (lf 990889780730806280) (lf 3293461) (lf 3293461))) (node (node (lf 12953329821) (lf 85767544471580) (lf 1098989373040967750) (lf 12953329821)) (node (lf 127008023109831) (lf 109963645714490) (lf 127008023109831) (lf 127008023109831)) (node (lf 1957999) (lf 105014501376038) (lf 1957999) (lf 1957999)) (node (lf 3342663) (lf 7969759128750899150860) (lf 3342663) (lf 3342663))))) (node (node (node (node (lf 1138821) (lf 3490135) (lf 8707709956493916209164) (lf 1138821)) (node (lf 56628003266567) (lf 900822190524940316) (lf 990910672257384536) (lf 56628003266567)) (node (lf 12175328513094792527882) (lf 12885590080) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 140753663541484) (lf 1004421475568648234) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 80999653353768227677749252) (lf 819744752848519196) (lf 1098986071150592020) (lf 80999653353768227677749252)) (node (lf 16174817425) (lf 102260219002924) (lf 16174817425) (lf 16174817425)) (node (lf 103367511432038939215052822) (lf 123159127523406) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 8255135803) (lf 891820491177246788) (lf 8255135803) (lf 8255135803))) (node (node (lf 1237015) (lf 16644595832) (lf 8117513241818613563434) (lf 1237015)) (node (lf 16711622839) (lf 837765193840148526) (lf 16711622839) (lf 16711622839)) (node (lf 139103322218653) (lf 14966128703) (lf 139103322218653) (lf 139103322218653)) (node (lf 9445859000902036996286) (lf 134155183317084) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 103914654638221) (lf 927851484065415184) (lf 1098997068682952760) (lf 103914654638221)) (node (lf 1564847) (lf 138546787287092) (lf 1564847) (lf 1564847)) (node (lf 16040911047) (lf 860278798225293332) (lf 16040911047) (lf 16040911047)) (node (lf 3162411) (lf 945863679390810120) (lf 3162411) (lf 3162411)))) (node (node (node (lf 1409392645) (lf 3178857) (lf 8707836057283482812428) (lf 1409392645)) (node (lf 58827026571307) (lf 1080973872201596956) (lf 58827026571307) (lf 58827026571307)) (node (lf 1071978770998051014) (lf 1135012667535818816) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 1135043461982863588) (lf 1004413779524010034) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 3154255887) (lf 1335340) (lf 8707628905994274553894) (lf 3154255887)) (node (lf 837769598262853778) (lf 113263120072748) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 53332287348821) (lf 138553095848026) (lf 53332287348821) (lf 53332287348821)) (node (lf 14020102025499227422780) (lf 134155385471044) (lf 14020102025499227422780) (lf 14020102025499227422780))) (node (node (lf 12416458901) (lf 8264843985735028801552) (lf 828760194950823986) (lf 12416458901)) (node (lf 102816351084699) (lf 109963377033268) (lf 102816351084699) (lf 102816351084699)) (node (lf 1843297) (lf 122608834625544) (lf 1843297) (lf 1843297)) (node (lf 17249018081) (lf 882782497342062600) (lf 17249018081) (lf 17249018081))) (node (node (lf 221207) (lf 927820693713305616) (lf 909830485801779260) (lf 221207)) (node (lf 614467) (lf 109963377279030) (lf 614467) (lf 614467)) (node (lf 16846266603) (lf 1004418175557320724) (lf 16846266603) (lf 16846266603)) (node (lf 3424567) (lf 1062970465587003400) (lf 3424567) (lf 3424567)))) (node (node (node (lf 4765048839) (lf 3506553) (lf 8117333085738890510356) (lf 4765048839)) (node (lf 3020251149) (lf 1080949679992766492) (lf 3020251149) (lf 3020251149)) (node (lf 63228026200147) (lf 15034024032) (lf 63228026200147) (lf 63228026200147)) (node (lf 16577880279) (lf 882810542673657912) (lf 16577880279) (lf 16577880279))) (node (node (lf 1140973577) (lf 837769597188259894) (lf 8707755006783841157158) (lf 1140973577)) (node (lf 30239992635415) (lf 113255335444524) (lf 30239992635415) (lf 30239992635415)) (node (lf 1794139) (lf 9150593980134220103758) (lf 1794139) (lf 1794139)) (node (lf 139104664527069) (lf 111057654505546) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 10537361555) (lf 900815592649768976) (lf 972875383026942002) (lf 10537361555)) (node (lf 68723570860085) (lf 105558753935412) (lf 68723570860085) (lf 68723570860085)) (node (lf 13060808272824844976194) (lf 1004384090159480844) (lf 13060808272824844976194) (lf 13060808272824844976194)) (node (lf 3178761) (lf 1062940778772611080) (lf 3178761) (lf 3178761))) (node (node (lf 1826967) (lf 9298140877041540218896) (lf 8117477227315245695044) (lf 1826967)) (node (lf 1026930679425286276) (lf 9150548930943806783542) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 13429734148749317144620) (lf 1004403883113906214) (lf 13429734148749317144620) (lf 13429734148749317144620)) (node (lf 3522881) (lf 6789149493632830849036) (lf 3522881) (lf 3522881)))) (node (node (node (lf 5033385995) (lf 734172510832263184) (lf 8117396136133673811988) (lf 5033385995)) (node (lf 11745452199) (lf 113254932578348) (lf 11745452199) (lf 11745452199)) (node (lf 48933972369429) (lf 1008923977697722454) (lf 48933972369429) (lf 48933972369429)) (node (lf 136905775325369) (lf 1004411581171810364) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 14161207443) (lf 981890282822516800) (lf 1098979475557122090) (lf 14161207443)) (node (lf 9076653869361651925158) (lf 1117012562409111596) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 9224371956382669815962) (lf 1135039055815114836) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 974943) (lf 134154513014866) (lf 974943) (lf 974943))) (node (node (lf 51131384569869) (lf 7896026197850478526480) (lf 1098981675519934520) (lf 51131384569869)) (node (lf 139101174472891) (lf 14362001460) (lf 139101174472891) (lf 139101174472891)) (node (lf 7047258181) (lf 1004413776973873164) (lf 7047258181) (lf 7047258181)) (node (lf 3490077) (lf 882806686598234120) (lf 3490077) (lf 3490077))) (node (node (lf 1843361) (lf 1080949679992438812) (lf 1098999268645765190) (lf 1843361)) (node (lf 8486430125394151096454) (lf 12482936890) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 16175194347) (lf 134153237741606) (lf 16175194347) (lf 16175194347)) (node (lf 3342667) (lf 1098971776962347020) (lf 3342667) (lf 3342667))))) (node (node (node (node (lf 1204359) (lf 3244381) (lf 8707745985290935238668) (lf 1204359)) (node (lf 1324114369164140550) (lf 105563585773596) (lf 1062970465587101788) (lf 1324114369164140550)) (node (lf 129206509461643) (lf 131954281152576) (lf 129206509461643) (lf 129206509461643)) (node (lf 16577896691) (lf 122606955855914) (lf 16577896691) (lf 16577896691))) (node (node (lf 9887652997285959254020) (lf 981874339434151964) (lf 945837292588253204) (lf 9887652997285959254020)) (node (lf 30240126951443) (lf 1135009369000722476) (lf 30240126951443) (lf 30240126951443)) (node (lf 119311441748119) (lf 14362001492) (lf 119311441748119) (lf 119311441748119)) (node (lf 16980598971) (lf 1004413780731969604) (lf 16980598971) (lf 16980598971))) (node (node (lf 1237139) (lf 1080983768276009050) (lf 8707836073776157229098) (lf 1237139)) (node (lf 2039993) (lf 927851486078681134) (lf 2039993) (lf 2039993)) (node (lf 1135030266232520860) (lf 122605478772744) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 8658067553) (lf 16376127592) (lf 8658067553) (lf 8658067553))) (node (node (lf 121506572181645) (lf 1008916277358231568) (lf 134152767471672) (lf 121506572181645)) (node (lf 96718788228421268288241696) (lf 1080983764853276724) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 15503777959) (lf 860285395295158292) (lf 15503777959) (lf 15503777959)) (node (lf 3457325) (lf 134153572483080) (lf 3457325) (lf 3457325)))) (node (node (node (lf 4630683653) (lf 3342697) (lf 1098999264753451020) (lf 4630683653)) (node (lf 10994736874783114616842) (lf 10469670940) (lf 10994736874783114616842) (lf 10994736874783114616842)) (node (lf 8781650092016033906830) (lf 8265123235300205346880) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 138554908754148) (lf 1004421476105519154) (lf 138554908754148) (lf 138554908754148))) (node (node (lf 5301985295) (lf 123156241842220) (lf 7969795171841569341478) (lf 5301985295)) (node (lf 8929061901273685835922) (lf 123158724870188) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 1549304248956297302) (lf 136355548954736) (lf 1549304248956297302) (lf 1549304248956297302)) (node (lf 139105067245805) (lf 1004423676470984774) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 101165808402580) (lf 819734300642869264) (lf 7969840214434912895026) (lf 101165808402580)) (node (lf 7010609527555859234970) (lf 1080963973643681844) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 123709890961569) (lf 118760074313736) (lf 123709890961569) (lf 123709890961569)) (node (lf 17248821441) (lf 1062926485121237000) (lf 17248821441) (lf 17248821441))) (node (node (lf 86441664369572614215221262) (lf 9150512881256066826256) (lf 8117513251714218213436) (lf 86441664369572614215221262)) (node (lf 1663171) (lf 12214501430) (lf 1663171) (lf 1663171)) (node (lf 16040943787) (lf 105013293416468) (lf 16040943787) (lf 16040943787)) (node (lf 3359035) (lf 134156257165320) (lf 3359035) (lf 3359035)))) (node (node (node (lf 13355901063) (lf 3375485) (lf 7231925398996240449556) (lf 13355901063)) (node (lf 59926403964941) (lf 8855446047466539712540) (lf 59926403964941) (lf 59926403964941)) (node (lf 102158438002440724053245970) (lf 113263120121934) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 16577650871) (lf 1004413779926663224) (lf 16577650871) (lf 16577650871))) (node (node (lf 9731956877) (lf 1135007172595253302) (lf 1098999266498281510) (lf 9731956877)) (node (lf 93696104730989123407855654) (lf 1135020364117164076) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 121510733439179) (lf 9298276019115222040654) (lf 121510733439179) (lf 121510733439179)) (node (lf 9445872513900345131228) (lf 1062972121162809418) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 12550627475) (lf 864770297587728400) (lf 1098999267303587890) (lf 12550627475)) (node (lf 35738221977645) (lf 1080969471201902644) (lf 35738221977645) (lf 35738221977645)) (node (lf 1876163) (lf 1004396184787566604) (lf 1876163) (lf 1876163)) (node (lf 3293449) (lf 93465468026888) (lf 3293449) (lf 3293449))) (node (node (lf 2214830097) (lf 9150666003643397701648) (lf 972885278631592004) (lf 2214830097)) (node (lf 12027664488512300269574) (lf 9298276005921082507318) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 139104396091627) (lf 1004410480183771174) (lf 139104396091627) (lf 139104396091627)) (node (lf 3227973) (lf 8117315066942334484492) (lf 3227973) (lf 3227973)))) (node (node (node (lf 11476770955) (lf 837759150552727568) (lf 7231970434992514236436) (lf 11476770955)) (node (lf 16040452263) (lf 131948911951916) (lf 16040452263) (lf 16040452263)) (node (lf 51133264076869) (lf 1008926176720978010) (lf 51133264076869) (lf 51133264076869)) (node (lf 141303956054201) (lf 1004418178241675324) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 7748434236364146507923) (lf 1638563) (lf 7969840210036866383914) (lf 7748434236364146507923)) (node (lf 1515577) (lf 1135030259721961516) (lf 1515577) (lf 1515577)) (node (lf 53332555816989) (lf 8855446079352376918102) (lf 53332555816989) (lf 53332555816989)) (node (lf 2105583) (lf 1004423677678944344) (lf 2105583) (lf 2105583))) (node (node (lf 85837127663781805736280076) (lf 837748701165731856) (lf 882806689014251576) (lf 85837127663781805736280076)) (node (lf 138551351550138) (lf 16643981364) (lf 138551351550138) (lf 138551351550138)) (node (lf 827461) (lf 972882532268441612) (lf 827461) (lf 827461)) (node (lf 3440927) (lf 972878680487821320) (lf 3440927) (lf 3440927))) (node (node (lf 1400995) (lf 819740897712701468) (lf 8707809069770579001418) (lf 1400995)) (node (lf 118760746303684) (lf 138550948364346) (lf 118760746303684) (lf 118760746303684)) (node (lf 16040943823) (lf 860288695306485802) (lf 16040943823) (lf 16040943823)) (node (lf 3293521) (lf 6936804511016068513804) (lf 3293521) (lf 3293521)))))) (node (node (node (node (node (lf 90117) (lf 3391829) (lf 7231970430594467725324) (lf 90117)) (node (lf 160535408967724) (lf 85767544537116) (lf 1099008065007353930) (lf 160535408967724)) (node (lf 1663051) (lf 963880284305670208) (lf 1663051) (lf 1663051)) (node (lf 8855513644349823500462) (lf 1004410480452206634) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 13624369291) (lf 981874338628845584) (lf 846758100785922068) (lf 13624369291)) (node (lf 1581231) (lf 12214255660) (lf 1581231) (lf 1581231)) (node (lf 12544200349672429731860) (lf 1135030264822464608) (lf 12544200349672429731860) (lf 12544200349672429731860)) (node (lf 1153058410315055288) (lf 105015977771068) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 10182836931262867980292) (lf 131954818441328) (lf 8117450191423830261802) (lf 10182836931262867980292)) (node (lf 1405158271937331252) (lf 109962840145966) (lf 1405158271937331252) (lf 1405158271937331252)) (node (lf 53332555767837) (lf 9298239996915272777818) (lf 53332555767837) (lf 53332555767837)) (node (lf 2056415) (lf 1062972122102333528) (lf 2056415) (lf 2056415))) (node (node (lf 121506572230805) (lf 7896071233846752313360) (lf 7969903268128231079992) (lf 121506572230805)) (node (lf 532543) (lf 1008919572671742004) (lf 532543) (lf 532543)) (node (lf 1892455) (lf 122604942589964) (lf 1892455) (lf 1892455)) (node (lf 3260709) (lf 882808885621522440) (lf 3260709) (lf 3260709)))) (node (node (node (lf 1597587) (lf 3490145) (lf 1098989369148653580) (lf 1597587)) (node (lf 15503646887) (lf 8855301932278463594524) (lf 15503646887) (lf 15503646887)) (node (lf 8634058124478159274122) (lf 8855365002464456196160) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16577880243) (lf 860290894866645042) (lf 16577880243) (lf 16577880243))) (node (node (lf 702640716170477700) (lf 10939170860) (lf 990873288862040084) (lf 702640716170477700)) (node (lf 63225878470707) (lf 963875879145439276) (lf 63225878470707) (lf 63225878470707)) (node (lf 135804116066455) (lf 16912449620) (lf 135804116066455) (lf 135804116066455)) (node (lf 16846119099) (lf 107759119622212) (lf 16846119099) (lf 16846119099))) (node (node (lf 14429642899) (lf 1135043456478969976) (lf 134151827947562) (lf 14429642899)) (node (lf 94905178124558541550665754) (lf 119858445107246) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 778331) (lf 122607492284424) (lf 778331) (lf 778331)) (node (lf 8657969217) (lf 134156258107500) (lf 8657969217) (lf 8657969217))) (node (node (lf 8117414157133615939732) (lf 9664364560) (lf 882808888037507132) (lf 8117414157133615939732)) (node (lf 12953559201) (lf 102266795671606) (lf 12953559201) (lf 12953559201)) (node (lf 1621361844068098150) (lf 882810540257738772) (lf 1621361844068098150) (lf 1621361844068098150)) (node (lf 3522863) (lf 134153975185416) (lf 3522863) (lf 3522863)))) (node (node (node (lf 107762072780933) (lf 3342701) (lf 6789149498030877360148) (lf 107762072780933)) (node (lf 129205167022219) (lf 136349911810076) (lf 129205167022219) (lf 129205167022219)) (node (lf 184725470445646) (lf 9298167925027583557696) (lf 184725470445646) (lf 184725470445646)) (node (lf 8121147479) (lf 1062954527366152242) (lf 8121147479) (lf 8121147479))) (node (node (lf 11745222795) (lf 11678277678) (lf 7969840207837843128358) (lf 11745222795)) (node (lf 3557187605) (lf 688172) (lf 3557187605) (lf 3557187605)) (node (lf 14564384969) (lf 1008919572671791182) (lf 14564384969) (lf 14564384969)) (node (lf 139105067049149) (lf 134153706922054) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 118759605141652) (lf 79170474704912) (lf 8117450195821876772914) (lf 118759605141652)) (node (lf 1548349) (lf 102260219002932) (lf 1548349) (lf 1548349)) (node (lf 1153045214564909216) (lf 14966128648) (lf 1153045214564909216) (lf 1153045214564909216)) (node (lf 3219847) (lf 882786895388639240) (lf 3219847) (lf 3219847))) (node (node (lf 1826977) (lf 1080943082922999824) (lf 1098997068951388220) (lf 1826977)) (node (lf 1459221259480481796) (lf 8265069186607118663734) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 1941613) (lf 134153237594132) (lf 1941613) (lf 1941613)) (node (lf 3277117) (lf 7231790286609372577804) (lf 3277117) (lf 3277117)))) (node (node (node (lf 1188959098322862084) (lf 3383707) (lf 8707664924895688933396) (lf 1188959098322862084)) (node (lf 11068532865973856059404) (lf 837765192095219756) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 1089990970954113218) (lf 1117005970708299854) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 13872528070710259417144) (lf 1062954527768805432) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 5570207763) (lf 981886984287633466) (lf 1098976177022189610) (lf 5570207763)) (node (lf 135802102669491) (lf 136347495596076) (lf 135802102669491) (lf 135802102669491)) (node (lf 138003407855819) (lf 1135024762163740756) (lf 138003407855819) (lf 138003407855819)) (node (lf 9445872510601273245884) (lf 1004421478253002834) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 8043618171440365453450) (lf 1008885487811067920) (lf 7305757431078695960632) (lf 8043618171440365453450)) (node (lf 68723839311901) (lf 117661166649396) (lf 68723839311901) (lf 68723839311901)) (node (lf 1990891) (lf 860290892316508172) (lf 1990891) (lf 1990891)) (node (lf 3326221) (lf 882803388063301640) (lf 3326221) (lf 3326221))) (node (node (lf 6510092321) (lf 864776894657429532) (lf 134153572778052) (lf 6510092321)) (node (lf 113812943986823) (lf 8265006138411358617658) (lf 113812943986823) (lf 113812943986823)) (node (lf 138554573168874) (lf 972882534013272102) (lf 138554573168874) (lf 138554573168874)) (node (lf 3211591) (lf 6936741460621285212172) (lf 3211591) (lf 3211591))))) (node (node (node (node (lf 155655) (lf 3359063) (lf 7969840193544191967244) (lf 155655)) (node (lf 1368103) (lf 100066027552796) (lf 1062964968028962898) (lf 1368103)) (node (lf 58829979607051) (lf 1117002671636545600) (lf 58829979607051) (lf 58829979607051)) (node (lf 8657969257) (lf 945860936517435434) (lf 8657969257) (lf 8657969257))) (node (node (lf 24740957888523) (lf 1134996725959720976) (lf 8117450179329202356244) (lf 24740957888523)) (node (lf 1581201) (lf 864793387331960876) (lf 1581201) (lf 1581201)) (node (lf 65426781003847) (lf 13825114190) (lf 65426781003847) (lf 65426781003847)) (node (lf 8389615675) (lf 134153237921852) (lf 8389615675) (lf 8389615675))) (node (node (lf 10537312403) (lf 16107462768) (lf 8117459198623085019178) (lf 10537312403)) (node (lf 136902151184567) (lf 1135002771930906670) (lf 136902151184567) (lf 136902151184567)) (node (lf 139103322218715) (lf 9298276029010826690656) (lf 139103322218715) (lf 139103322218715)) (node (lf 2023615) (lf 122610311299164) (lf 2023615) (lf 2023615))) (node (node (lf 88521223348365) (lf 9150449830861283524624) (lf 8117540271112959230008) (lf 88521223348365)) (node (lf 1581247) (lf 119852807913524) (lf 1581247) (lf 1581247)) (node (lf 7047274535) (lf 134153237528588) (lf 7047274535) (lf 7047274535)) (node (lf 3211559) (lf 103361072824328) (lf 3211559) (lf 3211559)))) (node (node (node (lf 1409359877) (lf 3195235) (lf 1098993767195230220) (lf 1409359877)) (node (lf 1507494) (lf 109961632448540) (lf 1507494) (lf 1507494)) (node (lf 113813078204559) (lf 1008911876090396736) (lf 113813078204559) (lf 113813078204559)) (node (lf 9224480056519836713138) (lf 891817741525762098) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 85771571798148) (lf 102265520603180) (lf 134150351552532) (lf 85771571798148)) (node (lf 133603213631667) (lf 1116998268757737516) (lf 133603213631667) (lf 133603213631667)) (node (lf 9076798002144061472918) (lf 123159932829786) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 68726792364093) (lf 1062972120760156228) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 12416376981) (lf 7600761199080276983824) (lf 7305739413381651562546) (lf 12416376981)) (node (lf 138001394393267) (lf 9150593962542034059310) (lf 138001394393267) (lf 138001394393267)) (node (lf 1827035) (lf 107764957872136) (lf 1827035) (lf 1827035)) (node (lf 17249050849) (lf 801717702841434120) (lf 17249050849) (lf 17249050849))) (node (node (lf 270363) (lf 131951059927056) (lf 8707755018878469062716) (lf 270363)) (node (lf 9445602264933595545760) (lf 8265006136212335362102) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 7315742763) (lf 909832138022010900) (lf 7315742763) (lf 7315742763)) (node (lf 3424565) (lf 134154512121864) (lf 3424565) (lf 3424565)))) (node (node (node (lf 2617319431) (lf 3375481) (lf 1098969578475929620) (lf 2617319431)) (node (lf 1053944578863022218) (lf 8855364982673246896156) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 50033618231379) (lf 1638484) (lf 50033618231379) (lf 50033618231379)) (node (lf 16712130791) (lf 134155385323570) (lf 16712130791) (lf 16712130791))) (node (node (lf 13892968591) (lf 123156241842228) (lf 7969876236634862157862) (lf 13892968591)) (node (lf 11363464596172608782356) (lf 16107044908) (lf 11363464596172608782356) (lf 11363464596172608782356)) (node (lf 16711950553) (lf 8855401038958056620110) (lf 16711950553) (lf 16711950553)) (node (lf 141304224653533) (lf 1004421477716131914) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 6107144219) (lf 1134986279256424464) (lf 1098989371698790450) (lf 6107144219)) (node (lf 68723839311931) (lf 109964048203828) (lf 68723839311931) (lf 68723839311931)) (node (lf 942183) (lf 16375341064) (lf 942183) (lf 942183)) (node (lf 3318163) (lf 1062930883167813640) (lf 3318163) (lf 3318163))) (node (node (lf 1826971) (lf 8855401004873196158992) (lf 1062952873401057340) (lf 1826971)) (node (lf 125357748953282) (lf 1080963973643927606) (lf 125357748953282) (lf 125357748953282)) (node (lf 68726792429613) (lf 860285396503117862) (lf 68726792429613) (lf 68726792429613)) (node (lf 3440961) (lf 1098959682334261260) (lf 3440961) (lf 3440961)))) (node (node (node (lf 2885787659) (lf 89620667195420) (lf 7305739396888977145876) (lf 2885787659)) (node (lf 11142328850567594852366) (lf 105557411659820) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 8929206034056095482002) (lf 136352864600148) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 13872528070709319761976) (lf 882810542942093372) (lf 13872528070709319761976) (lf 13872528070709319761976))) (node (node (lf 12013707411) (lf 1135009371618508858) (lf 7969822195638356869162) (lf 12013707411)) (node (lf 135801968418967) (lf 1117010363385823276) (lf 135801968418967) (lf 135801968418967)) (node (lf 8191345281055680184474) (lf 1080987063388209236) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 1007735) (lf 1062964973599031378) (lf 1007735) (lf 1007735))) (node (node (lf 33537050976269) (lf 900819990696345616) (lf 8117414170323392626744) (lf 33537050976269)) (node (lf 68723570745373) (lf 138551887888436) (lf 68723570745373) (lf 68723570745373)) (node (lf 8929278100447367282850) (lf 891817738975625228) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3326229) (lf 1062947375842476040) (lf 3326229) (lf 3326229))) (node (node (lf 15100813469) (lf 963856087935975452) (lf 945864780378947654) (lf 15100813469)) (node (lf 118211393151111) (lf 1008916280176803898) (lf 118211393151111) (lf 118211393151111)) (node (lf 7584211023) (lf 122606687420454) (lf 7584211023) (lf 7584211023)) (node (lf 3162443) (lf 8117333081340843999244) (lf 3162443) (lf 3162443))))) (node (node (node (node (lf 1204357) (lf 3277145) (lf 1098981672567144460) (lf 1204357)) (node (lf 1324087980348203014) (lf 102265050841116) (lf 1098999269853724760) (lf 1324087980348203014)) (node (lf 12175328519691862294538) (lf 117660629778496) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 1990771) (lf 990896932791222314) (lf 1990771) (lf 1990771))) (node (node (lf 9887580933094851559428) (lf 837759151358033948) (lf 1098987170662236180) (lf 9887580933094851559428)) (node (lf 131954281660560) (lf 981886979388424236) (lf 131954281660560) (lf 131954281660560)) (node (lf 103367511432038389123694614) (lf 131955220676686) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 16980599027) (lf 1004411581708681284) (lf 16980599027) (lf 16980599027))) (node (node (lf 3691175955) (lf 1008919572671742019) (lf 8707809052178392956970) (lf 3691175955)) (node (lf 1581241) (lf 900825490267832366) (lf 1581241) (lf 1581241)) (node (lf 138553499295962) (lf 105012755791880) (lf 138553499295962) (lf 138553499295962)) (node (lf 2105473) (lf 134155385667676) (lf 2105473) (lf 2105473))) (node (node (lf 121506840682637) (lf 109960827142160) (lf 8707854095871248138296) (lf 121506840682637)) (node (lf 1581121) (lf 981902372551442484) (lf 1581121) (lf 1581121)) (node (lf 16040911015) (lf 1004393986301149204) (lf 16040911015) (lf 16040911015)) (node (lf 3244331) (lf 972885277557686280) (lf 3244331) (lf 3244331)))) (node (node (node (lf 106501) (lf 3211625) (lf 1098997065730162700) (lf 106501)) (node (lf 58827831877675) (lf 1117002669220626460) (lf 58827831877675) (lf 58827831877675)) (node (lf 999912930287337614) (lf 8265105220901695832128) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 1135043461982863588) (lf 945860937054306354) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 5301739535) (lf 10939433004) (lf 1098971778707177510) (lf 5301739535)) (node (lf 1089973376620322978) (lf 13422460972) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 66526426882133) (lf 131956428636256) (lf 66526426882133) (lf 66526426882133)) (node (lf 114852675792889672121417788) (lf 1004413780866187334) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 14563942549) (lf 8855139796094808195088) (lf 8707691962986127622194) (lf 14563942549)) (node (lf 138001260109995) (lf 100061195714612) (lf 138001260109995) (lf 138001260109995)) (node (lf 6510321753) (lf 111063492804616) (lf 6510321753) (lf 6510321753)) (node (lf 17249018049) (lf 972854491231649800) (lf 17249018049) (lf 17249018049))) (node (node (lf 221199) (lf 7896134284241535614992) (lf 8707773033276978577468) (lf 221199)) (node (lf 680003) (lf 1008916279908368438) (lf 680003) (lf 680003)) (node (lf 15906726091) (lf 972882532805312532) (lf 15906726091) (lf 15906726091)) (node (lf 3506487) (lf 134155183292424) (lf 3506487) (lf 3506487)))) (node (node (node (lf 11208351879) (lf 3539321) (lf 8707628896098669903892) (lf 11208351879)) (node (lf 7315234859) (lf 1116978477548601372) (lf 7315234859) (lf 7315234859)) (node (lf 63228026216531) (lf 16107765872) (lf 63228026216531) (lf 63228026216531)) (node (lf 16577880247) (lf 1004410481391730744) (lf 16577880247) (lf 16577880247))) (node (node (lf 1140957193) (lf 864791194952532022) (lf 1098993768940060710) (lf 1140957193)) (node (lf 65424633258023) (lf 1008919572671741996) (lf 65424633258023) (lf 65424633258023)) (node (lf 51133398278219) (lf 9298167932724164952142) (lf 51133398278219) (lf 51133398278219)) (node (lf 139104664527037) (lf 122609103339594) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 10537361547) (lf 95667175669776) (lf 1098997068280299570) (lf 10537361547)) (node (lf 33539064438813) (lf 963875879145439284) (lf 33539064438813) (lf 33539064438813)) (node (lf 1892581) (lf 860278797688422412) (lf 1892581) (lf 1892581)) (node (lf 3211529) (lf 828755793682972680) (lf 3211529) (lf 3211529))) (node (node (lf 1564815) (lf 8855446040869469945872) (lf 8117513256112264724548) (lf 1564815)) (node (lf 125357547602052) (lf 8855446061760190873654) (lf 125357547602052) (lf 125357547602052)) (node (lf 13429788193594314407980) (lf 860290894061338662) (lf 13429788193594314407980) (lf 13429788193594314407980)) (node (lf 3547567) (lf 6936723446222775697420) (lf 3547567) (lf 3547567)))) (node (node (node (lf 5033517067) (lf 89619861700624) (lf 828743702276407316) (lf 5033517067)) (node (lf 11745452175) (lf 5637570604) (lf 11745452175) (lf 11745452175)) (node (lf 51132995625029) (lf 1080981571735781462) (lf 51132995625029) (lf 51132995625029)) (node (lf 141303956283609) (lf 909832140706365500) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 12013756563) (lf 1008911880586788928) (lf 7231970447087142141994) (lf 12013756563)) (node (lf 9076653869361651925142) (lf 1135026961187029036) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1810525) (lf 1135043453861691476) (lf 1810525) (lf 1810525)) (node (lf 115457138689183988937637950) (lf 134154512228434) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 85835946946058649289785356) (lf 8264961079325340647440) (lf 7748515317645549535288) (lf 85835946946058649289785356)) (node (lf 139100906021021) (lf 14630469684) (lf 139100906021021) (lf 139100906021021)) (node (lf 860261) (lf 945832893065191436) (lf 860261) (lf 860261)) (node (lf 3522845) (lf 891813885987192840) (lf 3522845) (lf 3522845))) (node (node (lf 15100813457) (lf 1116978477548273692) (lf 134153706995782) (lf 15100813457)) (node (lf 8486466154191170060422) (lf 119859250413626) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16175194343) (lf 134151559438374) (lf 16175194343) (lf 16175194343)) (node (lf 3178833) (lf 6936777489418304241676) (lf 3178833) (lf 3178833))))) (node (node (node (node (lf 1335431) (lf 3318163) (lf 1098986070613721100) (lf 1335431)) (node (lf 12282355879) (lf 7600923335263932383260) (lf 134155183390812) (lf 12282355879)) (node (lf 1053962173398212802) (lf 136352327729216) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 16846332147) (lf 1062954526829281322) (lf 16846332147) (lf 16846332147))) (node (node (lf 9887652997286160605188) (lf 1008895937198424092) (lf 8707809040083765051412) (lf 9887652997286160605188)) (node (lf 63225610018867) (lf 109964048203820) (lf 63225610018867) (lf 63225610018867)) (node (lf 135804250415303) (lf 14630469716) (lf 135804250415303) (lf 135804250415303)) (node (lf 16846315739) (lf 1004418178778546244) (lf 16846315739) (lf 16846315739))) (node (node (lf 1237127) (lf 1135026963804553306) (lf 990885383489945642) (lf 1237127)) (node (lf 1531963) (lf 1117002670428586030) (lf 1531963) (lf 1531963)) (node (lf 138553297944732) (lf 105014500835336) (lf 138553297944732) (lf 138553297944732)) (node (lf 8658067521) (lf 16375414879) (lf 8658067521) (lf 8658067521))) (node (node (lf 121508719730837) (lf 1080973871396290576) (lf 1099008063799394360) (lf 121508719730837)) (node (lf 11806492703664705601568) (lf 1135026961187029044) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 1108016365720617126) (lf 1004400583371014164) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 3359023) (lf 945864778902454280) (lf 3359023) (lf 3359023)))) (node (node (node (lf 565253) (lf 3178861) (lf 1062926485121990668) (lf 565253)) (node (lf 10994736881380184383498) (lf 117658213859356) (lf 10994736881380184383498) (lf 10994736881380184383498)) (node (lf 7584096335) (lf 8855419045659984740416) (lf 7584096335) (lf 7584096335)) (node (lf 138555110105316) (lf 990896933328093234) (lf 138555110105316) (lf 138555110105316))) (node (node (lf 9731956875) (lf 131952334995500) (lf 8707664934791293583398) (lf 9731956875)) (node (lf 33538930286643) (lf 131954818023468) (lf 33538930286643) (lf 33538930286643)) (node (lf 123709622509769) (lf 138554572243056) (lf 123709622509769) (lf 123709622509769)) (node (lf 139105067245789) (lf 122608834904134) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 118757994446996) (lf 864770297587662864) (lf 8117414167024857743410) (lf 118757994446996)) (node (lf 9224227824150620029098) (lf 1135007169977434164) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1153045214564942040) (lf 122610042732552) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 9482761497348356702400) (lf 134149813927944) (lf 9482761497348356702400) (lf 9482761497348356702400))) (node (node (lf 1319067) (lf 9298086833846011674640) (lf 1098993770416455740) (lf 1319067)) (node (lf 1728707) (lf 123157516910646) (lf 1728707) (lf 1728707)) (node (lf 16846250187) (lf 122605479460884) (lf 16846250187) (lf 16846250187)) (node (lf 3391803) (lf 6124985642184786214924) (lf 3391803) (lf 3391803)))) (node (node (node (lf 13356032135) (lf 3391869) (lf 7305712375291212873748) (lf 13356032135)) (node (lf 4094009357) (lf 9150593952646429409308) (lf 4094009357) (lf 4094009357)) (node (lf 102158438020455122562727954) (lf 963883583377424462) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 9150697582724241866934) (lf 1004418177973239864) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 10805715085) (lf 864793393975787578) (lf 1062940778773151782) (lf 10805715085)) (node (lf 93696104730989123407855638) (lf 117653516222508) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 138003542139091) (lf 981902372551442516) (lf 138003542139091) (lf 138003542139091)) (node (lf 9445872513900345131196) (lf 134153976143946) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 14698111123) (lf 109960826880016) (lf 1062947375842918450) (lf 14698111123)) (node (lf 35738221977629) (lf 1135012667535654964) (lf 35738221977629) (lf 35738221977629)) (node (lf 1876131) (lf 860285394758287372) (lf 1876131) (lf 1876131)) (node (lf 3326217) (lf 1062942977795899400) (lf 3326217) (lf 3326217))) (node (node (lf 4362346525) (lf 9298239956233342550032) (lf 8707836088069808390212) (lf 4362346525)) (node (lf 12027736546106338197510) (lf 900825491073138746) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 139104396091621) (lf 891817740720455718) (lf 139104396091621) (lf 139104396091621)) (node (lf 3260741) (lf 747674510937079820) (lf 3260741) (lf 3260741)))) (node (node (node (lf 13624254603) (lf 864780748316999696) (lf 7305757411287486660628) (lf 13624254603)) (node (lf 16040452239) (lf 138546787024940) (lf 16040452239) (lf 16040452239)) (node (lf 51133264076821) (lf 1080983770759037018) (lf 51133264076821) (lf 51133264076821)) (node (lf 1153058410315284696) (lf 972882535489667132) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 1220629) (lf 1638595) (lf 8117414162626811232298) (lf 1220629)) (node (lf 35737953558581) (lf 1117024657037197356) (lf 35737953558581) (lf 35737953558581)) (node (lf 68725718605909) (lf 9150593984532266614870) (lf 68725718605909) (lf 68725718605909)) (node (lf 2105567) (lf 118754235899992) (lf 2105567) (lf 2105567))) (node (node (lf 85837127663780156267462668) (lf 900825488254566416) (lf 8707746009480191049784) (lf 85837127663780156267462668)) (node (lf 1135012671898730652) (lf 16912449588) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 16443613413) (lf 1004421473555382284) (lf 16443613413) (lf 16443613413)) (node (lf 3490079) (lf 990893079265738760) (lf 3490079) (lf 3490079))) (node (node (lf 1466531) (lf 837755296490618908) (lf 1098993771355979850) (lf 1466531)) (node (lf 13490503876) (lf 9298167921729048674362) (lf 13490503876) (lf 13490503876)) (node (lf 16040943791) (lf 1004403883382341674) (lf 16040943791) (lf 16040943791)) (node (lf 3342673) (lf 7969822179145682452492) (lf 3342673) (lf 3342673)))))) (node (node (node (node (node (lf 155653) (lf 3424597) (lf 7305757406889440149516) (lf 155653)) (node (lf 160535408902148) (lf 1008892084880834588) (lf 8117540285406610391122) (lf 160535408902148)) (node (lf 58829979639883) (lf 981894682815184960) (lf 58829979639883) (lf 58829979639883)) (node (lf 1974385) (lf 1004411579963850794) (lf 1974385) (lf 1974385))) (node (node (lf 13624500363) (lf 1008885487811190800) (lf 8707709960891962720276) (lf 13624500363)) (node (lf 1433745) (lf 100061195714604) (lf 1433745) (lf 1433745)) (node (lf 12544200349672429617172) (lf 1117024662405972080) (lf 12544200349672429617172) (lf 12544200349672429617172)) (node (lf 1153058410180837560) (lf 122608163815484) (lf 1153058410180837560) (lf 1153058410180837560))) (node (node (lf 10182981046450943836164) (lf 13825761358) (lf 8707746001783609655338) (lf 10182981046450943836164)) (node (lf 1405189058262908980) (lf 11677368366) (lf 1405189058262908980) (lf 1405189058262908980)) (node (lf 68725987057693) (lf 9298276025712291807322) (lf 68725987057693) (lf 68725987057693)) (node (lf 2056383) (lf 134154915668056) (lf 2056383) (lf 2056383))) (node (node (lf 103914386186381) (lf 8043645186436697161744) (lf 7969939296925250109496) (lf 103914386186381)) (node (lf 516155) (lf 1080977167783411764) (lf 516155) (lf 516155)) (node (lf 7449944167) (lf 1062954524816015372) (lf 7449944167) (lf 7449944167)) (node (lf 3309861) (lf 909830483788398600) (lf 3309861) (lf 3309861)))) (node (node (node (lf 7158066364012550996100) (lf 3514795) (lf 8117513225325939146764) (lf 7158066364012550996100)) (node (lf 15503515783) (lf 9298023790048298139676) (lf 15503515783) (lf 15503515783)) (node (lf 1695823) (lf 9298086860234290741312) (lf 1695823) (lf 1695823)) (node (lf 16846315731) (lf 1004406082942500914) (lf 16846315731) (lf 16846315731))) (node (node (lf 79174300680324) (lf 4496719916) (lf 8707854076080038838292) (lf 79174300680324)) (node (lf 11289920813158069854226) (lf 981890277923356716) (lf 11289920813158069854226) (lf 11289920813158069854226)) (node (lf 9076798002144061571270) (lf 123159664394326) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 9298289549712696230074) (lf 122608700686404) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 12282159239) (lf 7084252365015470014480) (lf 1099008062859870250) (lf 12282159239)) (node (lf 94905178124558541550600218) (lf 123156980039726) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 778327) (lf 122607894986760) (lf 778327) (lf 778327)) (node (lf 8657838145) (lf 666609712007053320) (lf 8657838145) (lf 8657838145))) (node (node (lf 8117414157133615939724) (lf 117657408552976) (lf 8707746011679214305340) (lf 8117414157133615939724)) (node (lf 17248559293) (lf 837769591886659638) (lf 17248559293) (lf 17248559293)) (node (lf 1621361844068098148) (lf 1004410478975811604) (lf 1621361844068098148) (lf 1621361844068098148)) (node (lf 3162419) (lf 972892974139195400) (lf 3162419) (lf 3162419)))) (node (node (node (lf 1105927) (lf 3285391) (lf 6936723450620822208532) (lf 1105927)) (node (lf 837765199679471754) (lf 138548935098396) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 184724396556304) (lf 9150666030031676768320) (lf 184724396556304) (lf 184724396556304)) (node (lf 8121147447) (lf 1062972119552196658) (lf 8121147447) (lf 8121147447))) (node (node (lf 13892706443) (lf 102265520603188) (lf 846767996390572070) (lf 13892706443)) (node (lf 4094107701) (lf 14362001452) (lf 4094107701) (lf 4094107701)) (node (lf 16711885015) (lf 1080977167783460942) (lf 16711885015) (lf 16711885015)) (node (lf 141304224719085) (lf 134155385487430) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 1269787) (lf 1008885487811002384) (lf 882803390479368242) (lf 1269787)) (node (lf 35738222026805) (lf 1008908577555300404) (lf 35738222026805) (lf 35738222026805)) (node (lf 843877) (lf 129755190755336) (lf 843877) (lf 843877)) (node (lf 3252619) (lf 945837291111350280) (lf 3252619) (lf 3252619))) (node (node (lf 1269911) (lf 1116971880478834704) (lf 990895279094595644) (lf 1269911)) (node (lf 11953940565910645915652) (lf 9298086854736732602422) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 62129722712109) (lf 134150351478804) (lf 62129722712109) (lf 62129722712109)) (node (lf 3350935) (lf 7969660049559096819724) (lf 3350935) (lf 3350935)))) (node (node (node (lf 145136138895364) (lf 3408255) (lf 1098976175545794580) (lf 145136138895364)) (node (lf 1433647) (lf 109962840096812) (lf 1433647) (lf 1433647)) (node (lf 981902380672499858) (lf 117661166649428) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 13872528070710259286072) (lf 1062972119954849848) (lf 13872528070710259286072) (lf 13872528070710259286072))) (node (node (lf 5570453523) (lf 1008908582051905594) (lf 6936804527508742930474) (lf 5570453523)) (node (lf 135802102669463) (lf 138546787287084) (lf 135802102669463) (lf 135802102669463)) (node (lf 138003407855771) (lf 1008926169741606996) (lf 138003407855771) (lf 138003407855771)) (node (lf 1056891) (lf 1004423677276291154) (lf 1056891) (lf 1056891))) (node (node (lf 1286173) (lf 1080943082922737680) (lf 7453331383668640809016) (lf 1286173)) (node (lf 33538661785629) (lf 119860189937716) (lf 33538661785629) (lf 33538661785629)) (node (lf 1925283) (lf 1004406080392364044) (lf 1925283) (lf 1925283)) (node (lf 3490065) (lf 945853783786012680) (lf 3490065) (lf 3490065))) (node (node (lf 1319069) (lf 109961632120860) (lf 1099008064604700740) (lf 1319069)) (node (lf 127008023060679) (lf 9298023806540972556346) (lf 127008023060679) (lf 127008023060679)) (node (lf 138554371817700) (lf 1004421475300212774) (lf 138554371817700) (lf 138554371817700)) (node (lf 3227975) (lf 7231889365801174908940) (lf 3227975) (lf 3227975))))) (node (node (node (node (lf 9518817189505810874372) (lf 3408215) (lf 8117414146134136815628) (lf 9518817189505810874372)) (node (lf 30239724199943) (lf 8264961085922410414108) (lf 134154512302162) (lf 30239724199943)) (node (lf 12175328519692063694914) (lf 1135017070146060352) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 16175194349) (lf 1004418177033715754) (lf 16175194349) (lf 16175194349))) (node (node (lf 24740957921293) (lf 89620667007004) (lf 882786897804951572) (lf 24740957921293)) (node (lf 1974465) (lf 109963645501484) (lf 1974465) (lf 1974465)) (node (lf 47834326425623) (lf 117661569302606) (lf 47834326425623) (lf 47834326425623)) (node (lf 8255332411) (lf 134153035833404) (lf 8255332411) (lf 8255332411))) (node (node (lf 10537312389) (lf 16644333688) (lf 8707755008982864412714) (lf 10537312389)) (node (lf 1515703) (lf 819750795330633774) (lf 1515703) (lf 1515703)) (node (lf 123709890977949) (lf 122606687084582) (lf 123709890977949) (lf 123709890977949)) (node (lf 1958111) (lf 1062970465587028060) (lf 1958111) (lf 1958111))) (node (node (lf 103914654638229) (lf 9298023783451228373008) (lf 972878681561825336) (lf 103914654638229)) (node (lf 1564859) (lf 123151745450036) (lf 1564859) (lf 1564859)) (node (lf 7986798631) (lf 134149814607884) (lf 7986798631) (lf 7986798631)) (node (lf 3309863) (lf 1062952873400696840) (lf 3309863) (lf 3309863)))) (node (node (node (lf 73733) (lf 3309923) (lf 8117540246923703418892) (lf 73733)) (node (lf 1400875) (lf 981894680399265820) (lf 1400875) (lf 1400875)) (node (lf 131405532717199) (lf 1080969471202066496) (lf 131405532717199) (lf 131405532717199)) (node (lf 139104933028083) (lf 1004411580500721714) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 1171471) (lf 102259078152236) (lf 1099008061383475220) (lf 1171471)) (node (lf 133602945163411) (lf 1135012667535654956) (lf 133602945163411) (lf 133602945163411)) (node (lf 9076798001593970114710) (lf 131956025983066) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 14020102025499227553884) (lf 134153573490756) (lf 14020102025499227553884) (lf 14020102025499227553884))) (node (node (lf 14563860629) (lf 702640712344371216) (lf 7748461271151486107698) (lf 14563860629)) (node (lf 103916399583387) (lf 837769590141796404) (lf 103916399583387) (lf 103916399583387)) (node (lf 1827031) (lf 122608700391432) (lf 1827031) (lf 1827031)) (node (lf 17249050817) (lf 828739301008310280) (lf 17249050817) (lf 17249050817))) (node (node (lf 270359) (lf 136349106503696) (lf 1098987173346590780) (lf 270359)) (node (lf 565315) (lf 8855301946572114755638) (lf 565315) (lf 565315)) (node (lf 7181262891) (lf 1004413777510744084) (lf 7181262891) (lf 7181262891)) (node (lf 3359031) (lf 1062968266563715080) (lf 3359031) (lf 3359031)))) (node (node (node (lf 4764803079) (lf 3424633) (lf 6789167512429386874900) (lf 4764803079)) (node (lf 8633913991695749628042) (lf 981870486714220572) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 63227757764691) (lf 14362935382) (lf 63227757764691) (lf 63227757764691)) (node (lf 16712130775) (lf 860290895269298232) (lf 16712130775) (lf 16712130775))) (node (node (lf 7600842263877932630150) (lf 131952334995508) (lf 8707745999584586399782) (lf 7600842263877932630150)) (node (lf 1499191) (lf 16643981356) (lf 1499191) (lf 1499191)) (node (lf 16711885001) (lf 8265123242996786741326) (lf 16711885001) (lf 16711885001)) (node (lf 141304224653501) (lf 1004423676739420234) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 3959644179) (lf 783705503489703952) (lf 8117513246216660074546) (lf 3959644179)) (node (lf 33539064504365) (lf 12885426228) (lf 33539064504365) (lf 33539064504365)) (node (lf 843843) (lf 16376389640) (lf 843843) (lf 843843)) (node (lf 3326211) (lf 134150350864392) (lf 3326211) (lf 3326211))) (node (node (lf 1237135) (lf 9150548910053085855760) (lf 134153035907132) (lf 1237135)) (node (lf 109964384813188) (lf 1116992771199762486) (lf 109964384813188) (lf 109964384813188)) (node (lf 13429788193594314408036) (lf 1004400584578973734) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3473729) (lf 6272640659568023879692) (lf 3473729) (lf 3473729)))) (node (node (node (lf 5033271307) (lf 10939293740) (lf 7453313349478921994260) (lf 5033271307)) (node (lf 11142328850567594819598) (lf 13422198828) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 51133264076883) (lf 138551887888468) (lf 51133264076883) (lf 51133264076883)) (node (lf 136905775554777) (lf 1004410481660166204) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 14161191059) (lf 12886237248) (lf 8117396148228301717546) (lf 14161191059)) (node (lf 135801968320663) (lf 1008926169741606956) (lf 135801968320663) (lf 135801968320663)) (node (lf 9224371956933029675162) (lf 1117015860944044116) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 1007727) (lf 1062964968028889170) (lf 1007727) (lf 1007727))) (node (node (lf 51129237020685) (lf 100065222246416) (lf 846777891995222072) (lf 51129237020685)) (node (lf 95509714816837451367415836) (lf 13825065012) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (node (lf 1876069) (lf 1004411577950584844) (lf 1876069) (lf 1876069)) (node (lf 3391773) (lf 134152364376072) (lf 3391773) (lf 3391773))) (node (node (lf 1319057) (lf 981870486713892892) (lf 8707809067571555745862) (lf 1319057)) (node (lf 8486466157489772093634) (lf 1080973874214862906) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 7584210991) (lf 1062954526560845862) (lf 7584210991) (lf 7584210991)) (node (lf 3195211) (lf 765688909446594572) (lf 3195211) (lf 3195211))))) (node (node (node (node (lf 1335429) (lf 3391835) (lf 7969876222341210996748) (lf 1335429)) (node (lf 1324114369164197927) (lf 9297996768450533867548) (lf 1062968266563846232) (lf 1324114369164197927)) (node (lf 129207314800843) (lf 119859653066816) (lf 129207314800843) (lf 129207314800843)) (node (lf 7986896947) (lf 1004423674591936554) (lf 7986896947) (lf 7986896947))) (node (node (lf 9887652990688889487364) (lf 864780749122306076) (lf 1098989369685524500) (lf 9887652990688889487364)) (node (lf 1466419) (lf 1008908577555300396) (lf 1466419) (lf 1466419)) (node (lf 119311441748167) (lf 136353267253326) (lf 119311441748167) (lf 119311441748167)) (node (lf 16980599019) (lf 909834889686761540) (lf 16980599019) (lf 16980599019))) (node (node (lf 5838659603) (lf 1080977171206242382) (lf 1098993769208496170) (lf 5838659603)) (node (lf 16711688377) (lf 8265006131814288850990) (lf 16711688377) (lf 16711688377)) (node (lf 123160135155868) (lf 122604941836296) (lf 123160135155868) (lf 123160135155868)) (node (lf 8658067577) (lf 129755190755432) (lf 8658067577) (lf 8658067577))) (node (node (lf 121508719763613) (lf 963880281084444688) (lf 1098999267706241080) (lf 121508719763613)) (node (lf 11806208975238779568160) (lf 1008923970718318644) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 16577781959) (lf 860280997248581652) (lf 16577781959) (lf 16577781959)) (node (lf 3375405) (lf 107759119400968) (lf 3375405) (lf 3375405)))) (node (node (node (lf 4630618117) (lf 3228009) (lf 990868890815528972) (lf 4630618117)) (node (lf 32438747488267) (lf 1135017067730141212) (lf 32438747488267) (lf 32438747488267)) (node (lf 1071978770998050958) (lf 8855401031261475225664) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 138555110105330) (lf 1004418177570586674) (lf 138555110105330) (lf 138555110105330))) (node (node (lf 3154239499) (lf 117658683621420) (lf 6936777503711955402790) (lf 3154239499)) (node (lf 1089971177395601554) (lf 117661166649388) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 66526963769431) (lf 136354475212896) (lf 66526963769431) (lf 66526963769431)) (node (lf 14020088513050138345532) (lf 1004418178912763974) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 14564139157) (lf 9150287701274697891856) (lf 1098979476093993010) (lf 14564139157)) (node (lf 138001260109979) (lf 963870381587218484) (lf 138001260109979) (lf 138001260109979)) (node (lf 106390194929471084095537184) (lf 122609103093768) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 17248952545) (lf 990868890009567240) (lf 17248952545) (lf 17248952545))) (node (node (lf 188431) (lf 8043708236831480463376) (lf 1098989372369879100) (lf 188431)) (node (lf 1614019) (lf 1080973873946427446) (lf 1614019) (lf 1614019)) (node (lf 15906726059) (lf 990896931314827284) (lf 15906726059) (lf 15906726059)) (node (lf 3522871) (lf 129749620686856) (lf 3522871) (lf 3522871)))) (node (node (node (lf 13355835527) (lf 3187075) (lf 1098971777499217940) (lf 13355835527)) (node (lf 33538124898317) (lf 1134992876326518812) (lf 33538124898317) (lf 33538124898317)) (node (lf 50033618214931) (lf 16644636792) (lf 50033618214931) (lf 50033618214931)) (node (lf 16577781975) (lf 1004411580903374904) (lf 16577781975) (lf 16577781975))) (node (node (lf 2214731785) (lf 12215148598) (lf 8707836071577133973542) (lf 2214731785)) (node (lf 65424633159703) (lf 1080977167783411756) (lf 65424633159703) (lf 65424633159703)) (node (lf 104576584825608357357961242) (lf 9150666037728258162766) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 139104664395965) (lf 1062960575552520266) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 12550643867) (lf 819734300642934800) (lf 990889781536456754) (lf 12550643867)) (node (lf 68723570860077) (lf 981890277923356724) (lf 68723570860077) (lf 68723570860077)) (node (lf 1925349) (lf 1004393985764278284) (lf 1925349) (lf 1925349)) (node (lf 3227913) (lf 846770192460890120) (lf 3227913) (lf 3227913))) (node (node (lf 1826959) (lf 9150593946049359642640) (lf 1098993770953326660) (lf 1826959)) (node (lf 1630279) (lf 9150593966940080570422) (lf 1630279) (lf 1630279)) (node (lf 13429788191944845590572) (lf 1004406082137194534) (lf 13429788191944845590572) (lf 13429788191944845590572)) (node (lf 3178821) (lf 7231871351402665394188) (lf 3178821) (lf 3178821)))) (node (node (node (lf 9597722763) (lf 89619861766160) (lf 8707691946493453205524) (lf 9597722763)) (node (lf 16040452267) (lf 117653515960364) (lf 16040452267) (lf 16040452267)) (node (lf 51132995624981) (lf 1117010368754810966) (lf 51132995624981) (lf 51132995624981)) (node (lf 141303956283577) (lf 1004413780195098684) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 14161240211) (lf 1080969474624847936) (lf 7305757423382114566186) (lf 14161240211)) (node (lf 9076653869361651826838) (lf 1080987063388209196) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 53332555817045) (lf 8265123247394833252438) (lf 53332555817045) (lf 53332555817045)) (node (lf 2105595) (lf 134155385585746) (lf 2105595) (lf 2105595))) (node (node (lf 85837127537679366701088780) (lf 9150404794865009737744) (lf 7969876246530466807864) (lf 85837127537679366701088780)) (node (lf 139101174472861) (lf 15033172020) (lf 139101174472861) (lf 139101174472861)) (node (lf 7315693637) (lf 945860934504169484) (lf 7315693637) (lf 7315693637)) (node (lf 3359007) (lf 909828284765110280) (lf 3359007) (lf 3359007))) (node (node (lf 15101075617) (lf 1134992876326191132) (lf 1099008064738918470) (lf 15101075617)) (node (lf 8486466157489704943750) (lf 123157785346106) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16175194319) (lf 134155385225254) (lf 16175194319) (lf 16175194319)) (node (lf 3211601) (lf 801717706465624076) (lf 3211601) (lf 3211601))))) (node (node (node (node (lf 1204363) (lf 3375457) (lf 8707754992490189996044) (lf 1204363)) (node (lf 11745419399) (lf 864776895999770652) (lf 1099008066215313500) (lf 11745419399)) (node (lf 981897982089117834) (lf 138551351017536) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 16443662547) (lf 1062972119015325738) (lf 16443662547) (lf 16443662547))) (node (node (lf 86321394720907) (lf 1080953531236483100) (lf 1098993767732101140) (lf 86321394720907)) (node (lf 32439150206995) (lf 12885426220) (lf 32439150206995) (lf 32439150206995)) (node (lf 119311441649815) (lf 15033172052) (lf 119311441649815) (lf 119311441649815)) (node (lf 16846315707) (lf 1004421477313478724) (lf 16846315707) (lf 16846315707))) (node (node (lf 1499287) (lf 1080987066810892384) (lf 8707854088174666743850) (lf 1499287)) (node (lf 33539064487979) (lf 1135017068938100782) (lf 33539064487979) (lf 33539064487979)) (node (lf 138553499295900) (lf 122606686879752) (lf 138553499295900) (lf 138553499295900)) (node (lf 8658034801) (lf 16376389736) (lf 8658034801) (lf 8658034801))) (node (node (lf 121508719730829) (lf 1117002668415320080) (lf 7748515319844572790844) (lf 121508719730829)) (node (lf 11806492703664705568800) (lf 1080987063388209204) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 13282196226605860044900) (lf 1004403881905946644) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3408175) (lf 1062958370958917640) (lf 3408175) (lf 3408175)))) (node (node (node (lf 10000375941) (lf 3195245) (lf 134149814681612) (lf 10000375941)) (node (lf 102816082649227) (lf 119857237147676) (lf 102816082649227) (lf 102816082649227)) (node (lf 6510206993) (lf 9298140903429819285568) (lf 6510206993) (lf 6510206993)) (node (lf 2023543) (lf 1004423675128807474) (lf 2023543) (lf 2023543))) (node (node (lf 9731956871) (lf 136350381572140) (lf 1098976176753754150) (lf 9731956871)) (node (lf 3825639475) (lf 136352864600108) (lf 3825639475) (lf 3825639475)) (node (lf 136904298930391) (lf 138555109113976) (lf 136904298930391) (lf 136904298930391)) (node (lf 139105067245757) (lf 1062958376529264710) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 972878685320429716) (lf 109960826814480) (lf 846774593460338738) (lf 972878685320429716)) (node (lf 9224227824150620029082) (lf 864793387331960884) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1013431976714764448) (lf 120959097602056) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 3162371) (lf 801722100888010760) (lf 3162371) (lf 3162371))) (node (node (lf 1319063) (lf 963849490866536464) (lf 8117540273311982485564) (lf 1319063)) (node (lf 1613893) (lf 131953610063926) (lf 1613893) (lf 1613893)) (node (lf 16846250155) (lf 1062954525352886292) (lf 16846250155) (lf 16846250155)) (node (lf 3440955) (lf 6272559594774731063308) (lf 3440955) (lf 3440955)))) (node (node (node (lf 891803995751956615) (lf 3416479) (lf 7969795161945964691476) (lf 891803995751956615)) (node (lf 7315365933) (lf 9150666010240467468316) (lf 7315365933) (lf 7315365933)) (node (lf 102158438020456222074355730) (lf 981897981886939214) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 2039929) (lf 1004423675531460664) (lf 2039929) (lf 2039929))) (node (node (lf 87970662170764) (lf 109963646361658) (lf 134151559512102) (lf 87970662170764)) (node (lf 93696104730989123407757334) (lf 119852807913516) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 121510733439131) (lf 1008923970718318676) (lf 121510733439131) (lf 121510733439131)) (node (lf 9445872513900345000124) (lf 134153975357514) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 12550627467) (lf 9664102416) (lf 134152364818482) (lf 12550627467)) (node (lf 68723839311925) (lf 1638452) (lf 68723839311925) (lf 68723839311925)) (node (lf 1925351) (lf 1004400582834143244) (lf 1925351) (lf 1925351)) (node (lf 3178765) (lf 134151827439624) (lf 3178765) (lf 3178765))) (node (node (lf 6509830173) (lf 9298275985030361579536) (lf 1098997069488259140) (lf 6509830173)) (node (lf 12027736550504384708614) (lf 105565599039546) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 1135039063399416036) (lf 1004411579695415334) (lf 1135039063399416036) (lf 1135039063399416036)) (node (lf 3293509) (lf 8707610877302113878028) (lf 3293509) (lf 3293509)))) (node (node (node (lf 11476787339) (lf 109962102702096) (lf 7453331363877431509012) (lf 11476787339)) (node (lf 96218744414351) (lf 837769590141796396) (lf 96218744414351) (lf 96218744414351)) (node (lf 48933972254741) (lf 1117012567778066522) (lf 48933972254741) (lf 48933972254741)) (node (lf 1153058410315284664) (lf 1004421476776607804) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 46732801122323) (lf 113263120769102) (lf 846770195413827626) (lf 46732801122323)) (node (lf 66524279136309) (lf 1135039055815114796) (lf 66524279136309) (lf 66524279136309)) (node (lf 51133398294557) (lf 9298167937122211463254) (lf 51133398294557) (lf 51133398294557)) (node (lf 2105535) (lf 122610042863704) (lf 2105535) (lf 2105535))) (node (node (lf 85837127663781805736230924) (lf 105562780467216) (lf 1098986073566511160) (lf 85837127663781805736230924)) (node (lf 1135012671898730652) (lf 113255335444532) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 15906676933) (lf 990896930777956364) (lf 15906676933) (lf 15906676933)) (node (lf 3178789) (lf 101162049536008) (lf 3178789) (lf 3178789))) (node (node (lf 3557138437) (lf 864776894657495068) (lf 8707854105766852788298) (lf 3557138437)) (node (lf 118760746303684) (lf 13423345728) (lf 118760746303684) (lf 118760746303684)) (node (lf 16040911055) (lf 860290894329774122) (lf 16040911055) (lf 16040911055)) (node (lf 3162451) (lf 828739304229896204) (lf 3162451) (lf 3162451)))))) (node (node (node (node (node (lf 548869) (lf 3490133) (lf 7453331359479384997900) (lf 548869)) (node (lf 160535408967684) (lf 1134992876326256668) (lf 1098997070427783250) (lf 160535408967684)) (node (lf 50033081278475) (lf 1008916280579457088) (lf 50033081278475) (lf 50033081278475)) (node (lf 62129856946281) (lf 909832139498405930) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 7453250302387237781643) (lf 1080953530431176720) (lf 1098981673104015380) (lf 7453250302387237781643)) (node (lf 1974447) (lf 1008906378532012076) (lf 1974447) (lf 1974447)) (node (lf 1761367) (lf 1135039060915486832) (lf 1761367) (lf 1761367)) (node (lf 2056315) (lf 1062954528037240892) (lf 2056315) (lf 2056315))) (node (node (lf 10182981059645083369476) (lf 1335380) (lf 1098986072626987050) (lf 10182981059645083369476)) (node (lf 12953526455) (lf 95663149187118) (lf 12953526455) (lf 12953526455)) (node (lf 68725718556701) (lf 9150666047623862812768) (lf 68725718556701) (lf 68725718556701)) (node (lf 2023663) (lf 134154914881624) (lf 2023663) (lf 2023663))) (node (node (lf 121506572230797) (lf 8265006115321614434320) (lf 8117513249515194957880) (lf 121506572230797)) (node (lf 516151) (lf 1135020364117164084) (lf 516151) (lf 516151)) (node (lf 7986815079) (lf 1062926485121916940) (lf 7986815079) (lf 7986815079)) (node (lf 3326245) (lf 972880879511109640) (lf 3326245) (lf 3326245)))) (node (node (node (lf 1089541) (lf 3539297) (lf 945832894541742092) (lf 1089541)) (node (lf 8486322024707295297670) (lf 13423050780) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 5302214727) (lf 963875879145603136) (lf 5302214727) (lf 5302214727)) (node (lf 16846315699) (lf 882810542271004722) (lf 16846315699) (lf 16846315699))) (node (node (lf 85771571798154) (lf 100066497314860) (lf 1098999265290321940) (lf 85771571798154)) (node (lf 11289920815357093109778) (lf 1008911876090232876) (lf 11289920815357093109778) (lf 11289920815357093109778)) (node (lf 8191327264458147414166) (lf 131955757547606) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 2072701) (lf 1062957277017636932) (lf 2072701) (lf 2072701))) (node (node (lf 14429642887) (lf 900805697044971536) (lf 6936804531906789441586) (lf 14429642887)) (node (lf 103916399648939) (lf 136351119769646) (lf 103916399648939) (lf 103916399648939)) (node (lf 778319) (lf 105015977410568) (lf 778319) (lf 778319)) (node (lf 17249050873) (lf 747674506507681800) (lf 17249050873) (lf 17249050873))) (node (node (lf 8117414155484147122316) (lf 119856431841296) (lf 1098986073834946620) (lf 8117414155484147122316)) (node (lf 12953526433) (lf 900825490804703286) (lf 12953526433) (lf 12953526433)) (node (lf 1925227) (lf 891817739512496148) (lf 1925227) (lf 1925227)) (node (lf 3227955) (lf 115455700910088) (lf 3227955) (lf 3227955)))) (node (node (node (lf 1006706695) (lf 3482023) (lf 7231871355800711905300) (lf 1006706695)) (node (lf 1053944579064422562) (lf 8043708243428550230044) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 184725470298128) (lf 9298276011418640646208) (lf 184725470298128) (lf 184725470298128)) (node (lf 7986667575) (lf 134153237839922) (lf 7986667575) (lf 7986667575))) (node (node (lf 11745222791) (lf 105564055535668) (lf 8707709970787567370278) (lf 11745222791)) (node (lf 3825639445) (lf 14630469676) (lf 3825639445) (lf 3825639445)) (node (lf 136904298930377) (lf 1117005965339295822) (lf 136904298930377) (lf 136904298930377)) (node (lf 141304224719069) (lf 1004418179181199434) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 1946378251) (lf 1080943082922672144) (lf 1098986073163857970) (lf 1946378251)) (node (lf 35738222026797) (lf 1080966172666970164) (lf 35738222026797) (lf 35738222026797)) (node (lf 876645) (lf 129757338238984) (lf 876645) (lf 876645)) (node (lf 3285391) (lf 972858889278226440) (lf 3285391) (lf 3285391))) (node (node (lf 1269903) (lf 1134986279256752144) (lf 8707854098070271393852) (lf 1269903)) (node (lf 11953940565910645915652) (lf 963870381587464246) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 62129722662957) (lf 134155385077780) (lf 62129722662957) (lf 62129722662957)) (node (lf 3375425) (lf 666609717644263436) (lf 3375425) (lf 3375425)))) (node (node (node (lf 145136608681988) (lf 3473791) (lf 6936804515414115024916) (lf 145136608681988)) (node (lf 11142112669538808283150) (lf 100059182432300) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 1089988771729391762) (lf 119860189937748) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 13872496543862660726840) (lf 134152767397944) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 10134659219) (lf 1080966176089964602) (lf 7231952432688632627242) (lf 10134659219)) (node (lf 100617327796375) (lf 1008923970718318636) (lf 100617327796375) (lf 100617327796375)) (node (lf 138003407790235) (lf 1080983764853276756) (lf 138003407790235) (lf 138003407790235)) (node (lf 1056887) (lf 115455701016658) (lf 1056887) (lf 1056887))) (node (node (lf 15944730714125) (lf 1134986279256490000) (lf 7748479288848530505784) (lf 15944730714125)) (node (lf 68723570810925) (lf 123158724870196) (lf 68723570810925) (lf 68723570810925)) (node (lf 1990851) (lf 882810539720867852) (lf 1990851) (lf 1990851)) (node (lf 3277077) (lf 972875381952888840) (lf 3277077) (lf 3277077))) (node (node (lf 10805813393) (lf 10469343260) (lf 7748542346939895201862) (lf 10805813393)) (node (lf 118210990497927) (lf 13423296570) (lf 118210990497927) (lf 118210990497927)) (node (lf 138554573168868) (lf 1004423674323501094) (lf 138554573168868) (lf 138554573168868)) (node (lf 3293511) (lf 7305676342096147333132) (lf 3293511) (lf 3293511))))) (node (node (node (node (lf 1106053) (lf 3424599) (lf 846753702739410956) (lf 1106053)) (node (lf 56628540203047) (lf 7084387479601361141788) (lf 1099008065544224850) (lf 56628540203047)) (node (lf 12175256455500754599946) (lf 113262583201856) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 17248952557) (lf 972882534281707562) (lf 17248952557) (lf 17248952557))) (node (node (lf 24740957888517) (lf 89620667072540) (lf 8707745989688981749780) (lf 24740957888517)) (node (lf 1974417) (lf 12482723884) (lf 1974417) (lf 1974417)) (node (lf 103367511432038939215151126) (lf 119860592590926) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 8255266875) (lf 134155385405500) (lf 8255266875) (lf 8255266875))) (node (node (lf 85771907383428) (lf 16643981379) (lf 1098989371161919530) (lf 85771907383428)) (node (lf 16711622839) (lf 9297978763947629002798) (lf 16711622839) (lf 16711622839)) (node (lf 139103053766813) (lf 122608834625599) (lf 139103053766813) (lf 139103053766813)) (node (lf 1958079) (lf 1062972122370768988) (lf 1958079) (lf 1958079))) (node (node (lf 121506840682645) (lf 13422952464) (lf 8707836081472738623544) (lf 121506840682645)) (node (lf 1564855) (lf 131948912214068) (lf 1564855) (lf 1564855)) (node (lf 6912794663) (lf 134155385012236) (lf 6912794663) (lf 6912794663)) (node (lf 3326247) (lf 134153035546632) (lf 3326247) (lf 3326247)))) (node (node (node (lf 4630585349) (lf 3342691) (lf 972854492306014220) (lf 4630585349)) (node (lf 32438747504683) (lf 1008916278163537948) (lf 32438747504683) (lf 32438747504683)) (node (lf 131405532684431) (lf 1116998268757901376) (lf 131405532684431) (lf 131405532684431)) (node (lf 139104933028069) (lf 909832140035276850) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 1140973575) (lf 105564055535660) (lf 6936741474914936373286) (lf 1140973575)) (node (lf 133603213598867) (lf 1638444) (lf 133603213598867) (lf 133603213598867)) (node (lf 1777753) (lf 136354072559706) (lf 1777753) (lf 1777753)) (node (lf 14020102025499227553852) (lf 134153572704324) (lf 14020102025499227553852) (lf 14020102025499227553852))) (node (node (lf 14564139159) (lf 8043483056850111528976) (lf 7969822200036403380274) (lf 14564139159)) (node (lf 138001394393259) (lf 864791188308672564) (lf 138001394393259) (lf 138001394393259)) (node (lf 1827023) (lf 108864469516296) (lf 1827023) (lf 1827023)) (node (lf 17249018097) (lf 846753699786227720) (lf 17249018097) (lf 17249018097))) (node (node (lf 270351) (lf 138548129792016) (lf 7969903270327254335548) (lf 270351)) (node (lf 581699) (lf 9298023804341949300790) (lf 581699) (lf 581699)) (node (lf 16040960235) (lf 945860935041040404) (lf 16040960235) (lf 16040960235)) (node (lf 3408183) (lf 120953259130888) (lf 3408183) (lf 3408183)))) (node (node (node (lf 2617368583) (lf 3449251) (lf 6936741465019331723284) (lf 2617368583)) (node (lf 4094009387) (lf 1008892084881096732) (lf 4094009387) (lf 4094009387)) (node (lf 47834460741651) (lf 14631370842) (lf 47834460741651) (lf 47834460741651)) (node (lf 16712130743) (lf 1004406083345154104) (lf 16712130743) (lf 16712130743))) (node (node (lf 1187857) (lf 138549404860468) (lf 1098986072358551590) (lf 1187857)) (node (lf 31339772796967) (lf 16912449580) (lf 31339772796967) (lf 31339772796967)) (node (lf 1117015867454570696) (lf 8855446074954330406990) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 141304224522429) (lf 111063493050442) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 6107389979) (lf 7084333429808762830864) (lf 8117540267814424346674) (lf 6107389979)) (node (lf 33539064504349) (lf 927847081589604404) (lf 33539064504349) (lf 33539064504349)) (node (lf 942187) (lf 860268902083624972) (lf 942187) (lf 942187)) (node (lf 3350935) (lf 846767993437601800) (lf 3350935) (lf 3350935))) (node (node (lf 1564823) (lf 8265123208911926280208) (lf 1099008064067829820) (lf 1564823)) (node (lf 1026930679425286276) (lf 8265105215404137693238) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 110016824881924623630630956) (lf 860288695038050342) (lf 110016824881924623630630956) (lf 110016824881924623630630956)) (node (lf 3506497) (lf 6567788564747913576460) (lf 3506497) (lf 3506497)))) (node (node (node (lf 2885902347) (lf 102265520676922) (lf 7969822183543728963604) (lf 2885902347)) (node (lf 91277957943849737030778894) (lf 426028) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 48933972369477) (lf 981902379933450326) (lf 48933972369477) (lf 48933972369477)) (node (lf 136905775554745) (lf 891817742196850748) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 12013723795) (lf 927847087293972544) (lf 8707691958588081111082) (lf 12013723795)) (node (lf 7010591510958326464662) (lf 1080983764853276716) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 9224371956933029609626) (lf 1135030259721961556) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 974959) (lf 1062972121699680338) (lf 974959) (lf 974959))) (node (node (lf 51131384569877) (lf 819734302656217104) (lf 8707709980683172020280) (lf 51131384569877)) (node (lf 106115557187741) (lf 688180) (lf 106115557187741) (lf 106115557187741)) (node (lf 7315726437) (lf 909832137485139980) (lf 7315726437) (lf 7315726437)) (node (lf 3440925) (lf 846777889042399240) (lf 3440925) (lf 3440925))) (node (node (lf 1581217) (lf 1008892084880769052) (lf 8707854103567829532742) (lf 1581217)) (node (lf 7896134315035445444742) (lf 1135017069743407162) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 7449731119) (lf 1062972118746890278) (lf 7449731119) (lf 7449731119)) (node (lf 3244363) (lf 8707628891700623392780) (lf 3244363) (lf 3244363))))) (node (node (node (node (lf 1138823) (lf 3490139) (lf 882782499758440460) (lf 1138823)) (node (lf 1324114368627269638) (lf 900825489059872796) (lf 1099008065946878040) (lf 1324114368627269638)) (node (lf 120410416439435) (lf 123158187999296) (lf 120410416439435) (lf 120410416439435)) (node (lf 7718199347) (lf 105014769811498) (lf 7718199347) (lf 7718199347))) (node (node (lf 9887652997286160605194) (lf 10940022812) (lf 8117513229723985657876) (lf 9887652997286160605194)) (node (lf 32439284441139) (lf 1080966172666970156) (lf 32439284441139) (lf 32439284441139)) (node (lf 135804250415315) (lf 138552290541646) (lf 135804250415315) (lf 135804250415315)) (node (lf 16980599003) (lf 909834883244310596) (lf 16980599003) (lf 16980599003))) (node (node (lf 5838921751) (lf 1008926174237950042) (lf 8117540263416377835562) (lf 5838921751)) (node (lf 16711688377) (lf 13423198254) (lf 16711688377) (lf 16711688377)) (node (lf 1135030266232520860) (lf 105013292728328) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 8658067569) (lf 129757338239080) (lf 8658067569) (lf 8658067569))) (node (node (lf 103914386137229) (lf 981894679593959440) (lf 1062950674377801784) (lf 103914386137229)) (node (lf 11806492703664705601592) (lf 1008926169741606964) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 16577781927) (lf 1004396185324437524) (lf 16577781927) (lf 16577781927)) (node (lf 3391789) (lf 1062957271447273480) (lf 3391789) (lf 3391789)))) (node (node (node (lf 172037) (lf 3309929) (lf 8707854071681992327180) (lf 172037)) (node (lf 58827831894059) (lf 113260167282716) (lf 58827831894059) (lf 58827831894059)) (node (lf 1071978770998018190) (lf 9150548936441364922432) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 136355885498596) (lf 972882534818578482) (lf 136355885498596) (lf 136355885498596))) (node (node (lf 3154239495) (lf 119857706909740) (lf 7231925408891845099558) (lf 3154239495)) (node (lf 1089973376418857106) (lf 119860189937708) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 66526963769429) (lf 138553498501216) (lf 66526963769429) (lf 66526963769429)) (node (lf 14020102025498287898684) (lf 1004421477447696454) (lf 14020102025498287898684) (lf 14020102025498287898684))) (node (node (lf 14564139169) (lf 79168327221264) (lf 7231970451485188653106) (lf 14564139169)) (node (lf 138001260044443) (lf 1008906378532012084) (lf 138001260044443) (lf 138001260044443)) (node (lf 141302345474265) (lf 122609640030216) (lf 141302345474265) (lf 141302345474265)) (node (lf 17248952513) (lf 76972793364488) (lf 17248952513) (lf 17248952513))) (node (node (lf 778263) (lf 8265069165716397735952) (lf 7969939299124273365052) (lf 778263)) (node (lf 1630403) (lf 1117002670965456950) (lf 1630403) (lf 1630403)) (node (lf 16040943819) (lf 1004423673115541524) (lf 16040943819) (lf 16040943819)) (node (lf 3277113) (lf 16375414792) (lf 3277113) (lf 3277113)))) (node (node (node (lf 11208417415) (lf 3219847) (lf 6936777493816350752788) (lf 11208417415)) (node (lf 59927477723179) (lf 8855419025868775440412) (lf 59927477723179) (lf 59927477723179)) (node (lf 102157552558725185994768402) (lf 16913072252) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 16577781943) (lf 909832140437930040) (lf 16577781943) (lf 16577781943))) (node (node (lf 10035172900632860393480) (lf 981884785264377910) (lf 8707854085975643488294) (lf 10035172900632860393480)) (node (lf 93694038668630720082395158) (lf 1117005965339246636) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 104576584825608357357895706) (lf 9298239990318203011150) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 139104127525053) (lf 1062960569982378058) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 14698127515) (lf 837748699420852240) (lf 8707854092572713254962) (lf 14698127515)) (node (lf 68723570860061) (lf 1008911876090232884) (lf 68723570860061) (lf 68723570860061)) (node (lf 1990885) (lf 860280996711710732) (lf 1990885) (lf 1990885)) (node (lf 3260681) (lf 882798990016725000) (lf 3260681) (lf 3260681))) (node (node (lf 8191210140627507527822) (lf 9298167898639304491024) (lf 8117540277710028996676) (lf 8191210140627507527822)) (node (lf 47834057990151) (lf 9150666024534118629430) (lf 47834057990151) (lf 47834057990151)) (node (lf 13429788193594314358828) (lf 882810541465698342) (lf 13429788193594314358828) (lf 13429788193594314358828)) (node (lf 3195205) (lf 7969741114352389636108) (lf 3195205) (lf 3195205)))) (node (node (node (lf 10403029131) (lf 819744752043212816) (lf 1098979474080727060) (lf 10403029131)) (node (lf 11745419407) (lf 123151745187884) (lf 11745419407) (lf 11745419407)) (node (lf 46734814781461) (lf 1135024767264325718) (lf 46734814781461) (lf 46734814781461)) (node (lf 136905641107641) (lf 945860937725395004) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 14161436819) (lf 1135012670153392192) (lf 7748479281151949111338) (lf 14161436819)) (node (lf 9076653868811560468630) (lf 1117015860944044076) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 68725987057755) (lf 9150566962934502342742) (lf 68725987057755) (lf 68725987057755)) (node (lf 2105591) (lf 990910678095855704) (lf 2105591) (lf 2105591))) (node (node (lf 85837127663781805736280084) (lf 7084387473004291375120) (lf 8117450199120411656248) (lf 85837127663781805736280084)) (node (lf 105565801365660) (lf 16107044916) (lf 105565801365660) (lf 105565801365660)) (node (lf 893029) (lf 1004418175020449804) (lf 893029) (lf 893029)) (node (lf 3408159) (lf 945857082320945160) (lf 3408159) (lf 3408159))) (node (node (lf 1368227) (lf 95667980976156) (lf 8117513259410799607882) (lf 1368227)) (node (lf 119310502125765) (lf 136351925076026) (lf 119310502125765) (lf 119310502125765)) (node (lf 16175194287) (lf 860285396771553322) (lf 16175194287) (lf 16175194287)) (node (lf 3244369) (lf 1098976175008923660) (lf 3244369) (lf 3244369))))) (node (node (node (node (lf 1335435) (lf 3408225) (lf 1098987170125365260) (lf 1335435)) (node (lf 15503581351) (lf 8043645193033766928412) (lf 134156257165416) (lf 15503581351)) (node (lf 1053955576127045770) (lf 927847081992372288) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 16443662515) (lf 134153237774378) (lf 16443662515) (lf 16443662515))) (node (node (lf 86321394720901) (lf 1116982328255512604) (lf 8117540251321749930004) (lf 86321394720901)) (node (lf 63225878454323) (lf 927847081589604396) (lf 63225878454323) (lf 63225878454323)) (node (lf 135804250415255) (lf 16107044948) (lf 135804250415255) (lf 135804250415255)) (node (lf 16846250203) (lf 1004423676336767044) (lf 16846250203) (lf 16846250203))) (node (node (lf 1761431) (lf 1080987063388209219) (lf 1098999266766716970) (lf 1761431)) (node (lf 94902964506261946789871642) (lf 113261375242286) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 1826911) (lf 105014769303560) (lf 1826911) (lf 1826911)) (node (lf 8658034785) (lf 134156257845356) (lf 8658034785) (lf 8658034785))) (node (node (lf 6936696433977169445004) (lf 1135017066924834832) (lf 7969876248729490063420) (lf 6936696433977169445004)) (node (lf 12953559225) (lf 1135030259721961524) (lf 12953559225) (lf 12953559225)) (node (lf 1621357445551800420) (lf 860290892853379092) (lf 1621357445551800420) (lf 1621357445551800420)) (node (lf 3457327) (lf 134153706717192) (lf 3457327) (lf 3457327)))) (node (node (node (lf 13221601413) (lf 3244397) (lf 1099008060846604300) (lf 13221601413)) (node (lf 129205167055019) (lf 123155772080156) (lf 129205167055019) (lf 129205167055019)) (node (lf 7583948817) (lf 8855446067257749012544) (lf 7583948817) (lf 7583948817)) (node (lf 8121147507) (lf 105015306682418) (lf 8121147507) (lf 8121147507))) (node (node (lf 11745239183) (lf 136352529055788) (lf 7969822193439333613606) (lf 11745239183)) (node (lf 4094074931) (lf 138551887888428) (lf 4094074931) (lf 4094074931)) (node (lf 15101272279) (lf 963883575726997582) (lf 15101272279) (lf 15101272279)) (node (lf 139105067180253) (lf 1062972120894373958) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 118759605059732) (lf 9664036880) (lf 8707709977384637136946) (lf 118759605059732)) (node (lf 9224227824150619963546) (lf 109963645501492) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 9445746397716005191840) (lf 122610311200776) (lf 9445746397716005191840) (lf 9445746397716005191840)) (node (lf 3187075) (lf 828743699054886920) (lf 3187075) (lf 3187075))) (node (node (lf 1319055) (lf 981863889644453904) (lf 972880880585080892) (lf 1319055)) (node (lf 1459221260487139394) (lf 927841584434233398) (lf 1459221260487139394) (lf 1459221260487139394)) (node (lf 15772246187) (lf 1062930883168428052) (lf 15772246187) (lf 15772246187)) (node (lf 3506491) (lf 6789068428839538032652) (lf 3506491) (lf 3506491)))) (node (node (node (lf 1188959098322862084) (lf 3539325) (lf 8117369114535909539860) (lf 1188959098322862084)) (node (lf 7315234829) (lf 95661001654316) (lf 7315234829) (lf 7315234829)) (node (lf 120410953375891) (lf 1008919579651211342) (lf 120410953375891) (lf 120410953375891)) (node (lf 66527500640313) (lf 105015709335608) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 1204243) (lf 12483584058) (lf 1099008062591434790) (lf 1204243)) (node (lf 101717107957927) (lf 123151745450028) (lf 101717107957927) (lf 101717107957927)) (node (lf 138003542139083) (lf 1080981565829988436) (lf 138003542139083) (lf 138003542139083)) (node (lf 9445872513899808129212) (lf 134155385520202) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 14698111115) (lf 927820693310439440) (lf 1099008063396741170) (lf 14698111115)) (node (lf 35738221912093) (lf 113263120072756) (lf 35738221912093) (lf 35738221912093)) (node (lf 1990887) (lf 860288693293219852) (lf 1990887) (lf 1990887)) (node (lf 3244301) (lf 828760191729549320) (lf 3244301) (lf 3244301))) (node (node (lf 4362346513) (lf 85765396987932) (lf 1098999268511547460) (lf 4362346513)) (node (lf 118211393167559) (lf 864793388674187322) (lf 118211393167559) (lf 118211393167559)) (node (lf 1135039063399416036) (lf 1004413778718703654) (lf 1135039063399416036) (lf 1135039063399416036)) (node (lf 3342661) (lf 1098969577939058700) (lf 3342661) (lf 3342661)))) (node (node (node (lf 13624270987) (lf 109960827002896) (lf 7969840197942238478356) (lf 13624270987)) (node (lf 131403384971407) (lf 864791188308672556) (lf 131403384971407) (lf 131403384971407)) (node (lf 51132995510293) (lf 1080987069293920352) (lf 51132995510293) (lf 51132995510293)) (node (lf 9445854497302812229816) (lf 990896933999181884) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 46731190509573) (lf 13423108180) (lf 8707709972986590625834) (lf 46731190509573)) (node (lf 66524816023607) (lf 837765192095268910) (lf 66524816023607) (lf 66524816023607)) (node (lf 68725718605853) (lf 8855446081551400173658) (lf 68725718605853) (lf 68725718605853)) (node (lf 2056439) (lf 1062968272133914712) (lf 2056439) (lf 2056439))) (node (node (lf 86322065875085) (lf 7600923328666862616592) (lf 7969885253729721565240) (lf 86322065875085)) (node (lf 138551150198940) (lf 963883575726948404) (lf 138551150198940) (lf 138551150198940)) (node (lf 16443547845) (lf 1004423672578670604) (lf 16443547845) (lf 16443547845)) (node (lf 3195173) (lf 1062950674377408520) (lf 3195173) (lf 3195173))) (node (node (lf 6778429485) (lf 109961632186396) (lf 1062960569982451786) (lf 6778429485)) (node (lf 14497161414) (lf 927851487286640704) (lf 14497161414) (lf 14497161414)) (node (lf 16040911023) (lf 1004406082405629994) (lf 16040911023) (lf 16040911023)) (node (lf 3227987) (lf 8707691942095406694412) (lf 3227987) (lf 3227987)))))))
set_option maxRecDepth 524288 in
private def p37277 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4d9e2968529099d4d962f985f10ad54d8e1c7811d05dd4d860a88024a6bf2084426c84f10994d7629081dd0a0614d27a4d35d1e9205bc0b88f249e933d240b58f34a6bb3d04797816d1f114d6e1388246a6b342448ee847123a94d5e85391df08ee48229aac6f70dfe1b6297fc3ad0072041c97f83c488cf18a423350d3a096434c23b90cea6a7371c77a84771d6146ee84391bb08ee469a233c0f708cd4d4627e85031a014d3e29087250a6a4acc1cd534d807a498a9a5c529099207c4395853e867b0e3419e53498376071409c53478386074409c5345a6764d0e0f281c503454d060768468a67f14ac2968462a67b165c2c987109f2711c423b8f92a677079409c5339877603b423353378d320cf2954c72925514cd639683aaa6670eec23353318b1201342d0932f80ca4cb641b875990361d623a7d01f084e408a30ac0b104d916362c6861505a6154410c874f105d0cfe1c6833ea6570e3434c833ea65305540d253278b7e021412553258e2a1ac298bd317263d4c8e2b885a0a64317fc2fd856a87830eb41e0531f80d608ea2a1c7350a854c764c78a27011a2aba98dc9d5011a296a98cc57107894c5e92b875ca62b1bfc37a8682a62732b465d84f719654c4608f84a8a61f0e3430d861f06814c3601a83c6a61706ec0e2813aa61301cc11d43c78aea0f1a3eec81b0fb94c1e0dd81c502814c163b381068ed3206c3b453038af61b4c31953018daa18d297fc7df0ed71f143b552fd9f6611d47d552fb8aba157c35252f9820205da97bc4b70a694bd61c5873903ea0eaa979c7390a814bc639686dea5df1c6c1cc52ed875a15d41e152eb8aee16ac035928f04724ba692b877ca5cf4aec3938710a5cb0edc297852d07e94b7e39c92dea5c701cc11c47a590aa1e92970cac90b9232da96fc52903ea150a96ec1ed25b7030406e41438aee479209fc13f037a050a96cc0f708d50b6e1c382daa5af00bc1e192d580c24b4e3a987d6a5630e0c95852d1805e0f0a967c3b700aa032c1fa42ad804a491415682f2a59b01ec20e52cb82ae054c20e52c98a5a179c012815103ad4b1e220843b13414b163e3879b90c61e6a961c1c103a60372960c81f0edb21743b652bf83de4af608f8140a5771a54349856a815716dc30140a7814e004405552b980f6107a95bc6970a1e1b7a21ac52f019610d295ac07b08414ace3e78823904a208a958c1e307394abe01e80e700494ab608e81ef06120502955c691029e0c8a954c5f10e214a9e295838d0d461c421e7c041079d4a9631480f7056906a630c856b0c9618da0d3c1a7037606a2951c573040d4a86102929f80c64a763bf875390ae1d4a94dc0eb253300f40cb810ea52f013403246858d321c42340c6850dee1a02949c7290db11d0e3bf87430fea4a4a94ac83f0f014a4e06984478c12111a837d06f23211d1610287810e8a1d7c948c02901a60252947c03304be0822946c5a90ba14a2e0f7813ca51302840bf818b03ad4a1e1e185d524ff1f6441fc849107d49e6304859ea0df49fc2bf9175007615b48378204a25f07940f78376a0df49e42bf9175007615ec8c7856d0ab615642aa825f04a609747fd90eb22d2092c193912f040e0b0c837803d032e0284921928583da0502941c253040949e62bf917500760eb42b683c30af6463c93c857f22ea00ec2b6874b8fba1d2c940c785040949fe3c2874b0fba15fc8ba803b075a15b41e1527d8cb204a417947eb8fd621543ea527b8c12174293cc25304be43ac03c8ffaa4ef00d41288579040949d62b3855707a549ce31386a3056d49c632c8129095149be0ee81b90a6a1dd4431881ca4db04243b3c783108a1d9a935c03f079d49a634b84eca4c701e405045d78a52150a2e9c3b924c5151e2eb85470ba5499e098812b03ad49962d485d4a4c716fc042841ea4c31a8419d525f8a92167a92cc07904e20922073c0e901ce075a3c4d2590f1110d630084348dc714bc3008438879b0ed41e646e18dc21bd4371524f80b2009291fc1fb247d001e0038003249d497629784348f1f490c0eb474f8e9e1e3a926c78d0fcf206c3f34791a49a1e4292dc8550fd51f861da83d28e7f1cfc3f0525990aa20c2925c3b52495495e42a8790a4ab007408752538fc61fb2400c11f03ad1d1e3a388008003001c00092518b120f6a419c74310651f8e3a187e2a49f16a420843d1876a0f42926c85510751e2e42b878aa49715fc1e9524981d6043a3d3c8550f111e4e3d388490f25491e076810e8bcf048c09380248bc7179c2aa85e2a48b04940908024a487046c08c8024954b1a5c0ab84ec87370e0c1cd463b81d60ad231ac63b0aae18d254ac1f704fa0912549caa506b20d145498a9509ea2a42552d243248a0d3455284f5154d49165f184f517c1490e5508bdf869a2f7a920c9c5138212d44de5185a30a11b423c9172a30b45d42399184a47f03ac30f82b4a47b06f40e281a4a477079408e8140a473054c0ab8420a46f06fc0e381a4a46b11cc8c4523183ee157c1558226a45f48bc91882bd228148be162922ea4671bf437a8155067948c68b8922f857e44d2916d16d0c1245ba915cc510882263a914c05300ae075a67bc30d023a04fa67accf7096e12cc67a4cf79a0212c467b5227807e0f4a912c03d021d425e2378479212d488e016803700663c92910c1e30731) (ReplayFast.packedGroup 6 0x10daa14c22d067d509e36f94258e021842a11c72b27b550861cd941f82f250763b887cea8374f541e25419823e12b2a0bc6230cb54b2604f92c8a82b05440a98024a827187499c541185ce0ad2a07c31325e950360aa932aa81715fc31b54098dee1bfc36f540781321754a02c7631085500e3288710a803188c38853ff8bde09aa9fec1e926514fee2d093f990661dfa9fbc03501314fd62de824ca7e71a8419f53f18d2e142c36f53b586c64ed29f7c7350a814fb62da8246a7d715fc1e848018a5a20029f4c71b27cf0e6c9f2c6b327c721143e453bf821a4efa9f0c22f06494f7e4078490a7bb12fc95e53b38e564eca9edc1f10a814f6601f83cca7af081c9eac7870fbd4f4e0e68138a7a31a8c27853cf8a3a13ba9e6c647022e12429e5c11d05e54f2600982b4a78f00f405142af8d3a05641578340a78b058427747778eda1dda9e1c77310bd4f067f4825f22314e763cd87b9273a09aa9dfc10b00494ef60df81cd02754eee08e82f4a77315f41e553b7a7360e6a9dac71b07354ece0f585110a814ec60ab84eea75f16641f953ad838e03729d5c25f251e4ea694a85d4a74f07cc2a053a582c21a8c27753a387be10dc38384aaa743076c9cfc72307354e763768324a7371d943e753998e4a0e6a960d2c102f14d6e07d813aa63301ec05452f783e213242eb52f38e7a1f52977c5ef04d94bae3a387daa5c707340a052d7908a207a968c07d2553021492e52a18bea10da944c5f50c214a1e1ef84aaa4df1c642828534a4b303dc31482b6a4a3003c00c810e878715bc1e15221807a4a22156c38f055921a6290926e90cf0eb49434865875a4b5a431c02d2541218638f92f689ab148c26a485d805e4c6234ac6952551216e0fb935a8c2b0e2430a48578a524bca42ac38325dd0f1e1d683c6909f097c9754849875a4b42423c5ad25c520961d79250903707e492c439d87060e72135c38904d50f761d783dc85bb0e1c16e426d871209b2133c38904cd10461d8841085b30e1c16c42d7870e0b5a190c385064109be1c4826e84d30e241344817870648821ccc38307310e5e1c18396872b0e0c1ca47d3875a0f0a1dfc3ad077d11661d9845887b30ebc1ec43db875e0f6a22ec3b308b9115e1d9845689af148c26b47d18fa61f423e0c7d30f811ed63e987b48f471f4c3d141b9904a06e2403c825100d1dc641287708f8b209440b4765904a1d92006c7c500191e1e3e287868ec71f143b1475b8f8a1d6a3a4c81b0e911fe640d87f88ec3206c3b0479f908e1e7a3ccc8470f31201642788048f57213c3d5480f909e203a422c85d10b5205642e88149007217440147bb90ba1eea3cbc85d0f2d20ae431882a8e9b218c3a6480b90c6202a3dcc8630f711eb643187ac9027211440947c3908a1f0a3dbc8450f6d206642488188fef21243fb47ef90921fba3afc8490ebd1fd642b87f490532154414473d90aa1cf23fec8550ff91bce43386f2905f21a4379482d90ca1bca415c8610de515464158550905320a42a8477b905e15423bcc82d0aa106e63bd81b88eeb1de40dc474d8eea06e2006c74d00191d263a4800c8e831d04006473d8e7a00329cbc0410fc10c7e1c2831e86470e141914325870a0c92247c525091d124e292849289231494248440f8762103a209c3b1082510361d8840c88b70ecc22d45358a4214d284bc47d212d4e0e0fc938287a70ed41e9537d8a564df29bac1e326e94da61c69368a4d314ac93445438a52150a99ac38b2669489e1da9226a62314b49885337871a4cda9a0c3bb26814ac639292b0a61316b498452cb87724b2a966c3b925994b6631492d8a56b0ee495a528f8aee4a3a939c1fb24e54aae1c292aaa5730ee495c5395807e49d21e7c3b5079d49ae1da926aa4c30e349304aa58a1e2a92140c391050110e62978438848b07e4122424983f20922123c1f9048d4e4e1dc922689d314ac27443cb876a0f2a211c3b9084510761dc841c88370ee420d463b83f618ea219c52f086510c62978430886f14bc21b42f1871e0bc217ac38f05e90bde1c782f688c70eec2314341871a0d0219dc38d06750ce61c68338844f07dc113424b83f2092a54ac07d15290ac60fd82b0856b07ec15a446b877611aa232c3bb08c90fce1db83f2895b14b425644ab8a5a12aa254c52d09510bbe1c782ee85e70e3c17942b983f60ae2159c1fb05650ade0fd82b6849b07e412643f5876e0fd21f8c3b707e10fb61db83ec87df0edc1f7441f8772107a210c3b9084111a61dd8468894b14b425244a78a5a129a1d5c38b075514fe294853e89e314ac27844ed8a5613b2275c52b09d513be29584eea4730ee491c453d8a5214f229dc5290a7515062948540a6f70edc9bd537786224dda99fc3bb267d4c9e0fc9326a4e314b493852a583f64a9293ec38f24f94e46020924a8eef1ddc0dc538f8a024d3a9c6c18103ad4e2e2af8632a7131ecc408c82510211ec642787b0a70f014c0eb538582aa067a9c1c27300fa09229c0c5970cf90f4e2be83d2a6ff17642ed856aa6fb057c934537b80b616641fa5379818e030c01243c5875a0f129bbc38f0c9e047417953758a421c9429a53738d2e143c36e44678776119a9b8c35f26df140c9a7536d83b60d240a481768ee71f4c3b9534f83c64d3a26ac14f0d22112c26a536b83da04e29b4c6990675)) (q (ReplayFast.packedGroup 6 0x89c02280170032093415c8d491d823c647238f1f1c3e0ebc2c4802d0b56094c102877d0e7e20a41ee8617090e4ccc77854ff8f0220fc2e854fda7f2167aa7dc00f07a153e62d68410a9ef004c3f054f58e7a53ce3be8206a9e3346c0e781c10fc20104a77c22902714fee2b993fb254553b694e8064a9d74a7410254e98a4e02e40dc54e7848a37daa72c2471bed538e07082c3296d53863a48784a9bf0e3c1c894dd8b32016c11354db806e0b1ca5b54d98aba005c11354d78b664ad2a6ac57704124a5493254d3802e028aa68c77d0f0a1e0492d8761107e104404a843f0ba1533ea0e8176a99b01b4a65c7850ec20262a64c4d92569531e0698062a98b06741c6838b294b1b541be54a38afe489a083c037020d4e4e1c6838f01ee18a415c4df18d4e0df22e7c83f0b9d0016001800504761e4c15347a38f4620ba6f6c38d072252e26f1c38d07224fb26edc19706ed375e30f82b29ba70e341c583769b9f501404c4dcb80d602626c8c31d0b564c7a68dd4a51b96378c15e8dcf0632346a6a9c75f0f01346e6c894a51b96378c6f882bf1ba6346c0168d530f0a08142bb8de91bd93646a528dcb1bc637c415f8dd3058636441c6838b06ee0de40cb86d32945354e68d802d0eb21f746a98dd70af21f4a6a9d4a51b96378c1618d91057a373c68d802d1be204d40e7870f03a61c2c2bf8637297e157c30e80651aa612a4022804d2726376c92e83f49bd31b4c31a4de39bd215cc6f18dd700764a8ca61c7850fba1f4aa60c199244952f63688634a7134e2496054b38c3a1b4431c4de39a3652f46f694b31bd215cc38786fd038200b495187850efe1d6441994c100ca01346ed83f71bc6175c3088609173a12dc5c754c18c121692a5fc0d300cd52f61e98041007e0e340e081c9071652f4a5f8dd30dae06841bb54bf9b22354c0e081c9068605ac12d819f13bd52f66c88d53071a07040e4838b2976374c0cf816b140f27f44fd834b140d52ee1c6838b06f152e603c8244a96f041c3b392a2a9674ee4a5954b58b1201341ee54b39bda37a438786fd0c2218245b454b18ece081aa57c589264552b630894ab87220e2c14954a9892a4ce2a53c61701ca1162a52c38d071e0acc30f8df0a94737b412f8d52a9431b4c1bc549f8c3a4d02a4ec35d10a931861c2868b1055317e62f8b4b06962cfa62fc35106ba2f6a4cdc34b022e191c14b82fb05b621543d687c68e971d2c4cd8c5f087e26624cdc441087626423a5c99b18c210f463f43bf80761d2c1df549b88c212b2a00c6272801526634586b2a92f00dc1005495838a13c2a49c11f02755216032947da53a081a927c1d701e2493aa2cc1610d4613b2a24c71928b150ae05d80bd00494e6e9cd839ca8230524345832290af07d442b53df83d614fa9ccc1f30bad4b862be85dea583191c08b82dca55f1eec4164c8580f207e49574c63990a10ec63152a9887628c27e2c1dd029613e466ad2c10a69331e9708cb2997305bc0b88fc4995f04a42564bf78c861992593c151033d03c607a80f103ad2a960d2932902a6092a488c38d02aa075a487c50d0a81243606485f528551f360aa833e8f1f13241e845c7998e10f44e245c5a4625042027d3b32552013ca3b458d84360a0218fc1170c8e4f7c3e5404f9972079c9548cd50a5e0304142828b289251f404f809d121e24445938c1b121a2b3462a85ed03c650fca0687cd17ee17142e3822f068e52149cc8caf0f961f1c5528157101e1e6c3dc844904d209ac02781b3036a0c7c2c69493086e1c3c3c7549387aa0f7c2498ca8a87f09242fc943e99ab4ecc65a8cb90876325265cd2a9197126e64dc8d0713b210f466a49b99372110421f8cd09373275421d89b8a92318040658436a8a7045ca29548fa8ba48baa46c293291707a41ba83132669522619294810735521e0f19485845e0d1c348814f2732520e19294818f761f22a3fc0790f311f36044828b19722fdc5938c1b0f2a2b323ccc5b504911e562f68347045e098c3ca87990f361f3413581af273d4aa614792a8a81b0dcca06537383c64e62954c9ad28fa0a34143872903c210f4a3f85c30bb218345938c9518362b3405892a917ee091c117947b068e022406993990f8e1e6c3dc826b0dda0c940a78caf26e61b4c7ae53738a1e1a5c2978aa51bfa4dcc0d392370e22187499c84a1086d4aa634c8373255151fea3e843d0e524a2464a547da76632d2954c155265651bc9548248a8f708bc1a382630f2a1e643cd87cd04d61ba41cd5477a8ee26b2a3cc155266d51de65a8441197125d617d8974a8eb187c31b5473826a08aaa38c14b09fa4be2a37c1c727060cfaa36c1170c8e06e43d982daa8c7518c0ad82b0a8d715ec319546980960862a31d2a528c60acaa33c5bd0495519637f86530cb24ce427654638c4e13b2a30c6ff24e60bcaa2fc2972555515e08b9456a8bb03ac158545b825212aaa2cc53525ae1ac2a2bc525070a191c14b82db0f6a20baa2ac61f2605514e32382daa8a3047c943544f838e13baa26c7630fbd512e41987d6a893079c96d54478e0a1b7aa22c1eb27dd510e01f83d2a8834b5c29a543f8b7e4972a1ec59507e550ee39a92f6a8730f8c219543789924b7aa1ac72b25ed50ce2aa85630c6d4f1612482450b7e4f12a18c687067d50be14785e2a85b07940d1542b87c6) (q (ReplayFast.packedGroup 6 0xdf40b28109a96204226cfc6d31c0d083e072820e93f315e401d82048ef7094c2cec579077d0f0e0ce94a485a7506c104420f8c2e116a0b4c23102d239ac6b18d9f041e3a1c01d85791c460b0c10387850fba0eb41e18e82854715ec31c420f9b3e00ec2bc8e2301c20b0c103877d0f0a1f74693953b1bfa0eb45d1804b0e7a01cc73985b3078a11dc23f8e77299239fa0b4c231038207242ce8d671ab6353c0cf803b0af20afc70d82090efa1e143c3876901c20eb45d189f9059e0b4c6af8e3f02d20c741078d5682d30e341c58b3d168611f40b4420f97460e341c8838b05460d24580820f041a1dec39e85a700d2093271fc0e1020538ce1c6838b14d229ac1a489de9c37093c12e8d571bc636122cec2310b3a38cc1278e1a9c6708c471382bf071a37b4aaf8e009c3737b47004e078af637e62d985e48b3b0e342ce8df91b320afc5a1831d2ac937e61c6838b05922d0c5a8834714e516766fc8d991c8e11dc719861d08fe38ec16485790076081c3c0877f107e20cc703824f0b3a1a9c3688e431c1716ac2ea459d974618d431c865d0af638fc721858b0c121672703cded1bed37e65d1838d071e0e2c15f95632aca11dc23f847d1bf20b3caa74df99c1615e401d838d071637e4703825d0b5208243c0883f0baa29a41a58a6a9c1754ec70f8e0b1c2615eca594e079e3e398c7758eff1c36187433b95691d7937e66fc95051d7a3b6c7648e570aaa158c33b86369bf3387c7058df91c26383c703861d299219dcab4c5550c6d559e33b8634aacb37b46ca5563857e0e34ab0c24f2abf0c7453441698632040c5bc81692ab5214e3e8885290cf16ac433555d826a1002aadc7210cca556642987d10739555e390839caaab134c5c555538fbe1dac082555182ca0ddaaa7cb2d165e0d1c533554d871a0e2c1be4e518aaa39424fcc38d071e0e2c5968b2f069227e278cc0ed298108c668d82312a7e3c62aa5c013003a0292aa4c5ab0ba1551e00b80a48147004c00e80a2aa8b0f149758458aa87004caa0c01d015154fe1c6838f1bad537e2ab94de9d7b0e341c88ebcaa7b0e3c1c6945c84630e341c7945d04614e4e025806484630e341c782311bae370a778cba31623082c11542338076506c9514231aa7a00ec1d68ba30b164e4c1c6838f07220ac415980df003a184c2b1861f049a362c70f8ef108ee54fc10283c50faa20a41188233162154fe1d6877d0ffa20a422d85ab0b5a134478f94d71db554f614a8e5eaa770e341c885b51d7954e612f8204aa6f134c2095535805a08143be87850efe1cfc3ac88331049494e0269252aa2f1744a8b8842aa67162493c5265813213fc93254c78f0a1d64a63553180c654be996859eaa5b359c1288e00a5230ffc1e85253884e0f6a767c7612521001e2d585a91c2e54147674005863a0012000c427000e494c00054ad8e1e1bf4a564d6f9aae54146b7552b8b12167aa94d2530821209602685891049549e30e9332a9ab1aaca6a55258ac6093274ac06b00da3804a828e94a5ab00bc96a83c4aa4700bca8055218aba1792a78c38d071e0e44a6cc24729b209125d1d4f11746346e2b985791d412e8ea788ba31a35547e2ae85dcaa3b18142f055198af618c4a88c5630bb954262a9855d0bc14ae62d992b8a9bf158c2f24e918af61b443184e2b806e52125d1cba31c563484a6f8e911a5600b4a5dc04d290939462b186329c5754647158e27057e0af47568e6b1ca21b4c7374ec180d65382726c6d3297538ae71582bf05860af4760857b2a2252ec7264e6f863218d2726c03b29be3a0c7378e4d1b3e04d473d8d272a120f1423786390c3a39daa88c03b29be1b4c3688e831cde39346cf8e7f026a39ec23c83c52a12349a760c03b29be3b04a888d48aa371b4c31c4e2baa32537c7238e2b1c7e547401d951b040954761c6838b1bc637dc12794a11c45546e2bd87850efe1f7441983c5295e197431b86350c3a1b4471984731c75539e3c294e58fba2122a61d41b040d348601d94c3040d2e8e5d18d20a5ff11dc97f4d21a9be0e341c88e2b1cbe5464721803b29ce1574690820504a65392690d50d1a41539e01d838d071e0e4411380171a425434102825329cd54661c6838f07220acc158855f2a2b00641134e5f871a0e3c7568dd71c4d38ae1c6838f1c56375c7604ba397463a846a0803b10921f7c3c38229040e0af472f4ebd80f209326d3d4ed040934ce03580949747369c6958d4517463af469955139066167a75ed5050076544c68f4d2fa98608125d1c03b075a34bc20185a91d7a54545d1877b2a2f1e1c1024d2fa9be16246974ebd8e0a0e34387838f07223af42ae85c1044e005c12255158076542ea61820897470e341c7829f05362e8a75ec38d0722094c1238d1e9b4f537c1c6838b2a163a4475e803b0fa61f7c3c392a3040a0b0c15f825f1b4e39bc6ed8d6aaa27094c10287850fba4bb2a88c04d2a1f54043e9550d805e541aa85c589009a00b4a858ea72a1a1df43c2877f0e7e1d644198825904a018c21f859eaa1b0e341c592a3040a0b0c15f8da31cd60ddc12f81971acd542e4249509805a1624026839107161f7c3eb875b1066018c2cf80cf0c0a0a4aa83c04d29d954161c683912a0716fc042824caa031f7c3ad8064a9e3346ca6f838d071e0e44a7885530ada15542ab857f0afa) (ReplayFast.packedGroup 6 0x14b465295690a5a14bc21d8c8caadf11dcab6cf1d2ad7542c774409380c2024c3af8754aad314b4653556583aa070c06e545f8d224abca2f556383aa14b40e1852f0876110406e89b2aabf0754294852d038614bc6648cf9087e03744e4555580962192aa7c723072d55069f186b0a9d753ac033553b8fbe1d6c94b553788de54746bb54bfa97e360aa8ec52d0a565342a85c61d267d53d60cf8514a9a303b423254c987764b62a62c6d70336145aa5fc03b0ae21f4c3ef875b297d52cea598d6ca97f14b42978d15252e01946b6804b29674dec6aa54b18a5614bca52c5b308355286294852b0dae144aa25c7190d6d5086395851127bd4f9e3518161067d4ebe38d868927cd4aa602d93ae90c31484280886126be1992514d2a914514f5e39786828d0b1ca434253ad861a0bd298fd44b0b3d4c160dd93aca5d3014410b528180da54da936c7bb0645494e1288f5a9e3f01b42d494d088bb096c22e4edb8ac6092a76ac76125013b0619393269d7b1da40824e778e5e19ec739c7070c2136ae12f82348c7f16d431f4d75889213cc6ba4d7d8d2e13a26bac4e9109f134c64d47c58b6a17923a1c5b50bc1190613887988c7f54742cf44d78ae6081222ec2c902d649b410444478b66107a181c5bf084108d62b7953327f208120b3c03f0082009c0098011001e154c2b685550aae15fc2be83c918961d0c23a847102ce08d47dc8f3b1afa097c9478781107e0c0c2a7927a86074a3c3bf88330f0220fc3be87fd04be038c70f8fa30842134422e848707e654cc7cf4235801e0044013874308ea11c40b38303207e15b42aa8235040a1dfc41985531b5608d4102877d0e7e1e143ac877f1066209480f83f3090e1e0441f87fd01c6117426884211c3e408a11ac0e304a609747f8901304960c6c19382351fed0c0e00880270e8615542b68303088e08143c28759297d111e07180270022096c12891cf224a092c18d832722be08d630b82c3046a0a9a181c011004e1d0c23a847102ce15b42a9825f040a1e143ac8447252e009c12f82050f0220fc3c287f9001e387c8f483f101a60c0a223c0270ada097c10287850ff2034c2aa8011083e0c0e212844682cf038c2ab85550ada154c1d9921f207a3edc12f8d7502cd0256036809482cf003c947877d0ffa1e9c071802700220ecc0b390dd00961cf4035806d2246480421084d10606099410b854b0b1e11748f9848707e50c0e008824882cf003c94787830f6e1e143b4877d0ffa038c01383b3109e089c166822923320c0c081830503b61c840b5816707361f2c3e7884d0f8a198437586430c7e190422e88290b52135a427c26504e2213c8914743a1561d0c7a64745826e04bc0eb47438aaa15b47e58745215a425412f841f040a10943a14e638a26055c28e4e438a26147471dc15709e11d16856806d04be1d12717c00b00c9387e2d4927a9c37162c02582169c0f0dcc15b4df780da16a42084dd38b1201341ed4dbd8b12494a6dcc5ab04b24c7a6dac58b28d136be2c485a09b57152c93c4d958f161d026bec25f05860b247b68f8f056e0c6c1938d7d1eb935d6013801305860b241638d7522ba47348cc82df056e4374193804b22463b041024d7d8b560814974931e9aeb0b0c15a915c9adf047c2534caf8cb232ba6b5c03b0411357e019802d1e612c1e07282bf054e2c1c1044d5b807a550408744039cfe0afc71d42198af200ec38281c91ab6086415f82bd1ac6357c6cc81351afa35e423c8d6b1aea527c27784031ade506c2bc803b1c9a08141298d849ad711e42bc803b1ad6365410792eb0789365615f8d631c9a36142bc803b09a64a0c6b74d6b88f2506a11acb07040d08666ca8d631b3235f42bc803b174636ac6b78daf1aea187411a84791af204d4a548d5f1ad60b3c2c78051040e08643c5877e846b0e341c78b3316860a8411a4daf88e6039411a4dab9afa1c140e4840309de527c6ba84732aa936661c6838b033652926cac5790076386ca854d4f8c3a13649a04b0d80760f021e1c5790076081a119c7210732214c332416982d208cc1e18da2960f1e943be43c38462389c07082c3006e0e341c5837702ca040c68d94b0846705a411882331a9e08c46ad82c307862c32433c74d0f8d08d65d1838d071e0e445998b43046a2c1a1e1c0e1058615e401d847f08fa35f46bc8d8b0786357c3bdc67726010f0e5d182cf040e1df43d387a5054a152c10c804b1a2508ce1c6838b04661dec6cc847f1c760f0c723477b84661dec6ca88671b6a53146e1486788e611e46e18daf1b6618747788579007619dc31a93030d4e36f412988669b2b15e401d82c301c2081c3c287691ba605940814a8583b650823bdcded071a0e2c6ca847f1c260f0c70f42339bda08cc6ca8ded1ce637da119c2330ef6391a119c77b04662a14586c5790076398a119ca85046636e211ac235161908ce2bc8232974b15e401d93d6950b0b0c6e1477b8af200ec1c6838b1b561dec1e287df0f0e27e412983790da636f23bdc07317460e443bd8e07058603845428b07161b15e401d83ad041a53d2542c38d071e0e445d28b0d045e2a12703c38d071652847214dab9cee15e401d8e2f1b560b0c0708e071daa094c1694e078af200ec1c6838b0da6381a73bc77b1b3e36f47218e738af200ec1618e63840e395e07093049c0f)))) (q (q (ReplayFast.packedGroup 6 0x14b4297858b0b12364c9bd8da8891714ac297842718b91156202808903aa14a40e1852b0a5e350c22a951d1dbe336c674892f07ee03742458eb51a6e109c06989b1136e13d44da448b880a350c22a8edf19b633a4497848b1da524be37d8709125e4d9a245c08903aa070c1fb8ec501ba353421380d309153b4e2028d431dbe134c66d8ed319d3547437d87090a5619ec7848ef509a611b46744cdb9a86101422a8edf2a3a3bbc294852d0a563c2477a846d19b53bbe32e951d01120754294852d038614ac29784cf07ee037477a8d4d1d8a134cac54061809a018222acd43080a3ac422a8eef1dbd3ace296852f0b1616246ef937b1d653bbe03885712a3a3bd401a847325021fac1e24455880a547477a84051dde3b7a1ebc45507ae1cf2777cd43080a3ac401a80710ae211cc1e287d50ffa153c269845b001635343ef875b006a0192774c52d0a5e162c2c48ed99bb24dec7494ed38df61c24497852b19d136ee296852f1bca4dec75b4d838b1616246ba4cdb89a6339425a8cda9aeb14b42978df526f63b126a1c4051e2524be09a867c8fdf14b4297858b0b12379c9bd8eb8880b01c449793911a861fbc74f803500e215c4a858ee500da0ec4296852b0a5e35d464c8c9b19160f142298455080a1f5439e8829008a0f5c6c14d759aea542c772852d0a562b1c2258ac49aeb097c128825b1e1e3854740857b1db11fbe6a1806d2a161c0c7698571006a35d46dd87d30fbe1f643b187ef1dde15ec730809904a2096c7068e791db31b4c3e24e618a5214ac27e8503195536eea8580891b7639847774d7588e635d2769d50b01121c0c29481c3039614ac74d84d31aea32ac2808503196228f40d286d31d56097c5634ebb8b6a177a6a1d50b01123b1c7668e9908e6350c76c8e618a52070c0e5852b1936327427b84f91946398451c4d43aa163b1c7668e9908e6097c56147ef8fde1d7c6a14ea586320502742c3d507fd398636981a493db133431a492faa1602240ea81c3039614ac6db8dad034236c426989ed1cc2346406e80d3125d39866d68db72a1636c426980890e0602346ba81d50a52070c295850301ba273a4f6c4d30a5214ac56e89ed0a062bb2720c03304093866269820e9b7700d41e287d50fbe1f6492d87631a8720fc6a14d838b064b9475c4d6b81d60ada6a1c06d0b52104c12f806d24c9344673a82bf1bbe396471882df247d339e2bc8d6a991b14a42968c71087631ca4d9d4a30a52070c0e5852b272253d23edc0d3084e122c4d8405180a2163c1ed4747807e0f4c246448b8a5a14ac29789b3089626d2203c80f0ee90f1e2d487ff0e8e1fbc3ed841300060f1a038cf0b0b861c3437d861119ce122c203956d191a11546a18f0b00e23a942ba8e191da616a41d8852d0a5e00bc42487d524b610442138ebb26f637ac025873c880f339c78580711d4a15d470c8ed30a5214bc00484071986331422088651a85339e78580711d4a15d470c8ed30b523234ab78dbb2a3a3ba42258d43005e21243ea87df24b61d6c209800900c9123638186fb0a5214ac2898515033a1b6a245c52f0a5633042948ce50e1a1bec3088ce680e301c478e40d18aae53da038d56b1e16170c70c8ed307623234688870d0df614a428f852f1d0a3bf46a18e411b764d1c071802b05f219dc9b383f70c223aec246848b009a360c3f8875b00c2033c06a80d1137200343338071109a1dd26c1ce851dfa39049a3867726ce386476983f71d76109c7858df72946360a720c57f1a863c2c020813507a2398426683f728ea3aec72095218aee00b415e94ba9d0b15fc64681d10a5a070c29784af09123aec9bd8deb1a8604ec0a0804b008254849728019021e00b478580650ea61dfc2bb820504be09746c181971d0954862af83190c6d3c5e2a995209e1755b47858f1c99cf10ec6734f0b9e2e56247858e191da6134cac7847508e636ec9c88ea4ab1f14a4295852f19ca330421e843b137e0a3c673558d89a611cc64d558b81a6109c4da4a4d8112070c0e5852b01f605b40d084d308ea2932ac4c5290a56561e3688512ab0715f49cb54a18a52070c0e5852b0a2a52840cf5581873e0e02986c55f05693866296852b1c323ba4297930d08460074232530d9c323ba42b1933e9c3314ac2978e19259a360a70cd5851c3201aca588f170b5614a4295857704be00cc98695812b0614543538f1702ca501aac1cf1704be5604294852b0a2556067428f1701121c0c37d81c303963c2c36f81a50d5605c44fa530d806652c478b825f0aee561470c806b261a059476a8098a61b4c346dd94b11e2e097c2bb95851c3216acac1875d0ec61d8492b88430f0a36e42ea928f06365602ac2c52b0a5e02142df8422ab0700cca588f1704be34cc0698d42ab031a9c1bd839f1cc20af478e8e412aff03acabbc61f056d4c3698694b11e2d4c36abb930d2ae23a92986c03101c60ecc23b9553261955f607d957b83a2070c09d55798daa145aabbc16d1e160594abac5290a561452ab9d4a30db555c6295852f083a106c00885550fc155961938378aac714b429594c8aabf0c9c1bb53ff8c3e18e24e5c6111395332e05c93fe939714b4297955f2ac6332cab2843d139555a638186fb272e066c9c8857d0db53236ab4828f0a5a2694296852f2ae210f464655718a5214b465255698a52) (q (ReplayFast.packedGroup 6 0x162c6ba86770afe18dc30f82c31c59041e2c4858b0b06041c6dd8d0f1dd2543c6ee82290609543e296852f07ee0fb2687c5890b16563ca8784772a3635d2686c52d0a5e343c9bd8d0cab1f16242c581071b760c14ac5c1350c7d041e2c4858b020e35d2a8dd50b0f6d041ea8d858b0b1234c42bf94b3095e15142c1802d040e1e143b4875900ca4b5400581070c7e56260209290ab0f39c49bd8dd4aaf31c3437d8610aa373ba4a59950f8a8a34eaa76c7d9298720fc2e654b38b12162c6ba950b29661edc2378ee8a96716242c5950b0f6e11c420294a31b353ad60cc85149b0738b49bd8dcc860b52fc18247b78a5a14bc6f0937b1d690c166c1858b0b12374469894b30a8a1c0c37d84050c7e366c075923f007a00b4166810f040e065c0cc87830f6e0c1432e8635042a1b7aa5fc0fb268d52ce9a381d10e120bcc2c585890a8a160c698802d040e1df43c292570eb24b546ee94b30a5214bc0328067008a033c11382870e9552ce2c585890b0603ec698802d25aa37742028d9b0a9201940048045044e09941388e050472094c932944307f54b56972804500c934c6296852f1a624dec68e4eb78452377272ac52d0a5e4dec94c8dd49ba314b42978e5526f6374271ac2151b0601c26cdc52d0a5e52ca6c9c02d29d935463d387509a7700eca614d1180f209223f7c5b51035122e2bd951a842b18fc0388d9b09163444ac482151cba0af41628e3d25363a0210ad3912b123a7c01d951d1dca15cc09a8ef908de0f143ea87a71a7656243f7870303963a0415f8e3d2afe48fc19f82cd05be16d403c8249042a379a688c63f080a543a245cd9b00e215cc31f84050a5635446c994d71c6a122c7598e99007611cc1e287d50fbe1f5c3d3878710663adc72c8d3b1a2239d415f82051c62093c91f8e09059a16d403c821504913ade7598573057a0b142d08e311cea1974a2a4e3580e215cca8e86fb0e123a6c01d87d30faa1e9c62e8eb70d06396c15e82c51c6a515473c4eb780e234eca8e8703039639e415f8e352afe48fc19f82cd05be16d403c8de10492162c10ac265042934ee36981972b013176a8e81351cb60af41628e35253639e2245c4d31aa201c42b985290a5a14ac2979579297e100463c8c5d09160fbc02285331d3a34ec21e92d48917134c299848b1d6d52fe23994beaaf335442959579189d55b6ab682bd058a3892abcc63f0a5a14bc09a83fb26f608aaab6ce4f057e3882a91c75b0fd152fe2368e9c9b3701c42b98d211b3618fc03893910ae637646969485805a012ca42532387f6133a6cdc0710ae610146a88d931a4214aca6b8e990a5e14b49bd8e93084e0fec5af4d93a97e35a26a8d3910c7f10140388d511b2637046e385732886369401d87d30fae20cc3ef87870af624bc6cd86130c7e365c99182050cba093c9818da0a50715f49354d9b8a56535c6d683b10ae624bc3ea87d7105220cc2d68d970c7f15cc497863e9b27371cab680710ae624bc2028d512a4615542bf8da5075a00ec3e987d50fbe1e9c41487872506365c26b825d1b42206c6c9820700f2092c1248265064e366c14d8214a50715cc941556f8a5614bc03d8422aadb16a42d58dad2b0a365aa91cf0b080a3544038952329463692ab5c52b0a5e4b32a91c573125e0ecc01d87d30faa20a430987d710664c8c32e8636991b1c3437d852d0a5e316c3088c8c93971c3437d89caaa1f52fcac18d68a9eb548c42454c7856a0d024eec43d13b94a0614780a6a4f70a3c2ef4ad9887a2b620b8c25502e20262785d50b1b6138762b78df78fa649ec3ec4405880a01c46fb8e1d1e154996296852f0b1616249324f0bab0a3c2c0198d472502531c26b544d8096218a93dc83f24f538762028df71c3a01c42d595851e1615cc93d80330ae655aa70ec4051bee56140198f0b1c3a01c4a7a95751c2a51342b9870d0df61844304950f0a8e55ae42187872a71543e294852b09fe141467f544d806615cc295852f289953d601985730a5614bc0b2944d840a1e143c08761107e026403484230b4e49ea9b3c29304520a02785c25f04a238726fbd4b1080936a62bd86d327fd2106213805088ab15bc6ba8e1f084e20ec92d8df6880b11546d48f0b26ce53d42d4803300e215bca8e870d0df6101435385d510821d8404a861101a65132202c4051b523c2c9b380710ade00cca7a806d0a5214ac28b816501321d8c4218e1ea9eb00cca7a9366a9f715bc93c54f580e23acc2b784d7298b1dfc4199278a89b15bc294852d1a6a34dc03685a90c12387c41d884124b61d846fb8413012a10f4675844b19f126e632f89b8a6cf4d9c0148d46a6cf351c0388573040a1e143ac8065250314b4297804d0096499675f937b1bdd3c2e6d4840508aa3c2c932825b1d1149967918f1d833614a4295957894a7294c04689c49e1736a404480710e1a075437d8529038614bc3048611192632cc21e80dd13553bbe41995329b5311542028da92b123bba77ec58b0b3d3bbe12d85290a5653147474da9880a36a422a4ed38b6a092a6d4c5290a56561c01980710ae6560c6978eb09a87078c392839d25664dd2674d44d0fa526ce294852b13661b54289445588aa101266dc3f7027526dea7d83ee88ab070c0e580892aea11540cf49b58096543a22ac5290a56144c36a8dc6880b101422a8dc6925f) (ReplayFast.packedGroup 6 0x1e1c10382c90586317468a95391a52348ca2a8d4698bb00ec2b88305026a18fc5c9c0fd138754ec1e24747a97e1012205c4092a1635dc2028031060a15c407e83c50fbe1d6c01892971a6d102618285710816102407e8039078a1f7c3c38747125f0b1c103474788160f74a8582291cb510262b8863f2a3a00ec62e840888170c14205892f0c7e085409a8e650e8e0af41628e4525363a22497c40b00720c142b880fd078a1f5c41987df0f0e011c2d0859f0cba181449782070fc60b24a9d8d28925f0c142b8803901fa0f14a9d8d468fc715ec98186d32a211d1e2b882150076081c3c28759252e351a309c71f1f89102e205822907b911466628ceb087a270a205c3050816114222ac32700f209c41224451807615c41e2844d9dde1f5a205c30501fa11cc31f803d0076102c2268e5d057a0b1471e892f1d01113601e8f1d03324924ab6440b8ae20ebc023840b29e620a4296852b089a11445c9440b8ae2169c2d4956f040e543469a43dd87ba379420594730c7d102e18280fd081637642b8803b078a1f7c3ad92971a39114e193837e8817184c6f0845501fa03ec182852b0a5e347401595711bbe109c0068cc10ade134c6f78de728865282006c04d075e011c296852b0a5e109c65f8cc11ba6114c3f487e3001a102c2a8461381fa03ec1ee830503a214b4384852b0a5e0eec22492d905ee4cfc23293470ac6007417c84231bbe109c65f8bbf0c8e045c9c4848e87bb0c140e881c3095e0f749ad852d0a5e101431f8d552a3a55ac6f08ddf0912109c62d448d8912319222ac52d0a56038c0708de1299237321eec3dd060a0f5425783f887bb0f746aa84551bce1206a51874688ab0f746aa84551bbe0c14294852f288637bcabc85330c12109c66743dd88aa377c182840501fa12041ee8de68903101407d8089090252846f74481880a03f4182852d0b8637d4a858de12af212243048cde88ab0c1425783d52ae20fe21eec5290a5e109c2998cc281fb0c1407e83dd08aa0b2416384812a1611f423f84771dc63b9473c877b1cb51206a8580370ae63a6c6968e6d08ea4cc474f865d260111561ee80370ae603f41828455297634b222ad50b006e15cc23b8409a97634da1eec03701fa03ec18280470a5a14ac297935307764b64232933f1c96037c00e86130ac60b0c2118edf1a9a15cc1d7804d040e1df439f873d105210246e940fd81fa155c99f857f1a1e15f424695711dbe363c791825f08a903f61828cdb244e03f44d98d4c81fb03ec9119571077a013427983af008e15cc94b93310ea21d6c3a9865d0e7e20e43bf8dd307ba167c10384b30c861c7416482c701fa199439e8851100e1204226882908123b7c9808e7499b7343466d84751a6e00b402680650ea21cfc6e984272ae23b1a66dc0470a5214ac7728d3f0ae6013466d87510eb61cfc41c8dd307ba167c225843b1955343e78984751de934361da852d0a5614bc96c950b08ca4cfc00e8563084635347258edf0ae600b41618427040e374c3f3c7e70f09336e69f87b780564a5a203c1d10386336c1e84305860a18fc203951d0f6d101e6ba83b3060a10146cd840729463432203c305080e34c42b980470a5a14bc42e82150fae20cc687937b24f23afa687c573008e49e46f74d0d8a5a14bc76c492f832e4922203c4051b3618fc294852d0a5614bca8e87b7080e4dec4978e9308e63ad475c492f8c7e4e446ba44079aea18fca8e87b7080a366c294852b294637642398eb51bcd0c16296852f0a9a36ec18284070f6e11dc23a8d75125e4dec6ec83f70afe26da497ce9313663ae2203d50b1ae90c16182892f1a190c1607180e1080e1edc31483049a1b34c401694b6925f15346dd82c9058e0b0c6ba8dd1060a187c33b892f260608a46f78d0d1bba34c4016857309ae54e41298d9b1b9201e4193824b056e157400c92e49a1b15cc02394c4925f14b429795868b0f15cc16394db001638aa2a6c0fb08b7070c0e884af02751166a7e8206880f14b429580df01c611ac3db43bf8da6177a083c197278d011e2c585891a62041c2c4858b080e0c1416185830b1616240238ddd25ca00642038305020e101431f8d9b057e3952023c58b0b12101c1828047296612bc08385450a5a14bc9bd82c3057e101431f8e351aea39c46cd9265032e11641df8ee888b300f42bf9290877f00b41e287df077e1d6c12980671c0a033c9a64407808e12bc0e881c3028216242c58d75080e041c30f82c90b161624ab187b7080e038c015854d0b0614b42978eb726f64b9496a84591baa011400c87511b361cf415b806b064e372222cc58b0b12558c3db80e3005615342c1852d0a5e4dec97292d51baa011400c87510e7a0adc1938dc900e655ac75944078b12162c2a284050c7e38d46cd80eb24ca00b46ba923f05be37742038785040a097472a44078b061d6496a40478b12162c0238d74860b14b42978d82808f16242c58dbb1a1e04d449783051dd200bc68685870a8a152c28f950b0f6e11dc07183c50faa1f7c3fe876b0eb6116422d81050296019c03281d90092011c20384909a1f16242c5810703a214b4384852f1ba235d4a5f863f057a343c9bd82f5247e3732182c1070b12162c2c1950f060a37441638d0f820e16242c584050c7e366c15e82c51c5a4a6c7384305ab16160ca8781070b12))) (q (ReplayFast.packedGroup 6 0x17a74cc04d1d3254aa96ac02d29d53dae0b0815908d104a609482f49a5f00ec69745cf8b9e1e022c7c58f25d13c0e0798f029dab00cc76a8d32800700cc76a80029e973d2c1618f6a82fb3d341618f6c82f705ec0d5817c970b00dc1024965970a259421e8b9ca56725a417e8958a5371eb496052919446184c61d5279993e172465152778b923072932c5c918ad41760b083409f8b4b4c0334f878b16386c3c4c7890b3d308e611843d187d19a61cc88530cd130b66168eb319d5218632288609e47016424e83f29e070ca415b4eef8f561dba774c75100c53b8e38a86649db3003ca694ecb8f961ec49604eb7833a029a759d3752566205a74cd32d00c5026e0268864812f086c6f240038136000c04b4ad5887a2b52749d3c906793a263ee8dc89ce30c048b84a999ce20d741a28a989ce32a2c1a88aac9cb701e40524e598332356a72acacf151e0d2c54e4e3585c238c607782b49c5b0cfc3e6815d015138ae0f3819e9c534c7c3e94e1f81020922583c617160d159e292946c855b159c15643e78ca20f9a10cc2310431142623985089b5700cc6d5417180d605c2430c71510c1386601b94e29c230b1c71545c580ae1712169c57905a5042627c81089c0b00cca9c492f806e24ba1dfc57b077d1a161c686849c0700d41e24df58ade54ca6f7c56f1c3d37ae1c494e89b23095c6c84dd58af237526c1c2591b0532360928c8c9bcf00b426b4de5823a4eb26afc03b1abd3786328949a9bbf0d5ca08490f83d6243a6eec1db276937660f893dc90bb0eb442e48178e4a205a1eec3dd1bd5375601d87d29ba307ec0fc8dcd86f20e040aa83409b9315c44244dbb807e4c626cdc57908fe0b4a6c1c06b0b5608e26bbc47d078935c626c84208bcf066c08743e78ad2159c2f3802507ce12aa6b0c0e7021d357632c945a90c312dc4304d598c8a0b6a6aac50d288934c60ab84ec9a3b07ac29e4d0f80b20fba686c1c5037a068266dc5b7084533162c883f0824f1c3c383852d024e12ac660c05503ad323611082f498e70b2415f905c98c7079c05e81d698bb452416190929727457416190aa843308646b34a4da8020ada40cc52f0182075a3ffc1f7076e166495d40fd896a03f2284c4d31c32142440c87fe93973d9c15f8f868ffb0a5c16545878b7e0214287842088bb17e42b544558106138421042d380760b4a226c0790495102e37c87010db10f5e393867a846b07a41d54109829607740bc40fd8e3e2fda006c0d108c9000618283af0386072c295852f00020034a85810901fa35ec7718405006203ec4d981a11df205b422682351d96561420e94b11c2201a47818259013228f451b83d70eb908d62698a3c81fb0034a85823501fa26cc77240fd860a042424480fd01f608544e540fd860a000424483d50a5a18fc07e83ff18c908d6182840b046911362968a3a881711b424485290a5a14cc66e42358212542c0008d772afa1012084d4a3001b000418283af008e00342b88109080a18fc10a951d046a102c6bd8f031dc638e401d8617089a20a43ea87d2889b169c2d4956f1d95102e11a81090c7e5474202800d0ae20c142058d5d1aee54dc30b80e5091200ecaa2440b846a042431f951d00020c1410a800d07aa0ff4182863f0ae200ec20587d50fbe1f5c3fe875b106652bc22692971a6e348c24494a6889b12cc646440b8a5214ac1e28eb508de11e47724235860a0f54000800d021218fc10a951d07ba48fc16f83fd0e121bec3418571046a3c0c01d844d25d908d638686fb0a5214bc30882350cbe10266318c80846b1c3437d86110a5a396c73284890c1231ca084c0fb000255ea006c00d2a163a6a006c00d060a000474e848901fa14b4632830507aa0fe2006c0011d3a0c1431f951d1d3612242b98e9d060a0f54294852d1a5a0ff40168c7118ca12dc99840018812102c0008eab042a102c20480011d5615ec2b9950b1d3603f40718037001a35a422e8e6d0da608d408482c70586394c71486770c3e18ca084c037021108d6294852b02ca05b428b8e9e801b102420580372a163a6c07180fd00023aac2b983050a56535c74c8d2d2a16003474d40018812102c182852b0a5e1154202863f1ad204d4729823500024b3474c42358ae654cc41c8787046a4a8c129825d057a380c7368cc11c511156204840b0ae60c14a9988390f0e0f7401b892f0452394a205c455081615fc07e830507ba07540e1922701ba293421395710b0e08a472c4a4d808e14a42978dd3198626c439f8441106215cc2cf44558afe101410a8455244e362222ac63f026a1014205856f060a0f74a99883110721cfc3c38dd3084e11546b8802d040a56141298d5888ab15bcab58e59005a0814103825304ba0af47048e7508aa38c2205c57f081610149138d148817542c69b857f0fc200fc68a89b32ae234fc5268d3488132e4c2058409060a31742b880fd00720f143ef8787125d317620282151aca362401d825d04692e4e205840918ba0c142b8802f1726101431f82151b1254341038205057a094c6ae8d5919830c9cabf4b93805e0c142b88b9298bb15c468a8405006224bc07e941a8817102c2048571008e00ec62e8d61080a03f407183c508ba1f7c3eb8e4f0f0e20cca9c92770b3e39946fd86050af616d41df4c5d807610242b88677026a18fc07e83c50fbe) (q (ReplayFast.packedGroup 6 0x2d0e1ac834716852f7e5508bdf16a154deb1191e2aa3f1584a9b5489a91229b454d835d157d5226a448b4b06c22daaa44c35906ce30323ddc5532a3d1ebe02083cc835b16c42ef41ab835a06ac3d743258f961f1c3d887b92ba60b6a0d7c347045e1c8c2f6832504d606bc0d99488864b1e743cd87bb0f8e0c940d5939e8003000403854e183e2132c39885d684035384100563b876e58ea50fc50309ea287a52bc50309ea295a6bbc02b1aed171607785c4a2ab1c7c8aa55b38e3a56cab1cc02d254538162bb8e04a8971a5ca2541298cb204a26f0c1231bc151e61b99478a49f0edc9274c71ac7231c464084b118e958f6aca9418ac7716442b555e9ac6257a2638d639096e31c2b1ccc6918d612d46324fe584be094c7f2563795822b2421d8acaac630974b1856358b6e106ab19c9e11539581eb03903aac63097c1298fe2ac5f1824af553518876240a52dd35114b558b69ac847d08de4272b15d00f04a243f2614cc2b143a13e46144d218af23482b11d20d08ee42aa9e0d3c12c454df69818447003a4ccc9be50e98b5216ac874562995762ae421d8ab0ac4f15cc026805eac4b3ffc12890eeac13097cb045623a232094481855dfabbe314aa7cc07329f15886238847b2411587e12d824f1f995876805825121f13ca61278f28ac374df422356198afa538ab0bcae115be10ec5685615993e327421d8c8aa5ff038c97f53d599ce4f546ea56138ae6487ab08c5730aee15e48f04faba2fa11dc8c443c79e9a3e6423b8faa841f0f1c107560f8876307ab06c7eb082131c62598c70a8335064267560b8bf24ad4ada560984a63ca2b03c2512241494e9298f38ac0b012c02f53c184a64f0202fc02d00bd02ae21480aaac07441412791a4ac03490c0a04fc5909200bc7e255ff849e4702afed1e5242e11bc90750d1809a012c86849758c5225d2afdc0371e8557e62bb820680cf00b403355f7906237d2afac2531ea5439e12990e6abdf57bc50b8a9b06a62f6aaf9c4c3257957c627c8c9aabdf57bc1af8349151957be4f28347142157b609c813f023e133aaf5c25f201d57a6808825121fd579e1a98bdcabcb03c423255e3802a007c05455d9980e576460455558af25552af0c5731da9568632195a09a5f15e469755df88763122aeec64505b1576e0fb822aabb310ec5ff55d78ee205ca76ac2511da953f69b494fd266d20be0de81cd01b91f0625f85d68f6b07140e6808724851ebe3d78d58870b0e1432282fd052e20bc3da87c12bab3564ae9c1b10645512625b8501289149b692c8cae8f5f49b43d755d1869e0d4451255cf8a1a4ec23b5c76b107145563909154a75b4eb462e55cd8e2a077c180949d10a7214c5fb4baf96b60bf45d74be18d122f82ae5d0670586449aae4c33f1ad5514642286aca70f1c3c38695af270e089a959c4c328a125d607b846892ab2554959898a92ab25d418082ff12a925d64ba8b78ab8f110460c55c583d6175a334c1db0cd1570e32189708cd30d6c33455c187c60172adfc6ab06d956f605c826ea2ab1c5462150a3a1460b0c8aa4b6596ca2d9c30989feab771c841cc55b98b220fd2adbc61f056956d60608432ab671c7c3908c3e8cd31c8433455b1817a0172ad7c0572b0d56b627c850318cd56ae27e8c38ab5316441f655a38aa6568a6f5cdeb0f6528561a2835b06ba28525dbc301176d569e6018c0b09663002ad2cc19182e10ec60755a38aaa180aad0c645179d548e0809522966b190c59a4e7186ba39c2a91c1db06b6548ca0e8172a83f076c1ad941f2a45561e38787010e1a1be4ac3559f8b6e107aacec07700ea075aacdc03f0141566600780110199565e07983290561565602a83f0ab2716e4124559187f6100426183f4ab1f02040eb5587a67a089a434c4b5022e21a2abec17f015155e600780170151008e0118021055e4d92992c71f264921a627c814b10d155be2dc82469ddf052408087fd1dde05caaa2c5c916f554e61ad9470aa6f006c1f85285823a0c34942553381d65302a91c1db06b60e62a8dd3e70a29516e280945aaa23157c2b1860293c327844ef834914d127861ad834513c15436319922e9c3f0cec70f833ca9fb057412453c38a0e4f0aa74c71503ba53a297cc149069e4be2a79c5af0bbd53ae0fb81fb05e14d7e2dc8d108ccf4d7c33354e986d21414992d3250a69538e2d785e0a53f00b494f8de688bb17f422e49f193e20d8c57e54db86d2278aa69cab5157a12cc55954c5843a017294dd29b109552fe18c86f90e0e133434154bb87760edc25254b783f60eec314856a917f22f445f856a8dcf061c054466b8c3a18da333c66b0dce199aa59c00f044d52c60ab8468a95f055c0d054a7819a075aa4dc1dd12494c96410881f109a211433286eb26494cfe255933f094951f603e8248a8db4ccc278545f8d12052c9e1c6b1278605da9b0c84d108a4d82a2dc35d1d6551564028484a897143c9d85441864e091a9e4c52327912c7e592843d163d506ea20944aa823045c24753dd8dae215a9e4c38728bd25062208940a76b0c2c33e4941887625029d6c04d296a4e26a918062a6c31abc3758664a6b71c642808534a67f048c23442f7838a0bda996c0630e831d4c3a0530389de13a40ad93328ab301dc2ad8559013e4d82974d37b07f54b963d882dca5b30d94511405fa8fa) (ReplayFast.packedGroup 6 0x527ca4943f98af618421ddc40f037e1f021dcc40f037e1f0420781d30a3e11141dd966b0a4231ec6df84310772399c24b83f91202117cb3b43f9881e0eec63d8e67092e36fc21884150caa111429087ed0afe0fe2751c7e107f1399e1dd840f18f636fc25284c32d4536fe37f84a12d6131ee0e981cd0a3e1c4463d83df2d4531ee25684e308610eee383840f039a10bc25684450c3a0eec25584bf0bf217f4222852118a224242b5857f07f5103e20784c318f65a8a6c3c57b0bc931ee25f840f888a103c754870718f618749884c7b8e0e52ec2fc8445267e0f7c2148c7b0afe0f4400a963a98f717d422285231d4611742bd8dbf1b0e399c63d4ea9881e148c290843707be5aa463c4ea38a461484b5489169d2f15fc1e54dbf9d523c0423e846f1b7e4d0477647eb877215ec3f5440f881e497421b83df08be10dc1f483df24ba10541dc84450a3e14843f688f90ad65acc30c81cf09511fb61dc861d09b215ac29d890888bf1114290857f0af6184422f87ed1d461824b548c7e8fdb11142bf857b08be14847838c510c1214ec77d84d908de3b9a22fcea91e0211bc23c8eed09b23c32207c4450a42525422f87ed0afe103c26c84290a760fe462847ed888a525430e8707297617e42fe96b50ad5103e222857f081e361c74b87ed1d45361e6c38edd1da21824b374d87a4b61f546ea440f888a15ec2bf856d1dae3aa4780847d08f2103c6df8f0d2982361aa4ac707292a1292b5ac5212d6a06f42eb8908ad6b1c1c94388f8ad671a6c388925d0ca210542b556598df21bdcb2c415b82b60092b3bc45d086210dc20a81cd2cee15aaa4ac7010852525425456b1838e10ac27844a5894e12940e68707086d5abe0f88542a7cb4f941cc541da83a0e62b56c72b2d515aae1f085fd086d5aa60f885d6ad4f071c27856a58a4a148465256a38a423142b50c6ff0dea19f2a27c43108661c04a27569f9e3e4a3a9e8c16127a11a6e34d869f0ad55a662fa925cad2b030421b47f78a4232723f6c6090fd91f963f287f708855a462d885b309d11fae2d9856a881f00d420787eb0fa559b63068710abef178c9ccc72b27314c66395853a8fdb149c2908edd08861fd43f652eb8bea492639786109e43193433d4f1b8e7e57da788c7850eb2019a783c5270a425a62779c0d300cd3abe21595949d1b010492442918dae067475b82910bc5399e3048ea29be716ac9d44dc5807a4c626c6c07b01490a4614883809a971b5c2f1440f8a4e148c20747fb83324f1a22bc165014d11166a58f1b1be6399c7468dc508ae3abc22287fb0eb61e1c03380d31b1a510c790856f125d3b0e03a807b24b937ce6f98ec29dbb149c29185a908193b0e78d8d4b088b115c75785270a42110c222860901a63c1a6f9cec3045237ca761c7fb0eb63a346e28d4b1c9300ac9c944579d1a371401c8ec31dba399c7468dc508ae3bcc3ea87df0f4e1e1c78d8d4b1d1a3714b1c82c31c924a9411482cd1b6a37ca76ece8d1b8a00e478d85710fa61f7c3c3892e881f01b42074ec38fa615c478d4457807211dc1e092eb0a46149407184569d1b3c6c7468eaf1d863b7478887f30a4e1484b368f210c12110a788c5270a46496c206840f0b5201b4783cf2128863632761ce8d1d5e010476195831e425a443bf8e052d2a3632761ce8d1d5e01041da85270a461484788966d1e421ebc3f085570ab63c6c30484430fe61cfc7618f072d3e326c9a0846d1de53b0e29283f71a9652d4761569f9e22149c2908f072cfe32746488cb308da243420b8ef301da0092b4ec73f29695a6e39a853aad33314c6248c512d271cd494456918a4e14843fa84430c123c6ab36ce8d2b063aba746cd4b2d2637cc29385231baa3484b3687d501a6496c6c682292d2200f47338009058a103cb4c8e8ca633065c98c566d8a4e1484b365699832e4c6476e5697807a5a52b36cdd52cda1112b37c5270a4259bab4ac19926315a4e02596918af253d2037d25700de08ec0a6873cad1f197c2d2568d8032088415842d388e60b4ab45c02900c54b462fa92d10f315a26220843f17055a1e4c78c51087a3122b42d56f2a064972b41c62d0c5e1172b40c38f0c9e1c42181c085060559e602d9678acff07c429e567d8c9a19f2b3dc015003e0292914d229044d59e62cc83f0acef19542555467865e519ab3ad401056559ce31286210e2159c632887110c4a12b2b37cdd5088659b63fb87d8acd7186c30c871090a7077c3908853073905e60ec836b011a05e2b34c6990681599e95a86a10b7e0cfab32c68909f61ab2b31c1df06c20e6a977c0b925dd2dfe296852b0a5e2dfc5c0844b16f959863b687c90729597e32586490ad55976397937f0c9218b433e565b86224eeab2cc3df250e073421b565785320b6ab2ac4bb07be0ffab1fc2932ab3032c300963e81fb1c7c180955901f9594e20b8438aca30f7ca484e2b83ce38ac36b81a0ac9f06840448168a8af0beca2b564d87da56a4b25c5950e212fbe62f8beeac934c2c0d056478afa0f42b22c731099614fab21c10d02160e449bc81d702a64efab20c1f7050158fe21a93270501588e02a83eeaba70c3491d53b783be0e6a5f7cc0d068a2fba3d1c527071217bc3d1826c8ecf047409c4103806e081c3b3810297bf077c9db80d6968718742314a9197be2d0c53983451521))))) (q (q (q (ReplayFast.packedGroup 6 0x3c1404c8dd71c6d026610792570efa026470785750076094c1088208841f083c04480991c1e15d41de803b04a605a410882090f061f0c14e8165032e066473d8ef7063a56fa14ec0991c1e094c2ba803b042208243c0883f041e02241de81691e0a382c12986a72a9a39ec18e86ab160e4c2477b8ee11a9e3b22108c20f01120ef40b480991c1e094c01d8575071a0e2c15f8e7b032e0dec3538df30409083e04c8e0f0b5615d41d68ba31af200d412c806b041e05946e5875d0ec2495c3c28db91b060844104420f8132383c6bc820f1cf601ac12c80350b5615d41d68ba3071a0e2c1ab92571b72360c1088df12755084614f829d1052084439e4357871a0e2c41d8df11c15083e6c882bf24ae1df49474099813200d46f68d788133083c73d8391071a540c7648f050aea34e46f68d7900da09842d482bf251e4eac3be878524b61d84209809909a20d5ca4f8b071dc134e61078e7b07220e34a818ec91b6603846f683ad174635e4130806d02d602643ae873d009634e2107c391071a540c7648f050aea0eb45d1838f1bda35e401a806d041e36cc0708d992a9a1b5477b816d08fe27dc5058e03041a4bca6cccf0507220e34a818ded041e07040e4838b03421b541bc420f9d923c1438281c91b3213bc77b949f1dc2134c239820e9c2b158c2344e11852e449a700c52d2805376ea0082b89b6f039c087812d27190ca619482b89b5f07040e7813a9b4714d42428803103d365638d814b09fe2a126bfc34927420524a414d678dd60c8a434c71f10d135662a9855f0c7105361a8814c9aa7091403e958e86170c2c69fc64f0d0522b62bb88ac9a573eac83b4cd58b6610825fcc5650ab617925bfc24f1fdd2a3e5bf8acf06962a3a5bfc361068e2fe253ed4bb0952075c076942a94c7451c161909094c315d42b8921e94bf11bc8154091806608246a98090915b00cc12f969e915307e4b2048a586020d7416548158e5e0c3c341480da82a067a3fec4c9027d0a667f2910504a24062118cdb924ae1df4702420185321ff41188e95006620546d18e5f17460e3c161880d0402299a40ac23100663a543fe829917460e341c7945d1c4e203410088a914ce0a747508d2b009636546da420185420a5c10688a5040120361c7839114be0a5c530423185320e341c58d67046205a46f68e271c020c746ed8e6a8ffb20543fe816885330a640b488151b460e3453482c31cbd0a664068ba3071a0e3c1c887fd14c622b41068a7d1d2a00cca2e8a691c4e0a6439e877d1a36081253ec38d0ffa359c1188e2710aa39ac15f8a6890ab0e341c58dda8ffb0e343fe480d871a0e3c53e8815101a05a240ac08904be54b46f18ea6901b0e3c1c68a7d0ffb1ff4735838b06ee065c7568d671c9a097c75347fd84ba093c7538de31c011ef62bb94ff1c09198e5418a9d05fe2b322a6ca391946141464e4489a80a372a203c441087e32421c2c407070a14a42979636880f101c3028071070a011c2cf88390f0e379c69f44078ae601c21ecc0d31da90ece24494b4870b3c4c69f8385009600021c2c3851d3e15e4a7a8d3e870b3c4c2bf83851e1e097412f82531d0235fc70a803f1a7e0ecc75c8407007e14b42978197269a043c067801900ce0fd4038875b0b060efe41c94fa87673c4c1c28f0f04ba3a0412f8d7f04a6385469f956b1d9a00fc2bb950b1dca109c02683b31b6e065c9a6810f019e03ac0338e3d2a421d4472e873f026a0f642448ef8876734fc026950b1dca15fc7088e5d0a9a3be433b8b7f28ea0b0c71e43859e26542c77283b3288635fc019825104b6385474095850b6a0efc766860500e20004202806d0ae6011c2cf83851062198c39e47a9ac1a3752331c04b1a7d181e03c803d032e02a21c2c0e301c238f4ab18ee486431c6c18088550f964d843e441b78e32506a0d5c5731bce4fe46d7414d85fa0a5c322868b0e2a20343d4884b10b21ff477186630d621abc23d856f03561ef46ef83230642053412981b6864b07ac2a141b7806e081475e878483571a2c38a829705fa203442c86af0d6213cc322884b0cc615bc3d487fd1dc611ec257803701f60c940d588550f620b646ac858b022206dc08983850c0e2054b3f8c2b18b70c4c945481588f61414082876b0b3d06ae17e8297035520363d687b92ba9149e27d84d48a4b20544064521872217fc388444583ba33521dcc521088a12fc29285270772148422284c918b5111622283b90a4e148c64744458a423bb42228efba9c218d2776c72b0a1614ea773c4c32621056e0af815a9dbb047c76bc1e502753b4636985e49ccf07940d045218772149c2908c908a7b1cbc39486308773148473383b90dee149465292b318a107ce0f9853c9d531ac49f195ba9ccf0ee42228e578e621cac31a47f787ee3a5a3f6c4312d6249721dcc7ed07721fda2eec57b0bb936fe34d856b082a13ba63dd497006e395a3f6c7ed0772149497b8c648fdb12fc2eb81bd037e4e8c1dc8c4a881f142c9ed43b9881e1fb41dc85230a4a31ec28592f718dd103e222840f0cba18d263dd3db0fd931d630d861d1a611fb61dc96a48f830584351833c8a3f0c5c252c1ef0755117e42f87d10735103e2908525081e0ee4652440fa5ee0ee429294e118e90eee32684c1250d0ee62908523088a103c1dc83bb18f20f7c0df84c3094a) (q (ReplayFast.packedGroup 6 0x7ec0fc861706c60ce40aa888caa1b15a40fd855b2a192c1e0fd81f7061e3eaa30bd5bf115d001630b8005160d0bde0fd81f703f20cec19c86ff05ed59668578253218d233614588cc917b228c45e814d11552336189828d2cb65964466565b862615a40fd855b245e0b043195659a5ea21d422088caac8b08bc45e564183f607dc18382f105de1bdc0de83aaac770524227562d83de4cd2449d62d2c7622ac1b28892ac770d341a7888cac5b228c4628353111d58360fd81f726c557d60fb954cabab12dc9ad55d1acd20ddaae2c71b2cc556fe1a588aa923356fc44e89211b2a2462adfc7232b7e228448d814b150956fe2e4888d1b2a22daaddd5bb111a0d2445555bb868e0d7c44948c3915e23dc1aa88da8a4b230c142888111861494143890a8a4b230c29288a9887e2412292c0cb0c0222a226ac52509a9149e3238526ab1f1ca49445585851e17823d4c2511ea901ce03985ad0f5155ae34b86dcaaa715a42ad8638aaa313fc90b554d863208aaaa0c49b07e51abe38b85c90d5d359e6b382daa94f0584a5345fb8bf60a02372c3b503da04349df942b013a037235bcc8b0876327a35ac6b70dca1ad2a9fc3b5260a027ca0a552d8c02567a978c37525e1548619e8339274716f4688538d82aa4e8c19f86272719545e33686730e21544e2a494ec98f3320c51784ff18f1540e23f8477230d533e1b981a2a6b3162c2b985a0878b00e41e24f0d888224fa071c03901c60f16aa983c49e034d647808f0ca9971c6caa08396a97711e423691d4a95f07740ed81d9130d529e0fd81f90d460d02a4cc1db03b221eaa4bc5050d65525627884eb0d2e1472a41d65925115206982819ea8a3463c12990eaa8935184274541babea3dfa1dbc647076d504636885e4a80f1cbc33e5253ac12494aa02c7010db9500e399872f05251dde38c853482f302c43bb817891f70dbc11a48038602214a3cec48310061e721dac3b511f540960469024a787191417e8ee28127034c04953ab8c8a0bfc33253758e56150296bc6ff0db9397672e92d726e93a8634581e31d41149e1db85250a4d4cb6026932c8e831d0403253a9893e196a1dbc44b28210ed61da83b707f54e8e1b78f28a7430d741808816a71b1bd415a830904694d86a28881ea67f11c48e9508988da4222984d17d08de46223c9c6170f254a2e0f2819f038a04f228fc3190a3d4a1ea6793b6a4db43c41289000a42f1a2438d86b0a24f15e47014ddfa902377a882c08d15093fbe0e587109b6736cc80a4fe584be3fea7d5c64f05e11e4e072831d054e1e4c9844f2982aa0ce2789c02d0aee545a787c1970141205632788149e1b428423b92069e0f19f4782c6ff0db53c06257962c9dff0dd41604ef983d20dd499a4ef79e523cba247c5e50c21113e08093c2822b0454227848e9ddb07c4b224ee59dca471c12990fa9dcb093c12e911c9dc317d421846e381961b8a766c28704913b2631284629d7b4f643d781a09d7307944884ead83ca52ba753c507147d3a861a594489d3f15ec2f04e958ce61cea5a7cb4f24b24dda740c71109c61e4273dc6cb0d7e1c42735c6c10f75397e25f92de9cbb0d2ca4c424d8b7a0cbc1264e3d8b5e16c43884e37ab3a529a719c2c52385389e393868295ab251c56a8af49c1f1cc4ae24e0b8e0e1be43414419818a10626f9c62d0c5e15aa6f8c77f0a92544a185c7330615372e8e1908708fa469a6dcd0ad08fa485a6d9ca5f2065366e2de833c9b3300d43e94d91801208e26c1c64d095135e601c87d288c3030405d841e82470edc1f28123095211842b54d4f8ae2162c71444198832497269dc5791a7534e62fa95b882cf0f340b383ca969f047c32684c50951285621d8b4e941f07bc3b34a078d420d024fdc599045249f4113483b8b76137c21047c3810a16fc1244791ace611a23c1c57f0c711d7626c84688a9f153c16182c92281153e84382bf20c9147e266813e89a311d4247441383e20474186814086db193cb2d435786924e82169c2570baa1e4498442c18e66147a11dd26d24f9083e12280c52d09081e2aa85630c7102661078eff013239ec11d8d791bda383c1298577040e0e341c5837706f2065c3538db3006e4ea4102423b841e3bfc11d803304be0b04707806b2996083c7028efe8583083c77f825f006615dc103823b013239ec1c683910716540c764837900da1a9ca03420f8132083c73d423b813239ec1c6838b2aa1081e1c683910b5616a470795031d91026604c8201038207241a182071b663c1414e823b02d6528c6bc429da946067a11dc23b071a0e2c4fd89fd068e38ca11dcf05040e36cc160953f1c6d08465038a152ba2283a103c09904024e44782409981323bfc103820f9c9a3c12103cf05041e38dc01d857901323bfc73d8207053a084415f825b04121df43d2925700d60c7411d8b072612153c7708ec9054e187426c80df08d1081e103820f1c6e39ec04c8eff1e0a15ec01d8579072235e4a3f8e0f063a093c5838ee1053f187431c4207841e38dc73d82bf1e0a00ec2bc80991dfe0ef41c886a70da20a746bc816928fe081c7078783063a093c3e18b0706da3b840b280ed24490a7677b820f1c6e0afc782803b0af21c140e4825b04120b4c6cd87851dc236cc3b0949f02e213bca828e0e8423378c707420faa7e3c1204cc38d071e) (ReplayFast.packedGroup 6 0x366401a92f286f749a41bd486f91fa4d44480486d84a6097c7e6486ba16209447ee48678c1a183c3dfc1c91fdd1e8638d8e5c8f17016c4fd41138226595a063c0c729891de66e8806e855b15a415644138992104a194c0f306511d361848a0e8e9315cc497473d80f2519a20cc5f908311ba61da82650a4a4de2359c2fd1ddd1a3627f945e8cd3582cb4a4567860219a2207c3870acd0ab632982ac8647164c9c342f781925702150c1db2a7108de2b4802126663c0447f41b9a5ca1f2a05ac5750b9901be03780b5051e2202037c525054222c411781f900de033cb3d8fe301a63d5205ac8b100de07e429282a1045e07ec87081f7215e06e405a80cf0ab615942f090ff0aee3d54025832300bd06e6186960c80df07ec0fc806f26d222c40dc834711bd06e6476828b037208dc1a38345114508de11b81b9115e0d3446341b983f607e40379369046e06e446d4237851a02d605a806f291615420dcc8c506b222aa05ac0b5112d03960108015021d02d605a8881116201bcaf180e503f607e49b4855b0aca1d2446d95bb2b0a57a2072c393051602d40fd81f900de4da4292801f002a21cc43c80a105ed02d605a940f03f607e4037936911be08dc207868d01ca02d439e814b0a4614940ec80b103f607e4037936907121de43a681b90d661f1c3d087bf114e4edc1ca92ab0dd20b3c30a477983f607dc0888779114e0bbc17c83950f9e1dc4459953911451de608b88b50a8707c425f85428e7b033c00f801501421de2207c68d019e02d400f8015014201bc395873d0ef2103c45b477983b2149405881f9011a58c4a3d473d80de1cac0fd81f926d2103c47146b38a4a02c41c481fb03ee1d340dc87c70f424edc1ca86e90e420be41358fab2c8a23a2347c72b27e108de29280cf046d1a3606781fb03f201bc9b488db0a4a007c00a80a1115e0bde11782f686af0afc82040b5916202d4292822f054307ec0fc806f26d2237a072c1fb03f201bc9b48892816b039405a828b051a21cc45c84411175039605a88b901ca02d40fd81f900de4da4292868d051e22bc436888d117656ec6bf85ed05420d5a346c1fb03f201bc9b48525115e223443995bb029202c49b9939d0f8d1546292823784ca0a4a072c0b503f607e40379369115502d60fd81f900de4da42928569004207dc2a8886f11ca1a3446d95bb046e4dcc85790e1019e1f1c3cd8ccb11c20a3c47385ed04d602dc05a88dd1eaa00b403187510e7e1cf402880e521ea43dc1ef93328d1b07ec0fc806f26d20a2c43c8441051a239a2a8c5510ef21aca150c7c70d1e1a343cd826b016e02d41504779abc61d260fc8353051e156c2b285e12bd1154635981fb03f201bc9b4889b112607e4292828f113a07dc85785ed10d60a2c44a8f5526e606bc02587c70d1e1a34150879b016a09aa150c1f903f643840fb90af21fa3d542c58573005a1de42a887490f160a84a3446b3803e00540508237112e0bde0fd81f906a643847f1808d10f6590443b829710e908de00a801f014207ec0fc806f26d256ec7f18897011a22020bcc8f310f610f4477406f82f2237c438806f0a4a07e4117823703f201bcb18967b00de219c2e482d1851e242a11bcbf921fd05e6438886700de07ec0fc94a706720bdc0aa8179046e235c44881db09fe365412f93ae846f08dc0fd81f906761bd419c8155294e219c35984f3274e226428282d08d6707ec0fc833902aa222c044823702f2219c38d814506761a1ca538871150a1acc14789188d671c6c9f486b303c6217c44d87d129c20e5c17f889e9117222c11bc06f02f2219c38d81fb03f20ce40dd833b0dea1a1c0aa94a710e2007c00a80a1046e58c43e488450d6613cc2a088a11133226427b889a91431acca4b82d189fe245a0bcc1fb03f20ce40a2815505ee529c438886700de23342928389003e07dc00a88f111a6225429184ff114221ec0509499011a05e47e982d11fe5228644581fb03f20ce40aa95e2911721c4037855b0aca07e493d95e890e3219c03788cd03f607e41b0836b11863ca444a486780de23340fd81f911ee219c1a3835f11d63ca4450486780de14942b481fb0ab607e4467886711d608bc870829711b24404583863290cf576c17c88cd11ee14940fd81f90672055445081db072a1f1ca53891b0a460bdc46c833b0d0e219c44583890632248c3908645105617b4147892090cf149403788cd03f223dc43388eb068e08bc43888d9160e15a42ad8633220121c6292806f119a07e447b886711d60d1c11781fb21c20a5c4674867919a23dc0ef85250162033c037838903f6007c0fb81f9002a529c19c82f702aa246c0a288d901422284291835f011a3f4c7f982cf05a2219c1ca461791a22c1c4744323852e235216ac7c70f361f3c1c480b103be185416a81b8846f1c6c9db8ddd10e101be45188cd115e230430b8237111a01bc6ee87c9108a07ec0fb950d1f56554445388b71c22529c455406f9bba1f1c3dc87cf0ee2076c451806f1156529c45b9471116508de46688c10c2e22bc38d95bf1156596c17c83970f8e1ee4451806f8d1621b4037830d114d01be29281fb03ee07e414b90e1216a44f41918f61046e08346f3802d00de1df2b2dd5bf115623344608617115e07ec0fb88a32a1a38447d588a69c230bec70855bf83f607e47944617915e))) (q (ReplayFast.packedGroup 6 0x13d465844f989f232dc65584ff147d13e627c8a4509ee28f20b7c4f30396070c0b781a10d1905be27987030df614a4296852b0a5e4b340b7887d1b5a220436c88831956134c5a18db0910721f4381816f0df613cc44086d90a5614bc9668dad0d1a220c65684d31e15220e38186fb09e61b7c36c8dc10a560dcc4418ac709ea2b0a441c52b0a5e4b346d682531b2e01e4122950b1b62134c647843f050a269a440c16f10fa3704294852b2626331c44085c9196213d4651487d82de13cc294887d2ac6220c4438cc716ea0b0c72248878a5214ac279816f10fa220c98988870a56140444648a79946223627b8c9a911310ec64748878a5e10ec64b44f989f2141465848838e061bec296852b16861b62440cac709ee2b3a43ec52b10fa220c77a852b1106220423f94a31d352206294852f2c2921f6295852f259a14a476384752c2905be295852f259a14b40b7887d10f25324a2188811dea3b7c441c4d308ea326a440c52b1b5a36c4ac68da490f321e46e3487d8a5214bc43bc87716e921e61618e4a90ef2ddc21d8b6c8d1b14ac34687798ef2140caf84779947a13d451c446b8ac6155c2f0416f8bc614ac29792cd09e61c3438181d50a5a070c0e5857b0da617840d185630b6a550c19f846b0c7e000410582810ef239d4704816f10f11de643b870303960cfc3bc84d309f2383443cca1313ce08bc4fb48778e06072c19f852b147a2b1c5f98b2302de08bc6ff47798a5214ac6558a3f09a605bc73c47178096013418246f1801e551a346c529147e14a47308c9c8c2f12dc9ae45ed88d2187434986dc8aa30f341e5800f0aa60fc2291c50b274d123eb0f90af04a23f4a227c60f2cd90dfe81f8251224908c621e843f19d505e60c89262829f058435193e7067a1f0c95293d081cb13cc9ed4015919222c400a8231029e03942fa806f0ab615940bc8373091d05e62928179045e237a0bcc01504620dfc0bc967b03f23fc2118c73704610dfe00a80e5251222040a7817917f201bc1b9852503f222c446f822f01a63d72118c6f50e521de20a7c06f002a0a341c083770aca007c07294a703f207ecb3481c70bea21f200ac44f029e05e403781fb0aa20e941cf801511f644d41bf82c30d1a23e200ac06f073e113c0a78179003e0054050823106e20dfe0fd81f9226a49b44538297115508c600f8015014205e40a7852300de156c2b285df06fe0c6c8cd823120010b5637882d4889f0b340a785ed02f21494132806f0ad207ec2ad856503ee15840fc8293160e0e7c45f852305e20bbc11786ff038a0d0430b414f8bda05e40a795f50a4a15a42ad85650ac222fc1178876829f21e4292814f00de0d0c1328293117622ac45b836f06e2223446081d902961c5c227487985f217b4292826500de0a4c1d2887911f657d44744879803e0054050817910ee09440bc81fb057a3fda2f6c5ed05f2576a43bc1fb03f20af487145ed8a4a0994037848b0bd921ce6c98de68d1b01bc00f80151e1d17b60bc85ed029e149413281fb226a0b0c14981fb03ee21cc9b1806f068622ec453888d0e3a0a5c0ec88ab116e1a341b888c090e719740fd81f726c622ca2f6c1790a4a099403781fb003e07e400a8293073e44d493682c30142065c83b452383f243c20a7c06f068614941c481fb03ee07e444385ed117a57d4444871d11ea220c29188fd10ee0bc4177863d0dfe07141a088790d22053c43992af27c123f647a8883110e57d4444871d117a14942f6817900de0d0c132801f03f2005417e8645279221e4149887306de028493648f5abea222445e817903f607dca53887926c621dc17e8297226922f6037852504ca122a459c06f06ea0dbc45e48a9a13e425c845448b873e0a4a0bcc06f0916149413288a92aa61b54149806f004200541ba8857021e147c0bc448b9152039403785690e5e122c94448a98ad2156c31b417982f2240a43ec42124b905e643e84411201039644080e5115222cc47a828d02f123e60fd806f20ca0af41cf907691eb50ec47c48b3922a240c47a843d286e2472072c8a9121603941c9888111661cd49d98bf9284a1de2072c8c91102007c00a80a1112e07e40fd839300de0e041bb966903761ca407288b3920a10f448440e580de03942a086d5120e22c4080808d1f9522a64548880889f1a2422788b2916f22aca5388b6917b230445e88a691ef07240e0964e91e7222c09d48f180b23302477c4cd27ad23b646381a091d71bd4a1248e782aa533a472d4d7084216ec36f48e383ca4d240cf48e1a1c2094c89f48dd8192009246dc68b2c75236604e809f1115235e03d803f014a15f42d9958491ab17bcade46e580ee55f211dc23b2cf204a22d2c7070df219f22d1c10b0dc915162d285450b45234e015806491a31644b25458fa49a163a26ac4d5076d0ed61da8df2919f0ed46df469b876a1a6a0adc3b502b520361da880c919b0ed496448c7876a5052462c3b52cb9230e1da965e91730ed4b2148b5876a5a0a457c3b52c011ed61da87b488bb0ed422e48a3876a50aa450c3b5277d227e1da8c84913b0ed4990489b876a4dfa44cc3b526c922561da92e683530ed40d44893876a4aea448c3b52489222e1da9242804b0ed4012456b876a15aa43dd3e30d691ee63e587c70f621ee46b3487583f607dc16190bc90e307dc82543ad875a) (q (ReplayFast.packedGroup 6 0xb4e2d582d293ef1a6c27749d184ba270e12d9030937f14cc73f49b7a1420b0c8a949b396d22d7c21d8b66935b141427b8a2c934f0564012467f8cfe192415a44a3894650f2497c083084124b645180dc924706fc9e94921871e04740eb415f803a057c93984f0923b0c6426587311a7d246e0f385109233047c0f287170271245e0698f8e882b105434f96a7087114fe395850b0a7d245628386b492231ba4140490b84e21f0a484c05700a6075a482c1c7259648e42fc8436920742147c691ab0f6e1d4c3bf8748920314bc47fc17f03ad23f6853909d08e6424247cc69906e21b7247ac08103ad23c632793b491d32abc46fd26518a5234618c813e883b107c20e85bb09d923262bd82a3040e186430d844f0bbd230632684c10d05080e2bb82028003000447848bf80022342227c001089d22f6000951691770004b3a48b9800238da45bc0011c7922ce0008e808f2300043c848b180023ae244fc0011cf522560008db68e8b00043a2488d8002354a444c00114f9221e0008dda8a43000429048838002579243cc0012ce11d1e0008a4c8e2f000445c471180025672384c0012ce51bee000966a8d2b0004b264685800248a231fc0012d0114be0008d608a5b0004631452b80021a12294c001280114460008910897b000444f40f1800203c2240c001244110460008694880f000499e43c3800222521c2c00124cd039e00080e68693000438841d78002075a150c1db069250749b6421583b60d6cb3082a083ab0794686813c83a314449a541c3800223c41f840978e6212f4790409180024c9c3e185bf010a07e401f92b51b76396c2e9846128b205840f3924f292101c62a4841080bf32544d6843d1969011e0b5825b0121000602380010a5a34b2000c04700020be404b838509021d1c68a404780020be404b83850a5214ac2898515008e55a49a3404783a200b40e1804707861e143ac92970c7d011e0e88eb08003070c690800103aa562c02f800101f6101c37d81c3008e35a46c4888700e235b4b1c93f91be9011e0e180471d56221c03882151d7d011e0e1928f0efe20cc038804729f5101e02f81c31a2a14bc07d84071a5a55c469a86fb115a351a37dc09729420e12203c52f00be34540e18407174a449a297c00103aa04d468c440788ee3534a858d3680bf025c1c2848100e2070c6908573008e070c294852f1a5a017cb1c877f1066101c2cf405f838634b438b805e800300042968e9d012e0e144d98f088a5b070c690445b8efe20cca95400188b6353429681c30cba01c4000804726b24fec37d8839007634643c38d2d0386025c1c284812b0634549478d4688b7116c296c1c316f21c240e185290a5a1f6e25b84b317291c260e185290a5a1c0e5c684b5171118fe0e18d751d6215e4a42445b8cba070c038804707bb00b49fd421581a6589a0eacd251cd207460e1807100020854b1c41cb8abe18da0e1c703039604d431f8097070a0744ab88edf0902363c1ee887903aa070c297845b01ba1f6a0e8c63f1b8e00dc1ee870903a24d4c2bc89c308b50f760e587090c7e14b4297888326f60f7422d888703a24d4c1e048878a5a14bca8783f70aa626da441c63f1d89116e31f8d4c83a318fc75841cb8396025c1c281d10386223409d43c1805a116c1e0463f8396025c1c28f1d0e061decabd445ba5a62202202c25f1a5d085694e88808397072c04b8385042a34a469182c91a3203aca6084051a29085610a8883000201c438181cb012e0e1422d84050c7e04d471c95331af5116e44187090e06072c1648e791cfa19dc443857f110239b43ad84770fbe217210ac0711106116c07d8889042a1c5c38181cb061a48fc439825d1c89220e4418e8e915711bc2ce48838592072c7258dc701d6025c1c284052982363a440c02d27251c26224950b2a3a21e2381c8830e0639a22f3c0eb0bcd1c0e44181cb1c42025c1c281d10e12187c000820b05ea48fc15988810daa0c9c6fd93ff0afe15ec7298e6504a634ba0e5c2bf0586222431f8097070a3c744418e69080a025c1c28f1d052a363c04b8385007a066c38181cb073e0ddc1a088a780f202a2444cda1012e0e14294852b080a3ad46b24887812e0e1498086370c3e3892441c883110e2222446c19b2ae9220e0008883058e18fa444c2c71b8d220e17c870903a2082c17a8883110f0af404b838501f610146c795331c95220e17c8097070a48fc78e956c910322046ce82c51b41220616382c91c9d001618e800490f314ac296887929923bd2118c231198521f65278a51088224b2386c43d183d1bee01b93fa8d6f12d4679469195ca13dc56e468d8a0213d457945eb937e14044e84305992e10f44d74097812e1814279868d00e217ac02385730b3e20dc3ac87dd1baa34b4016929700ca012c18245eb8e1a1bec30881c30396510cac181a0835f0a3cb434097812e14a4295816f89fe220c65540978d1a21f40b7852f012e06bc27a86b6835f14ac64d852b0a5e13d44448cac812f14a46598c170e4614a4564852f192217ac2958cab0a5a3294384951d193a2dd422583591cf20dcc5fa869128ae06bc5dd8097164921f6294887d0a5632ac4408883996e13ec64e488182de03ec27987030df64bc41ba82150db921f6295852f10fa10ec64784f5191521f62958cad09ea327a27fc8a70a02) (ReplayFast.packedGroup 6 0xd22556cae729b62ab2190c35d06414d9639486dea6bb187407c535391863c3c35c8348a6a30cac159534b813a027c01246a582ae1a9248dc38112360de29a3c4db0a254cf60ed839c8ccf1c7c3338616a0bb2acc55c84b715792bc634c905c95d71c0436f46a583921efc0aa86a495cf0d741ad89f495c71c841cb4adb95b62b8c57b84b315cd2b8e57884b115d52b6e5718adb15bd4c8601f86e6a63f57441c053178aa61f82222ceb3088a278a989c13911b220ba979d45908ce3bba203cba3080d2bc625b8adb896a2b6a4f9caab13e62b8c10a8af0a5e306145c052e7917e3a6a972c4df0a254b4e1ff805902752bb627d8aec82b7056c27552cd84b6093c7f552cba2d2096c7fd52c9838a021c4484dfd9bc637f295dc06f2a7e068a1a9c35313f9284e1a3835f14254abe2338f00a4cb49946a952ab866a03cc15c529d867e0564516833aa1f743ec128900c843308640b452918d4651b27f4d61d04b6093c7f44dfd9ac609446fe47a3803a111a05cc0b90f454a3e9828e80a4f70ad46e64ebfa60a4b0c96d8ebe9957510c0b447798ef232ac64e84fd147d49ce1fd88bf2b21499e9688799002e0fd2318c6fb0c61499637293048cab19542cd4e378caa38da931c38d03ad493e12e924e9b6b15bc6da524f84a643f2732c7290c221c04ab94db58b163fba63cc03d0a5d26b663c89ad2b5a28d225ec059097a39941fa405980b2047c1fa47898b161e246da524d84a60974857510d8ae62fe27add10d1eb54916872825322dd39ce37b8e72a48715741fa52298076353a910c25304be3fb2899cbfd16ba289c6258215189d448e2b99122a24f094c12e8f54a24700b474c4b7fabd2096c5bf49a7911a02044d349d193a2402a88cc55327151a8635088aea21b093c7c650ffabfe4462877d0ef049e45ba858d0b1049e431a1d6c08b075943de5ba8d43169943d62de83489387270c8e050f19e5a097c7bf4fff84b63ffa7f2c25d04be3fe27f0c011083d3cce12f8f32983b589412f82531fc12f767f2918e951f047c32d4211a1e208421aaca8f17ba0d5460e50f186be0dac1a98be4a13b088c820505d8e521b6a512c35906ca0d9c51250418bb2176c4498e74a03b1b042d885e49fe7313c58b8c5117fa521c5f34fefaa5e019a7f3cddb27953f3602096469bc30c9c159856308990f9e040824a82470f9c0918de08d4300f409f469d86821a743504fab9bf6429a372c03d0dc93c8634e83409b1f363c4464f1da24653e49004f0f918619ea75cc7291d720d22785c6d30af622dc2ef4f09a70219f43278226919b02744664eb18b7a3ac277ac0ef14593bbe351905c8d4b22dc3524edf8e662302763c6fb28d515962b2855b0bbd3b160c287111172003c0524ebf80020fd275cc8bf07e6194444d4eb5a9ba49f49544eb1865e091a755c70926652fae09b81350341271e5f58bb3138e2d9a251c4a30856075a478c73311e13a7621588b89d3700041f94e8f8df618dc2a9865a9d03079c0d04e7d880e1a1273dd515056937fe3618dfe9cf3176439485db0d8239d66ed83489cdb1bfc19582f29cd3130c76e4e65898604ea730c00107dd3976193927c9ca7394c1fd4dbf9b7e41d2729c401098256e2727d2911889392e9d6817c9c8b11fc47e4e3d8b621a742b54e399c0219542b54add95ba310271bc3e50b3538a621e8c0e9c4b13ec61c4d519aa201924e3c14d190125e64e38961138a25bc0a68978987b13d42808c3c8bd717ac27a84f7138d38861da85a48d431a842b542af855e0d0435184629b6f15746db49b1936210ec4e04e1188ee40aa706c7091c1303c49994dff8d9e0d226fdc47d08f6477a6f9c8bf07e1376e32b86530ad537461328525072208f4196888b03ad13be0ad84ee9b8f126c9bd4dc18b760d226dfc2c3226536de2b1865a9b631c7438f8c7e8ceb19bc33a83489b5b196c1a44da58b6a15aa6d0c6d70701103e0a5840e9b3b0d241a085290cb5365e294863a9b2b0cb41bb4d93865a02047694d8f865a075a6c4c6c10d9a0d226bfc6710cf20d226bdcba705fa302a251c059094535de03e80cc9aeb45c48e6865f238535b60f2819e9ad356c44634d678bca1a4c2b54835a98620d2481c90322dd359663495ad14553586461867c9aa704b409981d69a9b22dc44f85e49a8f0fec24e84009a7f196c44f4d3780f254841224d3584162e8c29482e9116e15aa373c0770dcd240e48191ca9a5b525428a4d2984162e8c0eb88910d0934960e381bf0345348e0c9818703ad127e24f859705da3466266865a9a2b14ac953851294ab34541b0835f14a93456618836b14390f1623e8d77078a1f7c005875b11a5330e03c8cc3278d33ae9698066998701e4240818b00ae12f2660c57b282132c60f28800995b162460f4c95911622c2642c6c50df5318e01f80a4924f249c1b5899e983f15c47144bff8ae24c7c6cc4bf98096162ca984bf58e2202925f9c407044d2e969eb86810af6230a5ccc8c703ad2e2607580249703036c06c81d6853f15fc14f4b238ae615dc81d4b07a62e34ca579c8930db12b7617e8baa959f0bfc5bc4939927624e417f894894fb3c7c7024a518b6a510204ac0330129293612f85a90f7928f65ff843f181128b629482b4941f2e645cb843b170127ee4fd901d04a244324fdc25304be3f9a272c4e50f7d)))) (q (q (ReplayFast.packedGroup 6 0x30daadec00103ae070c0628024ab7700040eb807d00492b7656e82fb06022f52ad6cddb27754a560ef8320958b29bc566893f158a2a744018ac2976f2ff4625898f18aa31344018b5c8a8f2edc2a348f580fa23d22a3cb7916620bfc5a542038a8e4a54101559da8fa363aac9c12d2b171c449e3558581d61d1aabeceef0f864f42abdc0131d5555d624d94d89167125c4594e55842239529b0c5f10a553d6e35e88bc8be30a3c00a85f10be63882612c43d18491dde38c93610eed1e468938f5a8b1f07843bb40518b1e01421b4c3690f2143d66f690f5089955ce03f8420a4ff49fc3e952c9839a4b22ab8c07f03ad55b664286b9117e4e32ab4c69906ed2b260cd840a95832b24560843d127d0d561aa8e54aa273ffc6a752458fa6544c60f50e7a1ce45ea877d0ef04ba4912997d32f0b3d4c269849190a9ff15dca7f8208aac7034c80052418e12118a3edd2410fb6272425989d4aaa70af47b65551801e0fca62cc99318d210f462c47db896e12c44e6470396f21f6c38145cf8b9e0812aa3cd2f22e955166979160aa7f1ebc09f50978032425aa9cc2b70a9d54ce51c808d134554be0cc80a6aa4b4d5c15a551d808214ba719ce332321545e35e95159d1e0d22a87c1ef0e6e0eaaa86d03904a2447aa85c19700de2362240c1f9007a01e46f6888b09012bde1d28eb106912b5e39387ba8483090414047038e062de24a4caf715ae2522078c0f103ad54163048544a9e3065c0534e899c363a243c6501584be405287fc60129e143e687f825d04a643e2a78c0cb050153661a488bf0cb5425e00b816312113ffe01780391e7d3f967f28fff212d49de93b8c18952b0e941d18eb129b255bc54a834905da363a15cd35705712b5e21e8ad6a9b715ec2358636a99f292c15154c980f2531e13a9592a98b0a3c4ad54c3811a0422a53c0f3067d4cfe9ab82b6846b1ccc11a50979ff2097c8b7508988ba10c251ad5b31a0d0d2e5a2834b173d0da651a8c0d06d2285a5f7cbef18d13eae16191369153415416190e288f7425c454847b211122a684b933f115132fe7d58dfa977f32fca298bbea42b096c81d502fa05e097c90a54a1abd6472a525c563149542ee6288d4317f928d61ae835b1469317ea5083f297df350c600435197c60d4462149d198be2fbc5b549c39386097c4e85049a38218248df4d39a0920b0c85d4cd38c224a24acf4c0f8ae611662c58458963f25f421f8c0e93b72c7c4a9470d93021c3461549bb93b626ec4eb843f19a526ee21d844113752dfeb188b7e944b34e43084363944a2d34500836316f5295615f914693d329545728aa106c627a2a50d2fb117d526630095b8a92f0c0c21a53799da60a0254fc43d153d4d460e29350832b10d49bd4189832a06240eb45f988665a542fc845499cf0b246734d09832206140eb4cd7856e54443a349db93b6342421e8cd6a6af03bc9bc4e45a756178a71bce37112523f69ab8e4511f9521e83982c3226135c62bd88b70d72177a3aecdc1083513966b885630eb903c627280f0a8e356dc30f926381e603bc93182b2a8bf3704210467d8e4e19f2a0ad41523c54b1e1da85169c2b544437d4dc18b6e3702659ce15084526ae4d58cb299272e346a18b508b7716dc2dd8d7e960f16ac58349aba58e26ac21e8c9292cb2594b44895f0876258a5c7cb7d171a10ec5c754578c5e0f0aa1ec5bd0b7219d2a15c6d12a3150961c7864f116d50765bb895d08822dd29f8d3f10f853f0e01d8fc2a82b42ac23f921aa8231c9c6b04e75871e39d2816d02d02d6427aa00c50f034d4fee198952505714fc6a4885d29f8700cc01b8fc2996726a4648843f19654fa637f86f50cf53c365658f0d159118ae38387010c5611729f2d5df18a14f866db8348a7a711cc90340038ae6000a514ca29145d4f2664e89a30882327a9a9c72726a5292e2ab85de9267292c499843d14b14efe22e8436a76b1c0421b53ab8af61b1445b85e095a32b4416482bf20c12b4689e82c32105250e56f8943087a2b429a8c1bd033d330ea788cc28123541404840478592011a46dc35111b5200e259880281c711dc07152e3837e4b8a406c06f10191c5e0f28716955b551453749e194262782512ca2515593bd60e78ef4a4df1c849d548f98c4e4d420eec1dd24dd10562fc841490eb1cb447c45238e56148a30bc71f0c2d21c643a8870818f046c06352ab8c4e4aaa9d7c4d90aaa108400e855708d14e362ed85d9051e00542b544078416101a943c1d9250d1ace1a786b2a20b0dbc9c6486986be44121c3c38710d11ef612f87bc81fb078c07e53ad83ca59229cec97d1c52305a9c9c2c920ed3eae23c8faaa7173274645843d134537ee8ee8dfb21214e1e82382c3216d4e068aa8719188d475617994eb11213aa603788a11ad9391623a8e4523a918a63148f6b24b135ee38a8ea889e34ce42784bb79af60bec5db537f996a2dd41808c16a6f303cc0eb4f89896a3272451c06f114531ce00e815d298d28ce30f833c829b27fc0a68a3294231c6c9f24a0998e641fc1619138938f271c64141ab83563e220a6ca11146a0534504536d8a624db23c8c9ff16960d8c5b541aba38a06ac8d440f181e21e429b6c54d0a02140c522509d95362af41808a6c9c031934713489b8bb61ca444d88931c0138e6394820b174607dc84e4ae79c72) (q (ReplayFast.packedGroup 6 0x292c0d6873b1b592cce9048b32addf2b5480949b183c2368a27bc4f71719114632893408463114411889b0addb08acb75d4dd07fd5ba69f688751d7527de4fb855726712b56128910095a74e4c31d922e87c70f8cb534a498a0a2b7a4a0cad5126725044a2843f15a524ae4998a49088224cc4958a488463110411856e7918e0692b72c21f05015b8e53d89df0a0a29dab70c22921fe0a4ab6fd4c706912f961ac834d06ce2f92a53c2b5294e0acab6eca79126e110453b5633ac660d941ad8aa6ac6727bc1ac8a20a5b34b6455455c781d6571a91ad23522f9571e31d91d3056155d65099632a5934b2417954fd8b6a53f49f65497a92e43fa780d5c712f9372e36586bf2aea227a67bc0cb052507460e894350bc52a3eac1955c83a350742f181d114070c4cb1641d183a2280cac1955d03a1280e235922f2dae18ea0e8d6dd027e0c4c6d78cf726160744a84846b0bc65b7c501857d0bc2507439596b3151e22da501ca031e02372c952933706a55b7eb6e8cf708d6178c2a780f32d9e1d0a904d209078d5b76b6e84c928395b76264846b27260c4c186813705260e442a789ab01965492b6dc46311f903ce15a82b301e64caab6bc22b2da7086c149435393c22cf41a98a6aaad71cac285956a9407029c5018a7316a254cc1af8d3b200555c60468a6e84ff09fca3e427b84f60a4a966c92f2ae233520e8c46b0bc64b34b6b803d1b1a396ca25940d03a2522cb69941cadb30d445b756d39ad600f4052807503160664b69915902562a4c7458900adaf4b34aa5846b0bc607449bc941c96672ccc64955ff861a1d9a9bcc54f27260c3415a52cda59a042c08681e508d6178c00a948b05261ba4b6a94792bfe48f4a0281a50e2e054c10e9378abff4b341c895832bfe1002b6acd6b0c76047445852cdace24d444588d6d02a63b4c0f285e303a2522ca77829321fe26aa87dd2cd21f55b4e0f28015245e4e4c6b580eb0c7604340aa892111ba26aab65cd2f22f94e4eb65939322e1590e37b964297a312c45e856d183c22562a4dc1e129355b3e2be8400ad9b38f419f56cb858e0b1484356c9a6da4d3ab63c22704555b161fd94dd04555b0e9ab82b0ad834b3c9bd8280963f2c7c60c55f1837e57c2b5fc3e10bfa10c2043c153010d5af6b5e82b2a4c316c41c69261253a5af61c782e3116d5aee25b84b31949546e3e6951a922f245c80956b9a4ba10cc2fe83f2acc7598c5b454b38fc2101ca5956b791f2565c73e56b59e060682ac3c4310866014cac356b383e2132409d54d1967a2d5459784d516a527dea68815713ed273e2808da28bd717ac4e740f18932125c07856a791ba10dab37c38d0561505e2ca9416931359bc4c44e61a11a0b0c8a2481990323982b52c72b274d0e861d0873a966b191459a566facde261ab51c2b10c4e0cfab4fc07d019b01540664d058b3a08024e7c9cf138134066828d0b09f634024e7c9d709f6273a5fdcbfb15cd1c7e38f8664ad13034c7e2568591fa312a787c7311e1d5a0e6e5854f16c106560ca83faad0316d40fc859929ba38f473a4f8999423e2464c567b83ca228447956778d8a59d670a8636ace74aa493894dc93ef4ce4a68855f13ed27a64f48e551ed623f2b38c1c7037e067a223c07f088d59be21d844112fd59b621f8c20acd710a41fd53d3a7a60d2246ec0c511b9597e0298436a45748ac629561b886e031466a54058df25012443d357110d4c0e5fe835b144d4b5e37b92d6925710ec4954655ac3652921f4c3e90ca91e8e23193330f464c0a26ec4dd1105398e28e8e632cbd598e4ad844116cd59860c7813aacbf04d46b6565d8256075a0c7c18f0306075aa5dc2c921214f4e2038602808f01ac0678046a413521486951ddacba47228e9c6270f99305660b84f518290cd60eb8335267d4746159854e9d931a5c7644e378af215cc8f14bfb8e0238da5cdc70926711e4e8a1910323a61e4c8e84b8b9736482227bcb9109ee2e2a5cdd4bb27a647725b9c4f50a022e6a1a8cb7309ea2dd21a5c34b06a20d741a28bfaacbb470c23c91a686970d2c5ab4f6ba7ce25d47b55209a426477c23792089ed70cec19c86251ed5340e2208d029c4b3894621565b8c760ad408c813aac9f593c4ba5657834e4ca46b54ef58c763bd409d564fa7ce49628acd159239159369f39462ac970acca8888baa0b34164b26964aa0b30b2482c564d858634bc89b564b9a5e41e282cc2bf1a5e4162b24d2a50a9d456615f9158ac8b470c15f9152949324cc498843f1491590e37f87070e162b9a497c5b3125d498e93182b4ac8318d41b489ad0a2e4722671d08702da404a35bcce30d6e33ba678c44119e158eea308e3aac4f228499d5625858e4202b0fc18b17e922e60c98187117149fe93f85d0ac3b1334200561583364d52b06c72911d61b6a5d4cba916660c0417d8bcc988f2ebc623560b99da33bcb00d5cd19b938467088fca97532ccc5d482fd185d3846708901aabff042c08681830dd2354aaf8c1c703a64b9aaf4c4970691579e5fe8c5506022d72509ca132bce2862af2c04b0b164cbaaefc9a9011a28faae8c65f20793a9e9b68ea7196d57069b689a89a0b140427a8d0495bb2b745bc8b5705fe2cdaadfc963130e0c044ea4b3396f22d4417f8b3290f3047c43c4c3780fa354a01cc039005e3d025e8cbd105f6) (ReplayFast.packedGroup 6 0xa3cb5296b3097e14dc1e585530aaa568ca3e869a80c30a3c18c8285258607b496d83130702570c98280dd026a488c18680610d9e159c28a80bb254a5254acf8461145a1554a7b4061851e0c6414292c303da4b6c18983812b86037405d9305026a488c18680cf151658dc43b83f700c24a94aaf837b24a611644fd87790ae63a643dc8609223901861bb83810d324c7c0308c5d17264f143ad8779107237d46114807ac2e252c958848593e61914ad9866510a2212c40387ad090a514c08089ea881312bc2678a291be6576420484ad03b618f4aad4567870212bc14780cf263e51f413f855d0ac637fc31e865b090e130c24d8a292bb210244d98e4b0acd43462b986091f72434443156078402101474349a7825e269c3a255f98c3e03caaebce3714c5455e9ab9156ab871b2470a940a92370674684891b0dfa1c1436c54479fe62aba0a1ca610285393e37e94469c330afc7b64bedabde4cdc1b44bb586b20d9450b48e19c32182455d8bed176a0a5c4704bd785f60c045eb4db5a69e393a59cc6091b692b3e5678b38aa4b0ddc1c6828514d2549498f8d110aba1a141154b6594c62d945bc4a6394c63f140be55a9a9fa3aeaab6c9ad03555446534863aa2af5494a888a2c95170a3c8ab49e391d238621a7ca8b069e278aa8cc245048e005c92154f380360fca910d2a9050243fcad451d191d2473a40cd305258620628abd2db27c938668d28f8d0782431a27fd51908d613fa63dc1c9038e31ea6b8c6ff0dea35c263dd3572b6d0deea2c837a94d3157cb634a67a55208aa3dcc25104a640fa34fd459264e092c34f84e88e3b153c1a98a7914ce277c5348a6b18f61c740a481db07321f3c3dc8e192bad1d4e3c880670ea61dfcb1c924f239544f6b51965a9d9315f43a14459a442581a0d6c45903593a76afc921e80c305f40308c5c97cb075c9ab8be498f744f463d9082835b53cc3dd81ac98474294161915697e3054c91c8db728bd2fae32295c2964f1c0c87b4b2184a63fc256cc6f103223a746844aa784e63742542d2a705c61f0253fc59507e929564be8d43135111162228aa7150a27ba4c4c25321e5252e53f8d43150d23de57c8ad91295219e053819317e90b7618c886705ba536a433c4010992219a3d1c7a30ca9219e200886705ba08a4a55831303a20a4c1fd86cd0d821b5c45f84c3026e04bc09a92cf03ae364c87f823111fa11ac704486788020b743dd831310ce0de41c0838d02aa0a4c1fd84c3259e1d12433c2dd03a114ae52a91a68427012c10944ffaa12196c9d54459aa1211aca71865b1b11100eb2488fc863f262461184412cd90b7620084c3061a0c64146840109920b7427f85db0bb20fec307860d04520be400a955d063e18dc66081a90da61ae4a3a956d0c3a080447b88670ef2100c690431f8c0a116429586c10dae0c7c47e452b8c0a153ca0b92a5145a14ac86995372a9622ec2c58e1117fe080222cc4591d922c8436e831fadee0e3418f4b21895e13cc87b42dd861a0c6416e431f91ee0dda16ec2f9080212bc14683fb07aa132418f84ff0bb61764307860d050e170c00a8c112aba077c16e8cc1035255b429588f716410b761438401095e13fc14684c916de0be41fd83d5063e30440ef860f0c1a04dcaae8b2706861b5c1ca87cb101e1ec416e9417145a565c295954b17d60dda16ecb9314c605f401780d310ba05a43ef8d890eb618f4032804b00920b742488bc6964f183c30685c30a9e505c516852b2a962c9c590c9a316422b0c5f880b12a6651ea731c80319f934561bc91d088b30f1c016845889ff0c6420084c92cde537ca358e371e2e0fec1ea8401095e183c306828704520a3417c955d061a130c09b865b24ce345473196f12df25bc478b94df0cb61534b0586a503465b6c27f4e639a86398cb0596f991fa4a94231854f2db74bcc1bc560bac160c7a731cd4316f22a7c4298b949a2b130c25784f31a2a0de41598e630a9e552c9998b32acdf1004264840107f6130c14682871822537ca358f170c1e1834933955d061a196cb378d1525e65b6ab37c3790566153c5a644599c6e1162508c36114210c7e18f8980945b59bc516561f814e00f4b0f44eb883a13aa958ca6b1a8629da54fc9591a86258a4dec77921f525be54f8aa6863f27044b789bd063e4ac222cd53708b2434ab7bc70929b1148632b8520a2e711d48b956f5880e089ab79c3f708655b46b688b56a737077c9cd80d6ade32dd45b7850116f509f613e8d7690cf219c276513ba2760af48b55587a32a0b148e453bfa7f62b4c917838d0a51420603f93be9c5f420c8278f411f8215cc1ec4d03a1020b0c89d46738eb238ba2eed5190bba19cc33688b696e713d42808d0289ef13dc5b98b9f09f62e5aa47c2c522f950e69c993fd9ad648ba820c38f208100161278004a7f7523c9c94cbf895e32fa6d2c6e32b0d11ee257847a97cb02049fd42af88ce0aba54ccbe5153116e6064943887d30dbc9fe42418bfa0fa2061c0c3048109fe2dc827e971307ec5c44d9d83f23692168c2d1002912f625e83f08d370e346ce44f18d3613c2747c6f71d1d048e2ab8122a0831ca482052bb83ce4aea694c1f71a5134d60fd8d34920300f448048e580f62392002c2bf0009199e25b8666a523058494844a38e16128a60acc1518210abe07a82ae835b))) (q (ReplayFast.packedGroup 6 0x2ff451387132a45139e04484af051e0d0c3bd837702c213f43bc90a3184618246da8c7e8813000c0978135011206b40b48b8106260c3406c84af03da102427e854f26ae0ac40b084e72c8113f64ff8a6d16962d9c9b88b608813000c0978135011205a45c0961106260c3425780cf0686565c1bb816116c90ab62a789b283ff55e400141ada7b2000e25781ed000620bc06e930525b64dac05f80fb03fe376426481ad03f208b4a3e87c30aba15542b184f1144e313458b8c491896313c66584fd08961e720d6c1ff0992000c26581ad105e4dac0f680dd017e4b0c982828b01be0ab46d0942f051e4cac23593fd16b90ab6b52942e835b07fc2648003099620bc9b5828b0f5e033c1568e57274e4c040d642ad88124274b65420d80de5b320ffc003105e4dac0f680dd017e02f496d81ff28fa15742aa8795272e56420ffc2ad03da037405f80bd0176000c417936b25b64b0c98284af051608ac0ff84cd0986037c974804117124c7c347922f06a65bbc3dc41ff800607b4417936b01ba02f4156822b051602fc9619305051e1b340fb820d2d423c240ff872726ee292c1c095c88d9b0a2c15681ed01ba02fc05e8003105e4dac96d92c3260a0a3c26780df045659e43c7951105d232bc11d8f6b07020eb636683ac8f1f4c7c3c742ad800612bc3ca84cd098607b406e80bf017a02ec417936b25b64b0c982828b04564ba40208b89263e1a3c5bf87b9245e072c34282ad28151ee61a98a7314ee277c9b78a6a8f2b07b4545478fa45e26ca347d31f0671188e12f8eea8acf45dca81907089cf145437044d58106107a242c20b17461d9c9a4868488771ee445443ad84162e8c45b83ac881f0c6cabf44099c6e494c7e28298876b139c21043ad8d9a1b046c4827927a50e1e094836d099d0dee2b1841e8397154c0e5420d8af6533c92886c50d72083411584070cda082c1da8ba3116d083626794750c6e49f453441ff9e122b5c342414d86c629dcb71934f14d503e631a8e150c6e1aec2a995a31b59037e31a828f0af64b74b3b406181020cc476d933e800704bc09a81ed061a0c4c18c82850452037498292c300060184b5984bf1032037ca3e827f111a15742aa85630b7a053c32d8637067a118c1a482b50a6e004c3c7968481bf12fc98284af051e03e4279853701be18d4a15932b0d1e2dfc5468ab315022ad426a8ab681bf01bc0f680dd017a02ec96d92c3260a0a3c0a685c32772010c01280df03fe592c0a7932b0a3507fe71b83390a9e045c5f68b3f169627fc5b48b311606123c1178795041a0eb4879414d83da4b6c9619305051e033c5bf81172c964cac1b191cd21a22aea08bc54f14d903e698281ed0a825a9437a8e5706c60cfc0a68ce3239101860f680dd017a4b6c03080f928fa1574ac88a8a81f301bc0f680dd017602f409a80610086009496d92c3260a04bc17c828f022e07fc1bd854f01f218d436386bb0c3a49cc31b84cf2b4657a21bdd2a5081203cc2af86232b2258f20ffc4f3095e26cc95884c307f656445bf95b90abe372c3dd411780de07b406e80bb017a04d40308043004a4b6c982812f022e07fca3a935d0c6d07fe2a9857b2b2206b65bf8aae822f07b496d828f035a4a94b2688fd137a585a030c1ed01ba02ec05692db25864c1409782f9095e0a3c1de81ff09e60dec030879928fa22342aa85630b7a053c19e8295056a004c1e884c3081e2de450781171a8627f45a98387165d103e207843b090a252a21dc5672c660d941ac8a1b08764b622b3d1cf2c5e293a207d617081e27cc6a18365143901861bd813500c2102499580f301a20ac2204c73b0a2e053cb25437b8afe18d4363967483ff07b406e92c3260a04bc0ff947d111a15542b185bd1d261f820ffc1ed01ba02b496d92c3260a0a3c20481ff0afe51d20ffc2f903fe1cecb2593f325c20dea0ffd64d052a0ef4257932b0dc20ac400996470986159c0ff8a0d171d07fe5498a0503fd159e87d8806881307b496d8135051e102431a8060881307b496d92c3051e06b42bf967706f72dfcb1b41ad83da4b6c14780618a9e21da001c135025e0c4c17c838100065a94b59850b2265000e030831306ee0e0434c81ed01ba02f496d92c3260a04d49118285025e0c6418682f900064c043679273035a0c9c2b341ada5860ddc1c08699260a0a3c98f92a50811000e030831306ee0e0434c81ed01ba02ec142813506320c3417c84af019e000ca3e8327278a15542b1877921ee18dcaeb400386ee0e0434c834303da037405e80ad25b64b0c982813505f212bc98f8295254a0dec3bc8a8b098649cc364800280c30c4c1bb838103da037496d92c3260a0a1418c830d051e2144030857d2772130c0d64a0d941e13d408b4a05940a283428184f50876291a506ca5b2b66283450ad5ab144128361cb87cb0f562134165926f02022832502ca57145107fe614840f0e4a0e5c3e587b103fe10ec5df41ff99be514c5e54003851e27cc81c8003141e07fc08b8eb31429045e5ca8b83166e28145848b5728a6045c0ed814b1bd507fe5ac934f1739000e06790a7243607fc080800283ff447c0ff8ed4949f28a47598bad188a30d461d8387144528a652c8c3f042a33fa4f9cc2d081e3accb07440f9856293c6728cdd1792076c20749eb899e37cc256d6430959214634c812f026a) (q (ReplayFast.packedGroup 6 0x534c5f6860a81bf07fc0f6800301ba4c149428285088a20bc2fc8339277a03ec96d83190626008417c828f17da0a8406f863516fe4e64b1442a1851e0a84afb852320262b5482e42a196fe182c5368ab313ca2aec54d8a8d0a561c8c23c82a083ff000c189838127321e54010c00307fe100417c81ed250a0c4c18c8021011200fca2180d90a5e0a14a49813b066e044408c82b129721f842bf8377051e033c2a781ff16f21d4c38e86130c150cde01f831300064a140f6813b277a4c2c08d8285066e1a3c93a965a8c2712cc53a460bac8a412453c45239fd2148a2fcd47d1b362232291d6450f71008600181ed01ba4ef42008041021e008405d80bd17124c14417828525b60c4c1ff828f2b064e5c2a985551d7e51f4444931f16fe1bdc2eb963689bb1a047138638897b22fc1f94445a77a596c075856328fa44f21dac6cf07410e468bb91a122860aec3c9408381060ed43df434fa6062d720acc5ab1b2103e622285030a0227d2001c00301b205646f6926501f10ab62b78609106a37d20b1c05b045503e6001815900f2531c25e969501f2131408f84c3097e4dac6f680d903da0a3c142830d1a22363c5f285550ac618dc15640f98516058c001815901f207b49a4876701b20a261428d111a6e158c9314163800603e40f6813902364d243b380d903da549207cc00302b201e4a638ded01b21d140b180f906120a2426e8db71a2103e60f695ff0c1613240f6800301b2056403c94c71bda1d140b185f91b2a04bc25e828529de0e4429194b91a2256c4b08801302c2158c07c834e8c17000c0ac8ded01b21d1403c94c702c617e425e93228bf3000c0ac80d91bda12f401f8523825e07e40f6828529de56c44d344e78d92545225ec00302b203640f684bc89bb01e4a63828907524e8c3df44bdaaf20a1419bcded00f23444a1f855d0979058e6f686710cf235fc19b90f482b3058c0ac440398022ec417f8c6a82c7356c001415982b2132c25f800301b20a2c14281630723510c0f695ff01120a3c0b495792a8611ac2f1950909fe5a942918e371b42089c1a7d379069d058e0ac84cb0992000c0b181ed0272046c9a495ff050a0a2c06c822b2a4a29a4242854724c6072c877811682c707b4aff82850516056426584c9097e000c06c8089051e04bc114957927b258440b48b8101f2058c1a7852307020d8c8e8434f83da033c4418b6f078e581486940f9851e395c0e593a707e617e407c4163800604bc04481590992033c0f680d9097e0a2caff822927b205a45c09579050a0a3caeb959724c65b0c2af856327ce0fcc95a95b522ae14dc395840306c6278a0acc16300060564a2180d903da08ac1058ba3069e31e426e434f82c608ac1058ba3050a000c06c834f098a49940f6876709cd0d3e00180d902c608ac1058ba303da4994af6416380060564a218089026a05a40978b81095e0a3c1868313063208a40b184c309fe0d3a0ffc3630a9e07fa1a7d4431c6e03641c881ed051e0d3c06c81ed051e153ca21808902d211ac704920916dd0e46a21808902d207b40678da107020ddcacb86d302c238dc44188fd0ef22ccc85191df1f6633ac42e416386320c4c186800302b204d406c84af02c613f40f6828f29b6153c1a7c46b24c5058e18c8313061a000c0ac9443011204d40b4812f170212bc067834307020ddcacb86d302c238dc5b241598006058c0ac834f07220fec06c81ed09ba00f4096871101ce08ac0fb805b00490e461c8838f2d8913760f68767050a5b12222caf90a0e27ba1a7c00302b20364142822b04162e8c932834e86a743b41299192869f00fc0f69317090907fe9b4835282b3056409a8163099a000c06c84af03da033c1868313045207fc31a947126d2111426e83bf13c2284c1a744ddac220d4c30587b8877f2b44b0883bf20b111160ff94a3000507fe1148313061a056409a81630986133400180d9011212bc0f681ff02d258443a2844509e6184c26e8b328c2702240b481ed0a9e5b0c955951a888b033c37089e9088a0534305c7912c0a5962222c54f239259343bc41ff82b204d40b1800301b20a3c0ff93952a864de443b4159826a07b4aff81588813094c88d4159873e0d0c09a82f902c6130c266800301b2022425781ed051e033c1148377071a1d14acb8161110605643bc81ff2c2210243bd90f72146308c3048c2d1b6a28a2204ca63166507fe6dd96f282b307b41cf8377071a058c261800301b21d140b088832b2e05641c08229050a04d426684092c2207fcac881cb051e033c5319209171d102609781ed0e220d0c09a84cd011212bc14780cf07ee00fc99095c32b6200943bc8409172605f490e8b3910e110265bc8a0f1196184c447416382c6102400180d903da182c1c784448c171314142800301b207b4115820b1746139c096890089cf08ac95481ed051e04e4ad7969527c9111608e89012bfd10260b181ed2bda000c06c822b04162e8c93241ad8afe0f3a0b1c319025e04d4001808903da058c0088711079a05a20b1c22906260c34097813505f2000c04484af03da0a3c06781ad2c2205a45c08145081218d463d84e726d213f4af78ad111c2058c27984450f2259642c58fef17fa289c305941e888b2af46d88444877f1e44b2c80671f8a162c3ad83bf2349058e9b481450112550c0b186970dbe) (ReplayFast.packedGroup 6 0x1bdc782482fa976469a40cc04b0889173e2bb85ce900f2acc55a893d1536200c55e47bf802a004c00c954b11d91ee63dc954b056d1ee6b5a81a68f530f2c1e685532aa11e7624d92e68f2b15742aa943315e51e4e10e82928f1f0a4c13b822a8ef72274149475381ba075a38ec347167d1c3e383870f280a4eac27346e58066533472046cd9dfe0a4a19bc3371b651a769998b8a8d37058477785c503ad1a3e80095d1206505b60d3816d13cd19c6952945928c5188e8b2916722d656348b0461384162e8c0fb94568c1728f44bd45f98c020a4a2efc2971c4516f6a8b86348b4716cc74f459184924c7a2b2d151057e46fa2b0c2b10566007476d4559a8ce5b7a297c03519d24fda296cfbd04a63f22291cddf1bb913fe8c29177230e11bc8c544e78df22baa24cc47f1a7511862188437039a4b32222c02d1b4d10260fc888b081110ee086810b03f200944638c368813092c12486e911610faea6e965f044d0efe629898f087e31221dacabb127a0ebe2208ab88483090444d433794be406a170cef704b61ea2150c5bd04910a7691e9329111905b60b68cb9205905b683f900b02da46f209dd2230276097c856413b964640fc81e8fdf02763cea126c079287d08de0f3948083e70fc425d83f483db287c50a41d38f7615f42b28ebb0d3902ae2c880aa839f102490c413b8c122fe2076c2e100c2075a06fcc9119962c92060c9f1155102f605e80c12486118206ec4991c1102fe1d7932c804312842ca86210cb5000e06e80bf01be000c08580211746082c38286fd03da0a3c1158135063218d407694c129b61b7a076c635284202641c681c90e160e2c0d286d10a1e4e44a4f820104324c44b038adb152211bc31140bf81ba000c05f80df00421c1437e810b29821b741c6838b06aa3a2a06fc02101ba000c0cb92c281bb000c01081c901be35b40448705071a1c3c37e838f071607b41478daf01ba05a49ec83f7053a4e5497b96950db6345443b40df8042000c05f8089013e037c01081cf03a60e2c00180dd1235037e925816881bb022465540bfa586008205dc1812cb9026e56e8ba90e0612dc5e840218042000c0f6809b01760374086810b027602fa06ec003267604fc06f85611e4502ee04d8021000607b405d810d021604ac07680bfa5b6547c49640bb83da008400180bb013e026c04e82a101ba19dc31a93b3099e036405f806f119a0a3c1f593e481bb02fc0f68021000602ec04f809b013a0a8409795ff01b222c4b61854f16b902fe0f68021000602ec04f809b013a0cdc15040bb8136008400181ed051e4b6c06e882f251e547c05e95952ce24ef440c8cc50aa615742ca877b098a12fc24a8dff076a27ac00181ed01ba59c405d80bf049a4b6c14795ff11f2177cb14843b1365026e00181ed0136027c0f98237021604ea11bd5db01bd07ce001809b013a027c0f9810b2a161b9494c81350a5a01bcb3d41f38042026c00193d9013a027c0f681f311e6524c468855b0ad218dc11b4337825e4bc20f9c12f0006026c04f81ed03e601bc5c094ef1ad107ce04d92f10005026e00181ed01ba20bc05d80bd0136576cb13409b800607b406e80bb260a02f475492db00420a3c04d81350b46066c0f9886e8137008404d81ed0006037405d9305017a3aa494793b9277a1dec14783cd02ce004c3ca93b30a1a12fc23288e9241d026e00181ed01ba02ec98280bd1d524a3c9de877b073e008471b8003251e4c14147809b1c56178a04dc00303da037405d9305017a3aa405f828f019e0cdc1b988e923ea3ee404d91e4866f0de49d9850f288d0a8647994930ac253ca144c553090907fe37c87010db5008600181ed00421334468810d021604ec00184cd11a2042c08681ed2bea24b20e1c3272d8504eea8580ed92024a6445140e988d6542469f4021800607b401095db01be043408585a3125a046c372852c81bf000c0f69312804307b4189830d050a08a4010812b2aba037c001810b021a07b4496855b272d008600181ed0042027c04e80e90fc2156c46c88f317020fdcad8855881d3008406c80031cd207b414780cf08021324097874525e222c4691815102ae2234b6192bb08ca0bdc07484ff2c6e21dcad28359077d03a62a788fd171d00860018e6903da0a3c06e882f260a3a04b3896b3076a000c0f680dd2ce24c1474092db051e03a4b25832706e6008428940e983da037405d8003260a3a0496d80e928f2144c3518021049209fc9f040e9800607b406e9671260a3a04980882f25b60a3c44683791c5658dc21d887680431a8c05d80031dde119c71d84612b3e157434d40038042074c0f680dd0006356c6d740df81b22402010c021000607b40a0882f25c631e409f40218042037c9ec80e901be000c942802103da04ec9de930b051203b209dc0df03da036463c40ed86320c4c001928503da524c09d930b023244f45f696830c6a4e646388a0916b903a606f802127b2037c18c831300064a1401080e91b2a03b40958b8081db378403c800307024e641bb869903da524c63884fd298e139c4db40e9862603b491280eb01d24c7a076c00306260e041bb928503da524c09d930b023259a4adb92af1895037e18c831300064a1401081ed051e4b6c14280dd105e4c149de81ff088a17e406f80411f9a0f3c0d6810f16fe154c07681c31ade)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3bc414794ad051e072438286fd0e1654bc09a867b10aa1b74a21809903821bf42a0828f071a0e3c1c582dd13a226fc4e341c9871e48fc2ef8ef10392000c18c8939298218d4727944305b9177e5d1820b0bbe51cc04c45df871e48fc5d1820b045607244f0838f247e07240d682011bda177c23c8e5913c5177e1c6838f07162ec45f48d3b1522177a4f1ce7f049e384a0e4cded03920e2c0cb931e93c304d404c81ad040215e41c7923f174607241c58d0508f2206469e8d2703322fb2003c0071e291a363468aed15f1277e5bc8b3b05fe2d6a4dec56b136f088cad64975889a0f9c0cf4415a61635b2121c4150486234248dc1551235090e18c82428cff4a340368dce89b34d044ba8f208487090c0f28155082a04342dd923b0d024c549878c72848707941c68155082a04342dd84d900f201f411e8243154a24841b986810456356434245bb8006005445744d9821610540aa819b058216ec26c867f11c204340f28003002a08f4457467f82aa571c19c45bb821a042c20a8155071a0794001801506da248448486e911ba35dc98a87cc89b31cbc98a833d247e19fa20ac4cb0006133400a8415021605541c68d53021a2374b434415898a132c2668155071a079400189b709b216ec20a94790a261a8c9e8957d082e54b4a4888bd1afe128ca03922a882b000c4db89bd2922500c26585bb03ca26dc4de89df0a26000c26684c509b24f4420a8155071a278c4f083110ecd278e00180150aae187c2948d61085a1d124f0c38d099616ec0f289b7137a277c28986a30006133426284d927a2498c718842d1afe4cea4efc15506e6143ca06819f2cce09fa4dec5bb098a132c2668155071a07944de85130e4e1a6497349bd936e13140aa81e5071a133474d855f25520db400184cb09b21a8cb5892628b77000c0f284cd099613144db84d902aa0e340d081a30f7e51641b78373137a16ec9548e9b06da4c322ddc00303ca131426689df256a15742dd85b70ece152e2a5822a93bf1bc4b5c84311dc209ea4ded459137a277c181827e93bf37345038701256a10c24ded459071a4aa474d94970aba3c5c6888dcd11d608e226cc155071a119ca3c84d90f7e119499986a31dde4ec42af8e9b27e11366233838d268e144c26c8341086a09fc74d80010aba51f4b5c427f886209fc21949b984e208aa4dbc4cb00061334b4349a7a9221d2a48dd4710681232e0e281c91b1d22e645c825f04ba3f4a45cd0c704b63f72445c03304a234ca083c5b3020d114e2299392908f55dc9c940c38ad6227406147a58dee0b8c516474983322362347c6d11982537c78b85af1d2215ec18d88bc8b431bc445c80a68a974aa4a4883ea8a57586ca5243ddaaf61f8218dc5b11acd0a9eb578c70854b1e2c95441d39e221d22005d6390efa1e143ac802d0f4a01ac0e9845707ba160c2a580650016011415282a7059a0c6c11393ed216609447ef43dd83a6115c1ee852a83a701ac1a182bf04b6093c7f893ed0f3253f404081d31a42222a1eed63907ba1e143ac80672c721df439f87850eb215cc016877f1066209406780d3047208a4347901f1a421e2c80d83f7255115269f685b500060a4c4ef82388a575bbcad490c90afa469c114922f1a41115e2b984572dde245c80995a92c0a040c2be852a88af082c197c00304730a4c1cf822a80d701ac85e915d0ae6000c7b6802d009608e47fb80d32d16040c94f8bf90ea2451c128825b04be18143d390e32282457c70d8d4b0afa0994b7482928473457403590bd0b163db402580030ae6220422294850ea21d6c3d3883928d2386ca7d859f0b4209948af860505fa51fc149913521c60e7c1279140820f15f42f0410381a65552035d15d065e09c487182650ae63db4114913505060a1410d81031fee01ac1288e410efa1dfc92b8833047215242d0865d1195040e1978285050e08a489a8f6d04e2438c13c810320ca115c12791411d6e246c08391530d0259fc76189b888af0cbc1388f6d045244d4142810320ca086c10e828321c609940fb8e471bce1df492b8663108e1a048a5807b11422362081c2c708ae040a48dce47032e2366099891a88b715cc22d8de68ce715cca9a432fa2ba19cc7fb832f20ca08a489a8f6d027e1d243c287590fba1edc4db9148865f391c3398ff7137a269c12d914104a2438c12f915f0b6a19044ef8f6d0452236403e832f065a44d48ae80031aa60a4c3408605089e4b444aa91230cb24dec8a449df865e0cb41d183a52b3a047473e49bd9eda26f48ae8f111bcd26f633988d91fed26de8ae85731b321e2c95483f7228d269e12f825122be4fb4871492d8c9e19f2339c92d22ba269c832854f11f205947b68103806e15ccb1c81030ce61e124d3c003125a029c49c803d22ba07dc72381e502fe2424a90802500ea1c446a989210256454c34093fb226a197c5bc49398006042c051492d800653c40018229226a3db48ae81f720ca1d243c287590f6e45242cc94dd090a1d349e5819105261bdc38383812082184248dc0032b2524060cb88f98006029a035c06d00d6452c48590e291e7012c6a88e1a91c3000c14948d981a63db2465c0d31271228e2ba927e911f16ac2d4910e9117093c12d825d220e406ca3f91e491130d2445e9433035121c6394861090df07944414851886249741fb93bc906b) (ReplayFast.packedGroup 6 0x2022023d40b07f5001e04c80472886001a023cba3008e4b0c03181691bc6355ca5586051b0215cc77e88390f0e379c1278d631c9a362a0b4d2c32959018e96194ab008e034c0148ba30096018c3aa875f258652b43028de301a600a45d1910d1116385a023d2c3295a344c9618d411bc6347ca558605008e20e43c3857304a23902023cba30ae63bf2003c047000e05a46a28e4d1a9105a61c582188133000ca564007800e011e10c820102062e8a003c0071bc63504100803b1a4e347c12784d70f0a1f740238099071a344a023cd27000e378c68f8d411a3608040b48d17008e2e8c2c594ab0c0a2ffa003c0070baa022412f8b168bab05a404c8d6304ba3612003c007043308640b480991b15001e1008035000e135c3c287dd071b15c46cc438b880a0802003c201071a0e2c7418f15000e15d401d825d040a1e0441f85d50d4e0d5210cc219013205a258bc25b1bfa3a1a57cc57b174a226445e4af78e464cf2579c25d049e414a4c4c9892c052bb62b1842084af095c1308ff0827704ecb108475240d219e6fd8cbf08fe484a373c6e71702219a575c3030f824c9a18ec31d05a5262612e8988912302740bf889117012b960018b7929c2598a038c04d00e12b5e2b58893116e1b7a272d3af0fc2004400984e495ab58dc1478ac0957301fc46e841e956f242c22c4ab5832603746914aa580063ada2b4c7070ad1048e2b18122940f54f46cb40c38da6281a00fc01f0185232e0e388ca8e93026446c470581321d222a8c3f70aa10f8e04c961e8037006c1f143358e0a0cd2240c00309011e9638387a495170ef47e14a81818a594a53ac1bb18f509f6029827c94e7000c72d48ff8b6a4e0a050c03d0142062c04c88fe94d7078c001949a94c715bc9224a5fa9d64b2252dc5af24c122ce4598eaa83f307e4add4a59871a4a72466c38b15ed1c2e0f388cc8ad31c2c74741238ad2048a16ac6ef05a90f8e00783e294af158cb5e4a4f987a389219ac6270669292604c958a948f1a246bd4a3d85f625aa4d9cb6716be26cc21e94c4945323d41244a1f80de0794b734a1d86321a0250ac041248d106e21090810835284e81c800b08ea40aa507d00f1fa6400c7448f2e941b48c42b58223056928262da8de32b39281e6f18c850c3e09d4a7e4a05a7ba4bd24ffc72b097636b24fec00303a127d62d78602894f12a4253859507e103e64f380f914922b92476c1e511d927ce2be8df893e3182478949ef980e1104604454d9d4e153244dc73514490f6e39a86111a9a1502118d2df0525085e11889bb0a0213ec2f58ccd087e33fa09dd6212425002e00590ad0276085c12f8fca842f085c848800b215a42ac7a6813b11364bb43ef87872c72094c12e9055210e27cc4dc83da8277002c856813b212a16a410b9091113615d46fb90aa9137085c848802f1e9904ee855813b1e991d86025857529e90f6ea5c89f120ed04ee00590ad042e424409d8d2f04a6242c82a400b842e42442bc8f4d07b641dc0018d2127260af4035800b1f96034c0818ed5209641541388a508017002c2a4c5e308d6552c70380a687b73d344f990aa842f3d3404ac3db215a002c04a81072129025685585491bce1e143b08217012a3f2a2a4d0ab02760f6c85682171f96002c6e1825104b6415484382710a9101c6036802901a601c477443dba1560f6c4f9907687b742ac2b782171f9600a400582f901a6182474c813f21260fdc1ed42179136085c855489ba156226c4fa89f3045615cc01f89ef07ee424c891952b019e20c4052873f00f6374c213909493eb42ac09f89f3845204ea4f7d283215a49ac2aa881b04a6415244dc00b157642ac44d909307ee42846f3813b0ae61dfc419968f045241da44dc45b2155002e00590ad13de424444d84051f95226e4f790ab1e9a04ec114907721220a1c44d9055297234849c989f1857a0c9c03549ef93de3f2c44d9055001642b430282870f86293484a49ef9136415414789e5807e396a44dc00b215a16ac7a6860504a63c4a005cf4d215604ec0058fcb050e0a34855860d051e005411485731136424c2cc94dd20822794843836303ca12124f2c28f002a41041c081912bfd226e8558f4d00163f2c302952b10621cfc6e98425084e2792005d0ab1e9a181409d80d32246424c2cc800a87b7182412f8aba801742ac1ed808904a2096c82a9087045209c4855907714a23d34035878b057a499c00543db8ae6370c72087850ec21f746cc909107b6425404ac09501a63d321edc57d03ee16cc08385e50c1a226c1ed49eb8ae6182492f87bc88af09940678238842f1824a2190ac827700b4825858b0ae6012c4f58fcb01a62fe4af0929f00c6181482a813b04b61d442da90870f4e085c132944108ad27ae825858b13d642b4a7d88370eb222024f5d04b136a510c84849b5805a15cc4da478da9ca1e324f4c2bd00d5279695c909493c7000c16e49e1838e48e4b5c4241851e005412049bf880e0faa49cc0d322450f6e394828f002a4dec02d87ff0bea39d41438bf2825349f469a812880e3496c39f804d084e01c41ed4855a55243fcb1192208dfb1c046988cda85e3093c89042efa6f60bc2092c12505dd19ee3978f08863f0c7c4dd83611281177e91a9194871f066437041c9a812139c1e141c18dee1bfc38388888133026400194aa8133)) (q (ReplayFast.packedGroup 6 0x284c128825f187904ee09d800a989358e40169506987b414c88e8475222527fe4948a37087e2902003c00713fd224600388908dcf001c3734ad7800e2b5a57cc00715f12ad60038ab48573001c15c41c1800e07021c2c00707090f6e00383da8393001c0e44241800e09021eec00707b9168600385a091eb001c47a4c3b800e3b122dec0070b792226003888890df001c437479d800e1e72347c0070d1d2a560038a948ab3001c2ac429d800e0a72230c00708c130de00396b6897b001c25e40ed800e03b221dc007087503a600380e88177001c05d4061800e018261ac0072a39070e00381c281bb001c06e4c2d800e5982614c0072d852b660038ad897e3001c5f84c23800e5bda5f2c00717c9307e0038e788bbb001c2ee4c09800e4b32078c00701e12e6e0038b9a831f001c0c74887800e221a459c00711652fee0038bfa97ff001cac24879800e21e25fcc0071eb52fd6003924097e7001c6914bd1800e2fd20fcc00703f12f2e00395bc977f001c62f4ba3800e53625cec0071d552e66003933e971f001c84b4b81800e517a5b2c00726ad062600381888e17001c3854b5f800e35c25a9c00728792d3e0038cd6967f001c6844b39800e37023aec0070eb92cde0038f0a9667001c7224b2f800e3622573c00715cd2c9600393529647001c6c74631800e18c258bc00725cd2afe00392729537001c9784a33800e37fa514c0071d3526f60038ec6936b001c6a949ad800e3ae2496c0071be524260038e7c8ceb001c33a4903800e35fa478c007196123be003890891b3001c6a648c9800e2e0245fc007119100060038000917b001c45f444f800e113a45dc007117922de00388ba913f001c45b4895800e227a446c00711291d1600387449117001c4464883800e220a3a3c0070e8d1c4600387108e13001c38446fb800e1bea34ac0070d291a1600386849003001c4004529800e14a2208c00708210f0e00383c281cf001c0734349800e0d220ebc00703ad1d4e13995988e032dfc4a0469b800e3832309c0070ea5148e8b091691156459a27ec003014e18d4103824308990db623f800a86670af4163906086230b1c84641ab83560c6433e41ab863206aa079c0f326d1095e0089254835706ac115424b85820a4a0d5ce27099613340018015035622d43a541ab800e389c3098f5b0582087c47040f983560b044da800701f20c44327867d0c5e4ddc30f8003002a10444de40f984ae4ddc07c95770026006400e957f0c3e06ac1608355169e0a5408e836d0622193c0018015066623bc95482a3040e092c4f588091206028cb188a8d13ce2a6c2918abe866706ac16089b481f303e412bc1ab0582222a07cd377055618e400382570aaa154c47881ab0582090c1b1891d06da4ddc188864f0006005432e96d30e5e23bc9eb863f254e12bc2628333258e4aa407c90ef16fe13f44d688d92c49095e00381ab05820c4470584cd123a12bc121836306da1314954855309fa1c042aa88f1023a000c00a865d04f251bc12b81330e92080434d8b7f258e55b212bc3630e024d2419f935f04ad23c69bb82ab06da0c44001801511e2164c2d285af0af615aa478c31126ee0aac49681ab05820db400188f10c7d24b615196a091e31cbcb6941ab800623c449684cd099606ac146922a83574ddc30f800303560db4188864f0006090c1c093612da524b6188864f1c4e0c2c50641ab86f20ddc15b8d6b0daa06aa478c311125a23c4506c38104860de20d5c1e50f7d03e607c81aa93d706fca7749b586da25f600196d29117193c1b683110006501cb6941af835e4f92440cf331f5921960ec81db101b000c4be4809800e07945cc4773a7962ea23b0c47d00151d7e0f2880c8eab001c37b86ff0e0e0cfcac2438d88de34ea13fd4910f8609fa01cd083007242141c68fc10c8327ac9fc8e04871b0e3483e804520f2175600184d7807e36321c6c039210a18247a0804520f2000c2d48f130f7a094c7e089e5209d01160228f40820718249144045807242142ba90831b921f7c3eb875b1066011408188812089040e83f8039210a08a483386092d1d01166908039210a0114129904f080a3f0403c94c70ec24114138881b0542001c2b1855504524e4c45e86368187094caa44045807242142ba94e713f100e67a080451f82510c83c90830ae234bc01c8fc4808b0114005407182525372022c0d3210601142be85730052022471780c320f63a640388605020e41f2061c0072106040c8228bf90c0a35c475d80c30d8a22fc6ce41038b6a01bc320859910b602042b58e3d146501168418573011201bc83c80d3020621948228e2f1a42011413886410b6a135a01cc039071a411201ccf411baa1f7c3c3963900de00e47e08251209e190413885b5002e135e00e822927da419c9c982bd0af6283482b40399e8237543ef87872c72033c3eb88330faa496c2bc80390fde175460f952b0b0641ec00387ef209e01bc053954b0eaa1094a7c907d0b66535c26b842927ce183c3a3854f0fd6330463a475580b60fc4734937a8bab413c067860509ae41f421f94f889af3634a6b801308d6168c9f39538871b26d47a0425784ae0e2e001931c84af3f041638ff884ab095412d825f239d095681f825d2025086612b912504aa40fa100c007145105a672b8540813354cc56140638ee6) (q (ReplayFast.packedGroup 6 0x100c2104001809e0dec06e81e500021ebc1e683cb1d2e4ee475e80110aaa155c20581c702aa10841f3846924ba070a000c04f06f603740f280030002009c02083c90342069c9d68e692692071c0aa8375095e13341fb886f05f2241421983e928661b4c1f3837506860374001805f15aa4e743908ae324a611644fd87cb009a21340328bf708a35a743a843e9802a317c50989ab15aa09440698729076e17643608d930c1a321445496d9153d0ede475929280030004027c1e50006042c3df400186f6492c3f0857d26aa102c43881ab0dc2155c2a980dd03ca000c00a84691dce0edc1fb93ad030200041fa88dd017649741158303009e3c349e08ab70cbe30721dbc0dd00060054b5389aa86f70374071c51303ca038cac181a1034e4d240aa839f06f1038e0f2837b01c6042c08693970aa61554204815300fa0e14490822b13721a12071c37b0606038c06e851303ca000c0d081a7275a071c46596f3050e26aa1bdc0e301ba144c0f2837b076e06849d683f712090ede1bd80dd0a2607949cb93910aa61554ab9923911e226d449081d702561a04115868505060edc3468adb0cc6462a1dbd3c1156e307432f8d012a190dee07180dd0a260794001801506f6090c0aa83e926520684085810d272e4e4426c87b50aae075c46e83b707ee04d456a8c1d08b2494c4fd805f273a0c0462443b7821603742898ad52782574c93d86ff262233d4a8684f509f632da1bdc0dd0a260794001801506f606840d2810b021a0de43da81d711ba000c14689aa87331334340437b81ba144c0f2837b272e4e440c0855716fe595c346915914dd0dee0e380e301ba144c9d68e69099a21bcb798635038730f456a40e381ba144c0f2816500061ebc1e683cb02ce3a5c9dc8ebd0f7e00442b685550aae0554234842107ce284c61e868d0dca47da06ec3b701ba0e640e184bf0006038c2868157121e3ab442b86f52b9e13b403d954b05264ccca48837a81c70edc0e184bf0006114407184652a96070c25f81e5076e1324265839908a2038c4418923000659c41cf8bb688a34ecc2f140e38a4e4ecc0e184bf09920e6406e83b708a2059447481430016483c07191e48a4f070c26593b30c6912aea48829288a34f641e683cb02ce4ee4911801100261554210846511d240a49058fa923f247b406983ed884e32e21dbc1c3051a0eda1edc003176d04e6242822a81bb070c26484bf2766079406e850d0a6e0fb409c8a290aa616542fe83db08a20c4c9d981c30992037425f81e50a1a14dc1f692a9292e2382228c451039a0e6499d44518386132425f813925521d1411541398386037425f850d03ca14dc1cc84cb038a04e4228830d17e111461cc81c503ca070c26480dd0a6e12fc9d9850d02724aa41f69497038e5a641f7c31311c10fb65e583ed0d2a055497d40dd8386132425f81e501ba0fbc2a88ebd079a0f2c0e3815302ae003c2aa84212d710fbe1cc81c3097e132c9d981e507de068475681c71106114431a88fc87df0fbc253c0030de10fbe0e184c9097e0fbc1f9855d13c2070c26484bf07de04bc0f2944510ae000c67b81d688a3132462540dd83ca150437a83990386132425f813912464d2408d8f231a1a343c2ae855f2d72037427692b48733070c09a839903024bd41dbc003099212fc2658bb68733070c09a83990006132426584bf03364bd45db43998006070c085810d136a1ba442b9445052508c67d9867323e1070eb3f81c3021a042c1db818f0dd2000c1cc943b04610ede0e183b7033659fa1dbc1c302564bd41db83990d0204740e6810d28764ecc001829308a21f842ab96d515a626e45bc8f2906aa35d2228c4010731070e0e1839908a20e7c3fe4451a81e070eb54839908020e64a1d8003027e4ef437c93672d66070c4f2935083870e64a1d8003027e4ef437c936708260a4c22893b303ca0de40e18dd1007e4eb4286830324ba31d45bb895d087e2db2228c3992766147c31a44038ac632ba1cccd1d0a1a0e6408f84a708a10ede72b96a88733538420184ab076e143427993b30006574c1c98547073212cc63b899516c631bc0ef835d148d0e665bc8c7d133a32241ae81df0e360e649f1921688070edc1c9850d09e64ecc632860b2ba6100c293460b876e000c4c981df276631b4121891d17d22ec44cd8b608a4f000c636899318ce2acc0ef86892d5e237c50844ab876e0e4c00184ab06322eda255c3b707264ecc61643b78a1a4ecc2558bbf0c1604fc76e8ed705f204746008c03181a30145d383b70a4e191c4058bdb1096090c7718c0a8c1712ac5df93b30c1630b691d8e0f0c6a151c8c8460b82160434001801503ca04ac61688dd177e5abc30544ab89562efe1898bbe979700041f74bbf827e066c97a44ab8a1a2efc5e5811f08a312ac6b784511db92f2e66b83192b4d2efe28693b303ca2f2cad3873104862efc08d805518592f2e28684a7823e000c00a81e51dae30b4085810d0306015446e8bcb094e157c9a04cd799825384ad34ccd862a08d2662c4cb2d5d33060f292bc9973374c02693889963171c676496f92de24ea56bd4090b362b5a657c015052622749b34cab84f20a4a36cc6e12ad21b62648c83f1bdd321673a8a2c98ff097c2964c7ba5463a7263cc5ff052531d60058c73858601aa2ffc5ff2dc9317e97e800a987b) (ReplayFast.packedGroup 6 0x7ec2a08509037e17e436486bd0dca22ec2de849b086d148630f82b5003a375c1b886d50ce21b2435e81fb0a1248ac1498435292259443008b811176505a284c5f507f2222200fc61f003e0adc20ec0132495007e2bf861f03f6007c44c857f249218da04fc22b050e5bd200fc61f003e03ac2bf86c90d7a07ec04f86e50c6e2224337813e813f187c1b8857f03f61dea00fc61f056a007c1b883270afe187c78186d50d921af40fd809f0a120a4c29090ff044a15ac31f85c10cd61072284c57f0daa1b2435e861f03f6226431f87951ce9027e1b8809e803f0dc42bf801f013f0b7c17482e70a11007e1b8857f0d921af430f81fb003e1fec45e8657013e166a3fdc1fb0c3e15fc2b586bd0d92007c1b886d50526226431f8794803f148400f47e782a2029a311ca631a9e21aa0a8c15106e6187c15b954b0c451c2e13982448c4705441b9957f0c3e1b5415b8013003207ec47645098c3e07ec37282f5113232aa0a8c61f0a120adc0a8957f2a9635b22f8c359059514260aa940d0a1215540f29383124251c2284c00528e913fe35c86c5009e0d24227857b29c51066001948c87230364385404f8c3215ec31b80058c5e013c35c86d300de00142ec88c3089d0e36a219583034d0016393804f0d721064369806f0c5e222433a8e010c5a0d2432587eb28962d0c31f8d9d294e503446185a71df21b449d986a702ca17c4a2180050a120e4427f913b071a46e227fca9109fe11bc8a69111057655821c8d1a10722093c8814509adb23054549862305f62ee423c846d2339001600296d9152646dc8cf91af0a1244e2002d1bd23ae4844902914f222e15c400245f180de48f43f344198c5a18bc1128418809f0c6402741e7851e005444c404f8c5e18b4027870703ce137220cc0030d99075692580132a4d013e9d9804f0d7a079c37281d50c5e39cc33a84190a4b000c4d544ab801e005c2dd4419831a57d408685bb0832230a13ad6950955075602786bd0cea09d40f386d503a909d602786bd0c5e18b413a822503ce19d40cb813e84eb013c0c281910d7a1c9c13a86750c7e24241154275809e0dd4316862f0006005404f422584ca149444e41e7809e1af445d866d0cee17c40d5418784ea55ba027c243009d027e44c8292809f0c6404f88e3013e0c64037862d0c5e1c9c0278003021a061c35d8349113a2264366418780de072450f82250455013e04f870728124ecc001810b021a013a04fc09f033250242fe81aa813f553418c809f1df201bc31787270bfa0a4c655821f1126222409f409f863218b40f380d917320a144058285013a027c0f3866d0ff6475427381870645202e3938e27262a5024327818712111fee037862f0e4e19b444483c30d76089495d47e783ca2224752863687730ee4630477587721dd2379c3b90de51efe1dc882c8f470ee441546e58d921af41a4440983ca23d420446cf97124752361c1e52692068233dc04b2a011956b0a88348c5704344044621823a20221c7c197071d137e54e82fb1505067e65f8dfb10ce0db484f4189851e27cc16e85b31e2e537c31583fb080208ac02d860f0caa188422a8189089e137c97b8512831308ac24d8dc70cb610ac0cf81d7031214e428e4655850e19ea310c28f002a27cc16e83fb0456016c146841b13e616cc20083fb1e2e56442158621136a48e41c04621808623b41c0441b851e27cc1fd82dd04561834a6f828d0c1e100405394d7257206440c2842b03ae127c9538378865318342ed828f002a16cc59788c30d822b9c60f86d7051a0a1c19487c30836308ca6e86211dde34c41bb46218b660a3c2108011002e1f8425e82dd0455106e59786d70b66106c3108655086e071c934957288370a3c00a85b30bb61b0436b8c1f165e0ca4143828d15ce106c3d18a81086e071c0df926917362e743df85908653230c5738529282e119c19484ed083518ae2bd8ed08bfb149c397828f002a18b431788990c21149e14780150a4e18ac2fe862d0bb21a5635c8af88c8f227c2f2461b8c36113a315c5270bfa182e397866f113e19dc2bd828f002a18b444c8b248bfb22fc293c5272a9915461878a2c8a4f0a1c397828f04521bc478444fb87ee4faa27ac25d19cd102e478810d11b9100e121863487d31b442f143e78da6533a1e4c0030ff50dee0cb8748866b1f9cb1c42e5851e535c6aa80a683871bfc19a82f2833f0bb4172822a822f1a2c5f040d18bc62ccc33e4095955a2dda02bc5111731009e02b822117c9000606e800306f6000401387af07963a5c9dc85550aae02543679687251248aa04ac1e52ce2067c9c283e716fe07945cc8116804f00041bd80dd0006009c085810d2722560c0cd81ff009f005443889ab1e1a237492e858716fd009e00081e5004e133426183f7012a59c40cf89052de6238c17c81e5270a12bc27980dd0006005418995ff009e43dc2a794330d1e2b544ba8b7e812b12bc00084f306f603740f2834306ea1b541b995ff009e0254a68934f16e902560be8c730129013e15880d1056500360068462804f0dec00080031cd24c2c76b8d6d023a046c36b86c30d9e009c2ab83ff144a147c5d194992b5e08e2013c37b261635b400087e100220dcc0f293bd1dae047461486cf0d861b5c36a8375023639a4441813f000600541ff8a25117a4b4c31588510b0e)))) (q (q (ReplayFast.packedGroup 6 0x27426b86f12a96513c0ad93b1266623ac25d89aa813b055c06c80db013a184c69893b509d502a601f95e3014e02a4abc8dbb01b2036c03b84ef02b6189430943f3953606445e8416787ee1a441f987f702ce4ee490746958592002a348c3f7092a1ea2346c03704ba0b24a6a4623810a1a7c18145f7a06a3ebc88d857707b10fce1fb87f727b20f2c1e681670aa6003c1f984950bee190481545f7a04e3e9c29dc25f0011025eb6783ff08025abcb0c85f725be0a4c31180971a9614ec39585e28c47178c39586d10a75025e2fb8107086a00540e887311e1e025c9f488bd0b6a5b022fbd399285d0fa62f183e90dae07422a4c033221912f6346869115bd122682882532149115e436886a850b1224aa440c3aa52374a05ec2851f7e030c8349443018602f483442859e7e41cc06980c320d2190483a857d045615cc22b912320d60f64142904d050e1834307968127d9115e30282858ae6030c834864120ea15f41ec87432099030e22b828501861814311907520e617dc7df8d2f1baa1f543d38695209a093c8338d2107ce152222bc62320ea3ffc2fb80c320e63cfc7df8d2f1baa54ec83586050faa1e9c34a904d049e419c22b805b1a42537425e82930d8a15262a48c748d8b0e946f48b370cda0c2a25ec1f70bee3efc3119075051612f41c086d30015115e6ea87d50f4e41cc79f90432aaa115c70d46959e7e51fc3f782651c36410a311c0c30c1241ca061c5f71f7e0ef431180c320e5188e2fb8fbf0c4641343f790432a2641ca311cd2f04a6093c83a906720e637543eb88330a8a19746f4800a8bef41cc79f85712d11030e83a90690c1215bc6ea87df0fb21e1c41f80c3209a3cfc31185f68caf1b141a4463389863462067c003002a154c2ae89b6817b41d479f90730c1219047df803f019e41ac11595db00b602f483685a90b5a3c4c826825d1cb626e44539067097a5372067c45b2246094c0678e5b2099188e2ba88490fae20cc01d90730456182440d8a630a8a15542b186a70cba18ca2fbd06913f23484129904d2726048463a41798c1e0ca2090c327089a01e46f085630e160adc7818b990026048446481788b5b16b412989f08b7b1b9488c459b826a153a243c1df10c10ece053931d07020da480980a7263a0e041b48f2f201e402c30285bd200a16241d985450b3e19742b785f720210ece0268831106e1cfc3ac83b3296a4024243859a8bef537ca3545bd850e18d440a94dd2a99166e46980392826404a2cac66f0dca18b4317889c872308747c040bd807e01ec02d859903ee36ec0528391118e036c05e82851a51002606985771c82218c3c280091d9d0bbe93e83f50b2a0bba027d409009e4b5a2b5c6bb0d8e0d22092c221024912f654d81212695123696295c4873b0e7451f848d0ad628642cd84bd14760a3c4948a01100628e21cec56b1432166c25e8a3b144e104c505839d096628e21cec4bd147616f42cd8721000624a40ef839d0f96289c264880f1d0a4f322dec5bd0ad628622dec59b060228022cdc59b091a0a3452183190bee16f451b8a190b36290c44b92eb13ce17e452283612d9117e646285d90bb6157c34a94108bef16f451b8a430632290c25788150e5e4c54513890d013d16f61478929087a166e52194e1147d15ae2cd856b147d166e146848d891a29022b5d437144d142614a87c0897b289c26184bd07fd137e18b8ede897b000c49484bd147e0f7c21e8a36897b12fcb5784bd2caa289a25ec00313fd12360018441125111f67c496bb195212c465a447b88f63e4c7c8847d1f4911ee7a18f4708de3d1223ac43510aa02142ac9327065a128a09cc2870271107631f89032dea08aa1fccf3904ba3cba1e8d18f17ba3c4a14bcbb116c22fa414b806a861f00b4afd42e388ea002a10ec2c70015085610e8716814304b40998711002a1d2405080531141009e029802683f7061c3a3801d0e162d920b6c0ed28e103de92690b08047270c0b64007800e008c20080070c3e15fc07b841d056903de30f86370c9e0c3c26e402381ee03e407b862f0daa1af4369861f056a004c1e88dd70d92006400392a51c62360c25e8371064e19c491f8005000614ec3f3802308f62acc4fd848d1aca264c8128a2a80474f0401140f7800e1b5436486d30c3e07ec07b8dd70ce20dcc1b882e30f2a000c3f382150ad50b8e30f863701ee1b54952923f0afe11ec62540f781ee1b9417182e9045508569e083272abe4e0c1d18b9881ef1b4c00187e702a203dc003861f0daa0854abf82b701de316c1bb42158e0e0c9c1b882151956379210ac5f5054e5a6c9e08ac081ef196437280071aba49c492c86d50c3e03dc23493a508521af4364892d002e567a003c003000d010e4da8042800f054400382152afe1d341bb421586e21b4c00386c90c3e085407c82f92bce130c11580472da6088451242158da61b543f380070d920c9c9ed830d183a2b549448f0c800f1b4c00180068047279c54e8ac714de2b0c26f8214800f187c28486c90d7a07ec01188891176154c1fc83bf000e26aa011c61f0fce1b5415a801f0032375c1b883270ce248fc36486bd02a21a9c2cd86050bee008cb7a862f0ad60a6422c8a8b0c45166e36a85090d924f6c4d5456b8cc6279c54e8ac714de0854561452189362e8a284c5211bae0dc436a86c90d7a) (q (ReplayFast.packedGroup 6 0x8a422d41f7850604a4a6e82291df21cb40fb83710dae1b0459783a3080e5bd40078b8f0902178423596910cb6125c7514481965e1b0436b88c10c924df20fbc2292c5904a6114872d0442088c11b81f70aaa158c2d8942502520fd422d8481008e1b72240c229044608841fa845b074657fc177d58307f507de4fa81f70d8258b20fbc1f70e5a0d2473a82e90afa0bbc1fd845b940a1d2a226c6b90cad069e0d38f490739109e22685e3151e560409a8426889b178c307860d026a000c00a967f02622a3c086810b1f9a22fc226839f030202ec1bc88ff11ba0c345038eef18b213645c5444d826a178c54784279f9a22fc146822929123e3c8d391dd078243221f9c39f1b9908de36b806f019e04cc11b86d72c5a000c36587430bc20a4cb69889f0bf64d8c0e38755124508de36b962d0006176cb6b41338c1a4102010c6d1046e0084001842680431b44099868100421b5c4fe42378da204cc34082e300421b5c1f981d10802510cac1823687e74ecc6608c70826713cc257813327663be485d800300421b5c36884cd03a104ce368813311f24002153c003245504ce01086d70d961b44099967d054e1b4436581332cfa000c9d980210dae1b440e8922a8267008409983f32766000c266922a87e704cc00184cd263904ce01086d70da204cc153c00303a24c72099c6d70da227f41f9402180423be49d985d90bb61b5c03786bf089e590c6ed860d0da217e436584f3277e2c9a010c44d054e17642ed86d700de1afc22796431bb61b442fc86cb004204ca1eec52107f504ce306813305c6025c9df8702826718341ee958324a24bdc09681330a2a0fec55f96b10fda11540eb43dd817a0e740b5917080430a9c2ec85db0dae01bc35f844f2c86376c30685f90d9600841ee83fa889b0a3c368844d08b61b4480085d90bb61b5c03786bf089e590c365860d0a1e2fd477c93b3095e1b4414784f300ae54bc9c98d2b1925116e15385d90bb61b5c03786bf089e590c36885f9051e0b8c04b90012a5e4e4c381444d814e4002153c5d90bb61b5c03786bf089e590c2fc844d054e0b8a226c5d90bb61b5c03786bf089e590c36885f9051e0fcc213c0a7263a40021f9d3b3099d0f4653594af14410e8631a800a86a31bdc37f87070f9a1d1a171c2e31ef10cd6a70874a85c74634171918f0c120cd458890bf0c823fec1a891830b5216b478990eb04ba01e41389169048a0c9c152917f1e3636f21a8c90b0baa5144aa3433585c6463c19a9183080217543208ffa866b0b8c8c785a90006100430483d10b5a00fc72d90ea85c72c4485f82e31ff6034c19a83ff06a2578487543518b3241bc6ce85b500b609c442d94dd24620bbc96885e0866b0b8c7fd80d300522c4485f8573066a43ac48589b90006460c49e83ed259645fc5288eb4866b0f647fd42e3962242fc3f790eb05c64a0c19a9169049e551a19acb11217e41bc2b982e3250645d401687ef21d607dc6e487d50fbe1f5c39f925b0eb620cc412917f255259e421294f9230616cc21485e52c862cba171d443080108262b3950322e507ae4f485de839f30740cb90ee834731fc296825120a503d690c90371f6224e48f740db8c0a488c4fd925308b201342c48573265d03660839619086102a633c83a0813b03d4a5840958562474c15a4057807e492c02b405d86920cac3a34057841202749ec803f02ce489ca2185550ab64ad447c8057032e025402e80a9026a48ba054c19702fe571c09a8755112202849dd405d871e132402e4095a706120202ec4f7032e3b9402e828f0cd221da02ed41d1dc22b5202bc8f9013a489c2ab8209007e025402b8469003a006495d80a480af02749138555256a4f6410488f9012a3494b7994430dc24d0c2ad8557007e059c02b80db0346231c02e881b0152059c1049443244e15b42ab809d0aaa23e404a80570a62002c5b792fd0056036206dc6e101b607ac72d80a989ee3b9456a40579a4a4d0c2a781e500ad025647c809d244e155495a8557288608249ec803f02ce06140c883f3039a184cb798095015248741f981cd032208748ca8427073e073c56a94450a82000c37c9366839f094c88f40a9830a06441f981cd0c264ad40e780a918be0b8c1a88427066a47ea213c1cd032211346e88d1086a30b8c90643358b5a4452054d2b514e6326c645833509a6109c05491ea866b2b0c129910e839f073c907884f2405073e171920e812b489c2aa92b528862dbc62f81cf06a20b8c9d99445012a483a0e7c02d007e31ec3be877f0e7e20cc19a8a6f04a629cc0e78df522150cd68fe91ef1b7a4862104c09d27b208242648514841302749138555256a510c01f924b02ce067410485131cca07fc2188524841306740cc809d244e15542b69443007e492c0b38531001600dc06cd2b501b2480c8e78fb9243e47d416483351b79036606c845b240247cc12e82c9084e08243be873f24b6210478e881b21b9116e30484eb0a1a18948f4825d08b518962d4825d059253fa286cfa3084e3e7a275c60908861fcc3fa873f107a14346e984eb1f4514368f484eb84ba37ba06cd1b5239a46b47c784270c121f946de40a99f36479c2d69108813b000c04e803f0152073437340a989ae027447c9395156a1434a2193d92de638ec47589aa813b4f64054803f02ce489ca2185570ab6) (ReplayFast.packedGroup 6 0x80426a9339003e0e7407a94af02c213a4aba84f302ee4e2ca2a876e803f4d240e381812daa2dfc9178a6e801b027c1cc88eb0456130c144828702ce1814168828f001a079406d8767003e1ca448440db80824e5c4da810b0aaa155c46e8ab928da00049c5401f83ca08ac261892326761b0c24292a10232144c2a9855d0abe1f847f0946c801b027c1cc88eb09860a24146828702ce1814168828f002600342bf939103aa492c49180112542036c69686350e521b7c3ca801f0b21036e669841f0ac614f2006c39909860a241468167013e00349f880f501b6153428e92f306aa0df426940dba7e21ca49448cd300fe26d406d8ad481eb0a240b38605013e14543bc80f50bee08c412989fb2c1224e47f5400d873208ac26184af05120a341438167051e027c770800d292a34b43bc839d15aa4e749c5903926e2577a006c8eb1ce6119c00693cb279e1ca4b0684112dea005c2c8439982ce0ffca9f4289850e0a241154347a58a4eda144d43b03e21ebc14483ca86770a3c3d7968712464a820b3c167051e0d1c09f833b0f5d0d1e0b396ae86770cec143822b07fe537404f8e73027e574c74693ca8677004c91589ab07fe0f7c23e801328ee0b8ca0e82fd06020cec9568f0126fd0cee4b68bbb08822ef215bc283044d004e15b84cd00250ade15b9391027d0ade1cc8013856e3a5c19d80570f5e488c0b383cb079a15b400996a10b4a12bc32e8c5118962d749c9839106860d1c31f8a2d17264cc462e43478e4e1ccc62b938f17f90cee26582b79d2e1a0204fc2b7098e183c2be860505a20cec2fc85e5284a16c43f0800f013d0cee15b84c70c1e15f419d866f0c16191a19dc2b7098e149c31c86050c1e18342be95830fc2488c0088013050e08a42a887990a9e29bc1278c0f091d0ade31c84c7051e4ee4307857d051a0a1c19d95830fc2489c00887990c6e0adc2f28a5b14ae0d542a7891712b90ade14782870afa1f840088799244e560c11482f9051a1814168860f0c1a17645fd8347056e1a4c29486dd0a9e13cca1d8b26868f0b442f042b780262b1415b854f169a2d041a396ee8c6f131c203c57d0c1e183437d86368677131c307860d06761bec31a938d0d72101c115433b898e0a1c1468639051e183c306857d0b86560c3f092272726003c008895d14de2d345828b6f0f3208ac05882e103be034ca3d8b411ed6284c46c86ff2dea0ba419d4639898e05e60bc857d0f8a18141688649203a113c3f080130c7208aa0bcc4c7051a181416893b90c9215f480e844f02f2183c30685d90dae1b4c57388c32b061f84913800f00262e7432b88bd10a20fd232bc22b05f235f41a1828f1dc20ffc2578ac50992017c9ce938b0e420e5c50980010f9e577c3bc882303c614d2324c57d203a113c307860d051a0a1c3248c1f296519262cb857d203a1f143f0800f044e0ba46e646398f4a0fca263c57d272e131c001857d08d63b2409f8313277a32ba319d2cf0b19131e2f180030afa18cc31c84c7079518e62be8015020e059c2359089135518ce2be83cb000615f4a71863316662cbc0e84633820e15f4001801502ce11ac84486392a1208ac09496d30c6518e600180150afa542418d810702ce11ac84494e31d920c4c6578903037e0efc4d583e926e9189603c959a87f30fe412f825b1f1917ee00e80791221178634c8e7514b1177e6488780808b0b1c16280448b6b28f44bd458995ba11042c445ada6c6194c6b545898b122eb45ac82fd188916265eb8ace8acf0e6c9cf8a3484a340dc128911c8ab71bfc7368bff05e514b66dc91e489bb00542fc86cc893f154c2af864b09b910a636c8380883715fc30f81e685cb10f4538429193d246520cfc2911b3e371446b84290c1e0ca420d819f0852183c1948f17051e029c20d82e51d5e3c8c59f42e588520a3c053860f0652552c172841b0c1a149ca6b8291093e113c2719418893f1bfc4598d308853235c29683fb0b66178429696cf08d6178c6e292b9052210ac2148b2f0006029c0c888e7167e0dd424f963e8a5b235c6e28d9f052214b40cfc19f189514b62f186c108d6542495c94d7052214b42ad842d0ace07140de861309d9159e95c842d167e23e22adc2752d2a0dd4053452da5723abc7918429167e2cbcabc954082f316cc2f281790bc1148609f941b1efe09743038f6e89830fc426083f489d748ac770968689b30ed4b28894088bf1c6c22f9216849f58ac127825b1fd9134e8e391c5235236ac80644aba7e22dfa037c06f269a01e40bf818b1712009469b827301cd120628e900c88b700e416395ca86d7528415cc25d2429046e0f783ab00de046c1b586f92a1e4bd400182b9115d0dae00886a08237046c22d928a85733b0c3a5411b89560dac0f783ab0dea543c97a962d00060a0c09f92e3260e0504956811b14d2120419f82b9014e0b8c89c82bd1fd229b2240d34d04561a143dd8480895707bc95e92f5058231c21b5d50f25ea58b4001836b2a1e4bd400183b486d712ac4938441145e0dac64144ab990e0dac518448193860ed222dc28303de0eac95682c12c5a18d4085950f25ea000c95f84ab18e20b8c8e1845b246601ac4e382bb12b611045b4445b94d20ad2145c61f000e18e20fbc80f0ee904a614582830252164c4fa4129850608a409481f70afa5b1422d41f783ee))) (q (ReplayFast.packedGroup 6 0x41c085810d01ba07940018015111a237402f410796f20154061812d018e08ac04d80470c6a48bc47088eb004e17848e7402783ca009c21d40c380aa079495e83ff020d026e115820b00aa011c31a80dd03ca000c04d80c3039e574c0a092bd05c6044438187db04760bdc0f0827d19c2309c5e393a10c8a06e213ec4b5185e09f45e642f798562f2466e81df04fb3b2ca4e423ba3023e048cc856f005a013499880650966114210cc0dd03ca000c6348b8d19da30ac4e095f32c01073e11580a101360154023863523023e048cc9001009a00a4032875b107237d20e5c00313020496ab18f808187026c11580470c6a037400180c3024a30c44c68c43096e0b8c7c080a12ac50496061804701ba07940018125173e320c67789d72be6398a092c0c3008e03740f28125095e12dc95e86b6824b011c04d80cf00060c12067c05505c604b411580470216043406e81e50006005446e89b5101214440ab82212542033c6788978819f350c5b985ea8187011c65e409b845601540238635021a03740018015013648ec11080a1114210ec310806900fe033c0bf8125018505fe5cf8c430602342a092c0cf00060054085810d013608ac110862111ba011c09289dd19b1049600180470456026c91d84af002a042c08682210c42237406780dd0bee04cc09288a100fe01a408e863501f607940b28301181a263412f95f303c205fc6d184f3149e27dca244133970e10f44b34125972233cc1808c30819f000c00a822b01360884450810d0c4201fc08588dd00d248ec21d80a1095e0154023863501f603740b280cf024a17dc099825f02fe072c4e785c68397078c0f0898a82ff170c0bf413380060054085810d0442188446e88a100d210ec10d8133095e000c12f80fb080a2a8449d8501136104ce05084af0b8603ec0b2830103c604cc5be8501269e368c10c817f94c214ba099c1e3060212bc10580fb000610f4071894d0a023a849ad8da3103a00d43cd84c711a9049600180150216043404d822b0442188446e821b0416011c06e81e52b7e04945bc8b6717062d5c58491552be617bc9778383172a1e6c3cf86430f8e1bcc35493b6824b037400195bf008e0154115820b013648ec10d80a1044210ec00a88a100d2042c086862111ba01fc0678635024a33446208b2b25de0d7438d8346824b0c0461080d30a19038e4b089c506022602067c6350187223c80f903d1e76408c3a780c28137015402380fb01ba0794001854712aa2ea456e95f303c217dc04d80870a02368c1de83fa810f277c62382fb06022f6202ac1e500aa57cc092822a80ab01541158087025a0b8c06e847c80ab041c071812d0266033c04382f726c64eec1fa865300aa5b52043c10b021a000c00a805b010e4dea099c0e3025a08ac10a94dc81c7011c08681e500060054ae988af175204cc11580dd26f6537421a807b082e038a099c401020f03742678c712ba6041a092d2a9023e042c0868003002a016cb3c808791ba18aa023c003002a021c08e822b044218ac00180150216043446e86e903ca021c91d81252be6033c9bd827d05265034394813302fe0d7c023417f821619549e58747159207fa092c10b021a03740018015070e133c11088c70876102ca06823a810f021c0bf822b01ba133c096821529ba072c0e381830302055c0279419293e04920e5d4dd025a07940018015136a23bc34288a10aa615742af807f095a512c9a0417f810e03740f292bd18e2041e2a382e2810f072c25780dd03ca57cc04d822b092a12bc0f295f301ba000c56d82931372073c97181e5021a16ec27f817f020e021a0e5c1e501ba000c232812d0456028410a829329ba072c2ed939707f5072e149872902ee4a2444581cb0c36066c1db461b96fe2b520e5c1cb0d0a060430d42158006005410a461b83960a4c34287290306509a232c22b092a0b8c2328662892b0a1cb75446583ca0504971810d00060a4c4dc8465032e43e4a6d817e88cb000c00a93c10f6a041e083840085ef042c0868003002a237417b8808818f000c00a80c70e2d092e001824a824b07940018015021a054c45788c702ae05540c0810b01ba18a42328125098a12542758cb3086e50142a389d122e105fe001817f032e26d434081d08c171f0c81045fb895e04fa2fbc725270117861a187cd153116961ad835913cd164612e95ea86bf155c1af40a1800602822b6c1cd13d5132e37f84ca8aa309c454a40839672020a091c651024514f600885fa82ef0dcc0bb452980fa1c2a187c03b061d149e2bf866a80c306ec465401b838e018200cc0190035033e18680ce830b061456c44e9809621ca26dc191187503a607485e289af14a477a44d586862fb2269c9e922f9132e37b879c898f096458340f181e21a6a1e6c761206502ee09880ba80c306ec0304351812a0d44646433b8c1e1834384846906762e721e5ca2d05d20172175c2eb03ad0e6630c861a86bf158c30f8fe68677136c24b844e85a30e7c144c9e9200108c6ab8895c83ab426c304909880c7018c2414177a8f20a3c0a88af082cf35ac3dc40f5813e0b7206dc35f011a098a006c28f001a015c26b828902ce007e1ff84ea801b00340b38289067500361cc84af05120a341438167051e027c1de84c311d600340a281bb038a071c9a492a101f64e449cb85550aae) (q (ReplayFast.packedGroup 6 0x596c19e4055803e009c09583190216043437084e7083208a4a1984091221007e06e8027026a0c4c0cd8003002a042c08680bb11ba06040f2801f008e04ac0fc86e9061a4e44ac187e10aae596c02a829311d6373202ac3b70831011e20081ae803f009c0cd810b021a02ec3748047084e007c03f8003002a2374189830d07de1f0c475927b07e6158c3388422808f000c00a80270176007c03f88a10216043446e86e90302066c09a81e50832111c43883b7024e549c37e401f804e04d406e8003003d009e013828300aa009c023811b2ba65bb2023c05503ca011cae9822b005253742a99588808f009c1b7819b00aa522c023863502160794ae992bd0456517401494dd0abe0ff434e829680ab08ac02a8065004e07941d586f7025a522c0238635051a037400180a129ba021c31d8ad32466222cb6e8b7f0f760744342809d2831021e02a802700ca0284096948b008e18d414680dd03ca000c2af856314961a141008b7f03060504b6e406583ca009c1d586f729160a34085810d01ba000c00a93bb191a4f2c050843b0c42441446e8d6b14961c0202ac12d004e0dbc02a80650b5a0bd2032c05500060054085810d03ca223446e8027025a0dbc4458181032e066ca4580470c6a0a3406e88ef114201fc1d28b4f14be51944b28217052101560138003002a042c08681e5111a237414680dd0e9657cc08681e5111a009c1b781810336522c001801504560e9434288ef064624244508b9b25f601fc0ad4047804e0a34085810d01ba079400180150582011c266888d11ba1d2a023c02701f20b0414181e5093e0192013c027008e015450e81e500064af44dc80dd050e021c9c88400810f21544d34047810e009c02380031c1649241494087804e011c50e80030136081c00a8ba5299d01960c086850455011e0968003004e026c023824301ba07941aa80f906f2222ca2e93fb1ab208ac45f86850142060c0ab8b7f097a44ea023c0270006011c0328087099a2dac04dc0050cfa137432a408780ca011c013824303ca287424f957f000a4ddc59d820700522c2c5a48a7b06aa0de4123822f215e438416790e480cb011c01380dd0006015450e8005173e259c22082871741015609682150455011e0138047099a19745728055004e011c26284cd0d4e090c08580dd00060054397874726ee01942a9855d1ab23582032c54b136501560138047099a197406e8ae50bea26ca023c0470d4e009c1218003143a081c02a83551c161c64043868b167a255c03284410d6a2d1c2e19248810f382c38c80150d6201944ac844116b22e94924406590be1f440f1839a80ab0374b7840478d4e03745ab871b004e090c5a2868b0696000c4b193b70f922114b7886b080534c1c34240278216043406e81e50006005402380550456082c04d80c3095e04b4063810722aa009c014806516ce258c5ab8b092be62e54321885315ba088431088c7114210ec46e807f170602e434386890d162e5c5a28eef055651b2032c4af04160374001806516a22564b688b010a024d6c05881b70eee20741a186870dda1a24345879b16aa2cf413781572851019625780dd00ca5bc46a1406583c612bc105810b021a000c00a82ff00ca071c46e80531aee021c07185011d4206dc3bb8957068650c2043c087087a2df2043c1e30a023a849ad81b70eee20741a186870dda1e6c3e6861515fd019609684af021a03740f28003002a26d4404851102ae088459684f70f4100a601380dd008e030c09684af0456042c0868003002a2e7c5ad813311ba033c4048221010d009e06e8047020e0154061812d018e08ac05084af0136082c31a810b021a07940018015037257cc0138117005226340928baf0442188446e8c248053000c06e8047018612bc11580a1020e0794105809b00aa04b406381b92be6009c08b8635060246047c091992002013401480650ea21cfc07e94b4822f310c4eb817f10a633f2013c1e500060374023822b0416026c06184af0142015409680c7020e06e4af98635004e045c18083211ce2466c0ef8a0924da251208bc0c3095e086406e8047020e455402a812d018e026c115820b021604340018015162a30cc32181170442188446388a10876237403f8c210bde057c42c9665187258eca30946d08ce158c2ab8fe682bf2c541c487a307721a245f18c391dde48c494841178c862b745d5929b1dc5009e08381e500060374023822b0416026c06184af0142015409680c7037257cc8aa81cf0396140401389830c86045c4b4895525364f0a08bc003129e0e24085810d002a088431088c7114210ec46e807f12fe17bc08b86ad108a1efa08bc6870d121a2c4c2823b12ed009e00180dd008e08ac04d80c3095e015409680c7020e073c0e5850122aa18d4085810d01f600540f0858f036e1ddc41083430dd61a1c402884d0cca120c15d844900d6009c04a83510f9a1884450811700fe057a0e5c0dd008e030c11580a10c6a042c0868003002a072c5d482210c422374386423ba8da48c477741b98c6a09f40dc823b039e300213ecc0d133e0c04092423b837214040e7897b1626163c0f0881d0eee1e6c3768614839f078c19041b9980e4a544cc4107818612bc02380dd16f2041c6358c0b190232241ae938e820f01541778106828304340f2922f143e4ca4b4641078186) (ReplayFast.packedGroup 6 0x3a60e7857b0bc60774ab580030afa0c4c9d9872b0aae0c640f8830d27b65aa425f813501d2118c0f0859b04f6498a0f0c0a7024e38445b741dd8bc61b5ca1141cf8006178c9d987432a1211ac0ee822903c2278c1898293195e09940e381cf041a57ba0f0d3b9012f132404b41dd8bc611ac3a1872b0dae5a9442b8541037e32ba0e7c0a7263a283a0dcd3e7125e0ce20abc6a70741047e00f88e281eb1c9c783409996de000c4d18ac3189606e464f81dd193a4e2c0f085f5051a30441ac872526e61f3c4118099023e14d427981f902ae03d4650887111d6328c0b78635050e4ec40e795cd0f8632640af83df018507e604c81dd193a06e464f828d18222b0c1ac93730f961ec4625800d03ca007cb0e822b2be657fc1058c9917722ea4960411f8132077408f4099958606e464f800303ba0a346088359193a029c04c81f926da0e0424041f99896077464e81b9193e000c9c585f5051a3044561835926e61f3c3b8839d1346530c64d89070e520a1c4388697013e03d42ed85d91cea5b120eec1b9193e50ec62541b98006268c5618c4b0c0a4f240dc839d014e0d940ee92f70e56395c1c0891683bb50dc62541b98006181406e93c88187030c1ff411f895e06e4257847d023e05d20edc319098a38020abc0f527924bac9c54087803e39a203ec07d010a10e202ac32b06f1011e0ab808701ba0c64023860f0c1a07e410a84cf03f2183404381e5042e118414392d10c1e08a40ab81db01ba0c34023828d0006090443c81dd056628b40a7954b00a9085e023808702ae183c30681f9042a08a40ed80dd03ca0c6418680030996113c267824129be07741598a2d0656552c9c2421583ca4ef40ba8edd2d3210dc51484a3162e154c78b8895203a4d0a0fcc08701ba06ba0abc08701ba07940e281c702ae3024b4c81ae83bb002c18c830d051a0be4001806b05862de45a5895b16622dac5b3848716c1076e043831909fe0e64a354087810e4ee400180a70bb2176c18c828d0c0a00541a7931d045218340ee8b2f2c862eda043c60f0632021c30689bc810f0a3411486050006029c1b18381010d04ae60f8380808f076c2ed83cf026a04c4001801f02562924146925104520d3c001931d0e525abc30280150c1a077436b83770d820ca49d289ad08c2011a0eecd5f1e5e403c8018fd30af257920edc1350006007c14683b283971cdc94441078e66041a0dcc01f11a106de06e80a6831f329c4d284411949060e16890128303007c9a6417f8aaa158c2d9908882eb007c76b415f84be2c820adc2451cba53720a0c5772c2504f62618466821f03ac00f810e81832b8409e8af529c22bec0608ae9096603744f38003128e05040538abb09924bdc72b9032827b000c2988f0c81832b8409e8af51cbe0304a708afa81832aa4001894701ba279c0ec815315fa03042838ddd0f96117c3d58aef02b629e41c08101060214241654153897e5ab209ecae102be279c281813d1552054c0ba8afb060229e20bac0f915120bec53c413d82ea04f40bf81ab15f505fe09e8a790a06000c4a381e10c2e207c3b692f9152e0dc450141758c7a19643268a8915f6185c25b8821109a29e417e871e82bf000c298813d09b2106209ecafd027a1404570413d95c22bf409e815f13ce05d40c08afb096e05fa0c0c531023e000c1dd894082ff130c17c81dd104e1f446ee92bf1551057e4f38afd15c205d40af8aa909be2bec25b94e914f105d60018531076904f6001894703c204f417c815315520c5c1848afb15122184570413d83ca007c0018531023e04f426183b482bf14140a9415b93ce2bf4554871b03b62a5c46d8a7882a7350c0a98ae909622b820a9cd4302a62bec25b8ae082a714c43268abb00064acc4a04141811a2b2a093c231073904961d18292822f03641fd410da4f22b0a085c4752921041e461868281fb009c0d1847f0531018e225806281c7007ca16406380c605d2067c0790ab1031e00181bb038a29249a440a580060292061c05707f502ee00f851e8173007c36140a180064e7204ec5732bc9026e06e8c16812b007c9d64087a026245c8648f8f0a924732032d1a3218213a47c14055803e07940d086d706f2090c6f482f901ba000c11480552dc21d2a02ac01f03ca06849dc8e371f8613cc06e86050c1a183c02a92a509ae12bc5f790d32a6e57941e34055803e07940d086d706f203747778512804f0944129825f1fd5007e085810d01ba000c01382f9063204d4186812b0626007c02a84f32982063c3748065012a021ca5e83d305ba38dc6af809b05c2093c1148293091e1814af2409ba0ba5914958406582160434013812b00aa063c37481e511ea0a840324087804e0c4c085810d025601540c786e900060a4c00a88dd2982007c06e88eb00ca186a02ac01f004e0c4c095831901ba079400183e3265248dc0d2815302ae026c10a8287013a015431a8255010d027676985e30e1e0a0204dc1e5003e000c013812b07c606940ab8153246e4ca418981350632037404d838d19aa0b7404e8ff3010d027606e84192d32011a04dc01f03ca000c013812b07c60a740d2815726520c4c09a83190216037404d8b7f010e013c39485ed09522b12043c3550c6a021a04dc3ef004d021e25e91c880cb007c013812b061a04d4085810d03ca1024445856302aa))))) (q (q (q (ReplayFast.packedGroup 6 0x3aa20c3c02f051e1f0c0c38247048a083c308855d002e0fc439a84ea87430a345fe4399826a5aba1c6c72f198a06e21c4c02f1ce50e1e114919a8707240405e437d81ba56021b4d47906e60544370425b84ba096c80c435f893629fa166d2e51175092680586412381074600f93448303000ca3b400983020abc00491cb000609220c0c0090302472a004c1d11f16000c004803f059a396c92742cd83a23e2c004803f0006396c2bb8f8b005a08143c0883f0f0a1d643be800903a243f492d8f8b0baa46c4a7c928d087e019a004d00f0b220022157c02f23960abc0e8c1d123450abe01791cb1f160a1c15785a90b5646c43e190fc855f000c01791cb0c0a3c4c92789e506d509260f091cc83a334bc1248d20809f00bc0238003014e0784027867d03a10926051924e8427472c2bb900f042643f41ec8f8a8427472c807836b042643142bb8f8b01a65132109d1cb0aee403c0198e0506d63c7c48591b08303403c04f91a30af25a247c5416d80060602051c59103ba164401c8ad1058e006c8b691cd0c3e028c71a88c881470b1c8b691cd01464e0c5a994328147532403c85c302da0e9c05193a304920a4c33a82ae814705b40ee80390aee099413890c5059a528c0c991a3014656dc7c5878d04250b360b68079059a468cacd857f02a24ffa166d1c508fe2c343ea87a7042656dc0f280a284273e2c166821280df00f4037435188fe16721a5c02f10e10d1e4238308826704cc5cf4341805e520a19ec96f1292250c47b95570f961f3c42688232baa49bc543433b9fea097c8ad431b8636091a19ccfc704be42a219ac327225e0c9c0fd4329800e18d2190c02f24910c6e208837c855f21c472841c3805e23aa0dcc02f251206ba0c4c02f251105fe00a84ef27623b620bcc6190df61b941d2837882c300bc2f1414d933a256c4cc899f13260d740f184b70a024c9202ac003131d00be0178055013e0fea017c14d0c1e5aa40a6828d0e6a0a3c00a93db01ba0e2c34780a7005e18340bc850b29be0da40b0837d202505e60a6873527b6037428d86bf008e00842ec85db051e0054a70828d0c1a39d42a3402f805e05e4a52402f829a1cd49ed805527e20a3c06e80a7013e0e2c14686050a160da41c0802f2009058639a93a502c24a9c9e88539092e184c19d88ff055d00be9f395ef201e3cbc801802f195905e602a85f50a563b820a6c14d00aa06bc2fa8437039a011c06c414d851e005402a814d29be13ac78b87eb014e4c7428e854d2071053602a81af0bea0a3c275852b008e1ca4115805529220a3c00a817f0bea176c34b8e75137d04ae2af82230c7501ce05880b3163101561948073008e05e402a8f1707ee08ac02d959080e701540239679045501c6261937a80ab011c115817902564aa424d8329008e0a1c307828d00e2113c96894dd0afa15ec02a80730b323c8c14793930ada070c0f280a706c6049c80940738b323c8c2fa8425051e156c1f1814d003e0d8c98e9003200e01cc7f1414d8b324aa424d85f51d5e020c4da412b8c1e011c0bc828d07c20ca4257828f002a0a1c968812b063615ec0c480a728760e042a6851d21f6561c0a64189808e0624b4c81cd01b106262fa832929be04ac37f86a5051e00541f0831b0af6011c0bc83f7031210ac0dc89b5272506e62d886ff051a0ca4023832106aa4a9c95a811e8257011c0bc83f704560a1ca6e85f525a20a3419494df06920ba4095857b066a06240dc922f06aa0c8219ad699038e0d046e6943906aa3734190cd21234d04ae023817904560a1ca6e85f506920ba496883290bca16ccb4c81c706820bb4486841d051a18c4095943b01b21472095c179065217942d99699038e537c1f0890d0bea0a3c00a8047119e0c8406c812b1caa13e48e44329808e0cd42fa822b1c720ca219ac047045605e42ed8dc70ffe113a0bcc1790657027c200417986020a1c0bc96792ce60a94968964e82f30a1c0bc804704564aa4195967282f305e4200432b8942011cb3c85f5165e0a34660838080ab59e42fa828d050e0d2402a82a486530a1ca6e40718b32011c306860f050e01c2190c1f327de06fcb4c42398f164dea094c293025208e218bc047027d0c1658792ef17890c06023822a8547011c1808c7505460c141f3845a86034e44180430988b60c1616282c901790a8e1478015008e183430783010df6101c2fc82a28603560c63a42ff80060cd217ec31900250bde1b1815506a908f611e855885eb11a409d42ef8976226a16ec07905a3000c9e342cf8ade497c2e742b1803e1d220c6c39f01d6557c193818d0a5203b415842bb8082179a159c041021d0aae924841b1ced0a76001848a852f2b8c3e5884d24dd09f67f2865f06d509ee16382bd20c509be36988be81c303843a04251916a0f0a127c01f263d090e0ef81e31289090612e8f968477029c4e142318b122552117caf30071082610480bc84433d0c1618f62809b01343a04219806629f210bc40f1ebd085659f8bf30dc1083622a95730e89073e00f841481b3007c99d404781b2027c4f18046822f007c3af40e9a74a4ec41bb40d9822e073c4f180030afa0054074846b2a1258644d5874306360364b7083a9062a0c1c5d14117839e000c0748117135507e600f8a14822f0f7c08b41e18bc613fc05341dd803e356a0e7c0032456) (q (ReplayFast.packedGroup 6 0xc11840cd80060332083c015020d063e001818e836f000c0db41e180060782256c0032b7d049600181248953000c275431f80060c7a251c0030b691286001862487a3000c1e8449f800625ba093c003024d126e0018a5287d3000c1f44497802a165224ac015192905460018150891f000c655448b802a2b5a243c0031961120e00187528903000cb4f43bf80060efa0e0c015038111d60018a54839300540e444698006136a232c0030f1d118e001879282cf000c0b344618006201a22fc00326cd117600196e0830b000c0c2445b80064e2a228c00317d5113e00195c0889b000c786444980063c02223c003126510ee0018b1e8873000ca0e443780062b12213c0032635108e00189da80bf000c02f441d800626ea20ac00310f9103e001892a881700542784409802a3882203c01512310fce0018cc287e3000ca5743ed8006552a1f3c01511850f9600a88b487c7000cb1f43d9802a11720d4c01503510f4e00a8892879f000c44243c78006258a012c01500490f0e00189368777000c4a943b9800627521dbc00312790ed600189988767000c4e443a9800627321d0c0030fb50e3600189d286ff000c4d04345800626a2170c00312bd0abe00189728543000c4ae429b8006249214bc00312690a4e0018930851f000c4ec427b8006260a136c003130d099e001898a84c7000c49f424d8006275a124c003135d00560018014848f21ecaa741f3a6f659e41f281f2841f09ec6df420393da3a5a0f1c02f0bb9074e4dc87c28333034c0e94193801202b4806418791ea50fc13f82a12be1057e62989ef08820bec5d9414d8af651ac22e844c82271724081c07318a502d60af8f2f0066053405a809f07f2040c7c680090ae6044c78f82870f863e120afc14d016a000c4f24103800600240a680b5013e3e3430480c113ca0fe205ac14d016a3e340178f8f0af61d0a05acf830076053400485c30c12040c9768f4f0fae1f641388833107e057c1fc8d110b4e02d435395050cba39447c7415f9a5e3e0a0a6c0091eaa05347c1803b02be3e343c886090b56228a0afc047005e3dbc6978d2105c20af40228f8f1ec200f4abf8b5f1c5905360a6809f1f1905367aa91270b563e3c00485730c1217444218787170a4e4401c410580763872056c641013e15cc7c680d325aa027c7c680d30066022405683f723560fb425591b2815b022404f814d0eb620e43a887a716fe000c7c680d307fe0924056822b04fa26e40828293255a5372056c089006608a445c80ad1c3609941f7414d813e3bcc7c641138ae6379c7208f2e8213206c11541058c0a151415740f782be0dfa053d281014e0a3c0178729050e067408292890b4203dc0978e650801041639493b3037103de053819d01ee4ecc0cc81932bda029c1438199027e02dc02b96c481ef00bc2fe960c814f00bc05384e710e1029e07b86bd0e520a3c05393b3020a042414786f1005e0a1c45e81b92512100426d849d07e90426394828f014e4ecc06181b8820b528c07bc02f076d0396390829715c61f2c4268bf7179e25c421e8bc081af0b0c10140b7823a0362039c28700e602dc06b834301ba0e84147838d0726579c12387cf104606e43948c5118ae03940ef95d518950396353814c81af0e3462a40b780e60a3c1c683a10726579c1a183810e5206e4625839d263a091c3e78771016e03260808b5c816f03940bd407387420e4c017807329120d3c107817706b21c72039c0c9071a0e841c995e7005e1814004818700e643bc0ee82290f2200e407b802b013902b6302910c80e70a3c1c683a10726579c12387c90f2e1f1c3cd818700120324044822d0f863444a5c85a7016e098c2b7807312a2332c4c880d7015a5a6206bc3a1051e00bc1c683932bce091c3e3879b12a2332c4c896931332078c3e4879712b607f44ce887f0012098c2b787cf0ee21f2c3d887ab0c0a099c135858b1dfa1bbc418883710521da4aad84b7061a053c4b5899702260a6c08481050be101ce116828f071a0e841c995e7048e1f1c3cd87cf0eca0024044860503be01cc05880d7074e099a039cd1126be022413680ad049a01ca136c3a1071a2c6c390802f00120e4caf3860527363e1c43882291ca2432205bc0c91a224d7c116828f071a0e841c995e7048e1f1c3cd802f001218141158f6f0ae600b410580b716362c0c4388e511ce22c7205bc26704d202c405b85852a61091e571839503be26720c3c0c901120e341d083932bce0a3c49e8abd14ca077c390955701621f1c9cd879b001218142b98de709d21dfc13688330b0a167a064c38d07420e4caf3802f0c0a03245bf8187041e3fe48b790e50b561ef2107ca6d072600bca448247069d061e01780c916fe29b41d08393030e083ca448247868a05dc546420f87420a3c01780c916fe24f40ef838d0726579c55e95570f8e1e6c53280b10c0a00242b983a91c821dfc419859f1dfa16141364187805e03245bf83a107260d3c00486050ae60ea472080330efe083c419925f048d03261d083930c0a1f0c064834f0012061c2b983a90066083c7028df1048d0ea600485730c0a08a47978fd3074f00b4af242478c0a1ef20c3c3a107260d3c1c695e7005e18147fc916f149a4592064c0c9030d083e01780090c0a08a47c695e5218d032606e81550f8606bcb4c80c9018a) (ReplayFast.packedGroup 6 0x1b5439381e70c7e19d416094e116ba314c022922c83cf18b431783d905fd03ce36a862d0c5e03cc11281e7049503ce36a82c10c5e1aec393834907ce192c45d86750c7e1b5431680052aea03cc11f8251260e4cda128ce7b0455093e316862f02ff079c1a540f182fe03c200ac015017509363178250846f001cafc421582be08520f9c04716fd016e02d81f2812f025c02741eb808e08da0f0c15f071d076e502804e839700bc9b241b9805e4a4a0dbc01f1ad906860178742833f057c95b418582be0da20bbc02f02ed0086023802082ff00bc5af416382be0dd439692b682bf4ecc027414d88a631d209ec259050904e6aa98f80825311a447c41278abe49ea076c0ed05be0a02088d4e1009d042600f813e81e3028c01788bb0fc503461f880d081cf1c843928d0681a329ac0a683d080bb039c31d805d1e060baa02ec3a500b902ee017804f012e0efa051c32b16ba03440518047017600bc91788e1045604941d28047005e4c1c95689091cd600a2068c32b008e26e41418047014602ec068922f18ea038e983824e81a31a045bc9307027e007c26a931f1ae9028e45f86d12632028a05dc02f0176034415a8a4b009e0c0405d80d1056a157c023872b145a07c413c802881a303ac18b40bb808e00bc11592ad12f9013e04f8161009e1b4c0178047017606fc99a8464817702ec0b0804f005e028c07185a301a2011c1fd925d02c60d7a027c0bb01461334051809f02c202ec07180d10dfe1bdc017846b008e013c77c88e108ca26e42c683dc809f02ec01780a3013e058407180d10dfe1bdc2358047045603c40b080bb005e27f44708109009e038c068804704560d0c09486ff0dee10e44df82e903050426023822b005e02ec1f489fd0146027c0b080e301a21bfc37b846b021204a409383fb137e0ba463a94a903d60262084c22b0dfe1bdc078c21b07b90346017804701a22ccc59789fc81c702ec01796190e0e2ccca8480470b5e058420489fd04560eb4b3583e9091e21d442d83a304f2013c23580a307f65b142178b9905e6297c0e28042809f02ec0b088f901c616cc0cf92b50a1e013a071c0bb005e058402388f91df2238418082770fde02dc0518057094e54240618435098203c44fe40bb805e0a9a05bc02f03c1028e017832b054d019e1e3824d06ce019c051828d04da0e04506871b072e007c1dc87cb109a0c34157926f095e3b741d040a38146019c1e3824d06ce0ee438a828d04da0e041cb80b7003e1f2c157884d0bf649ba051c067051a2832033c067078e09341b3802f0c0a473c8b885cb03fa094c88082290222028a033c02f017639bca87826d00ce394487781091fc902ee146838108060de2033c3c70272038c32e8393076a133409f82e3017603ec14983f106b602d4004839500ce1f2c3ab875b0f561ec44098839059612e49ac829525824ddc15740e381c604fc26683b481c7038c09cc2fb01f20aba071c3430726007c14983f1072a1f2c115820b003e03ec1a187ab0f620b2c14a9377055e4b041d981db070102761aa8379007101160af84a28047011401184c306810116017958e804750ec0bf802f0bea39cc47581cb004604fc491934925425aac1fb822b0272079428e828707d658441c093cb06c604f401c84ed09f246848dc804525fd008e011802f03960614a1d817f0c0a0c34143822913da0274b0881b9034206dc1aa82f7029e144c07141a18c0a05fc01781cb13da58440dc83fb061e04bc09b82f911d650ec1bc88b102aa10ac05481a109e6390c87b8475027a05f45c981df81a657947ef41b7861e06da0dcc30f07020d8c0dbc009022302d4af290c8813b08a42fa817f10a2175401782870f86488c04e81cb25d610da04ec02f0c0a494c22c809d08ad008e17c802f0bea184438981cb11d60614a1d817f25d64ef420083ff2d3217541ea830d050e1f0c9e0802302ea02540e7811109e60d0c6e6894b159a0a5432282db0f661eb440887c7279a0e5c5514023805e0e0428e8022830b50ec01792eb08f905fe01792eb03121cd4394873702fe007c2a6851d0c6a0d8c8e4417f83121cdc394801f070105be98086d529c21472022c04505920b1c8b54045a116011405e4063873a2d746268055189e04040ec814b00c505360ef829281cb139c24540cfa76623e2054c075045223e4023819d01520da41cf83e327661492054c8f901ba033c03a80a900ea0a741cf88f9033a0644072852481e32cfc2ff8d4707e90396300845d019610d40788622819f033c2008075053a08a41cf88f9033a00fc2588a730a7a117437c93df0a49033e03a81b7054d01d605384a7073e23e40ce8191008e4fbc4758e7300ea1cbc92481b92512033c2f98dcd0186394c26082aa80eb011c47588f9033a06449f780a7073e007c18680e500ae00fc25885d514e601d4b4c814d12360de20a6c03f0baa05fc1f6922708b6155c17a40e591f2067405386050452007c31a80e5029a00ec04c94151a9e43620a6c36d01310396053863511f206748ef80a700e61004061804711d623e40ce819127de0a1c0b793b1025e061200ac0150299000e00180e486d3000c1b4406f800601ba099c00302650cf6001833c896f000c63c4129800604a20bfc00302fd12d600188f68487000c121423b800608ea128c01504a112c60018c628463))) (q (ReplayFast.packedGroup 6 0x50ec1a585f30e52062405381c3005e06e40e5845b000e01b4acf94c701d201a400f800101f901b6008801724965642034c027263e1de40dd816880770b14009401580e6005401d8069094e008c0178ad505de030a034c069080201ca034c03b002a23e4039802300ae0c9456a403b807600540548009005e01a401f8a73249e0bc2034c03b002a02a4004802f00d209748f04069802a00bcb0888f90076007c054830f00e61004143828d014e01a4ab3921e80d30024302924f1a22169c04d87d306c253b200ac073002a008c025d43b15a9005601d8015005e01fc1b582871d6201b40258069298e3b341228373207a19d4728404b805e01b403f8287051a0dac00a838901260cec01d8f3704523f6c0258073004601fc2e9902107620242049d44108225592048c02d01c2007c7e3406d84be00ec017822900e6008c03f85d3002a05948ff90db1f6a00b4036804b01250056017828700e6008c302809104c602ec0698fb50f7a00542d58fa10ba63d6205dc02f0c0a40ec79b8f130b5616a43058fec81230a341ce8865013600ec1148389005e0a1c039802305f211641b582b9045a1f0c18d83950f9e1f1c3e487710f361e5c042808d01b63cdc8108fdb0b52012c048943b01bd0246046843d2986323c20693a50fe213cc3ad88d302f502161dd8ccb06fd01fe017845880df45e48cb84051ff900ee039802304560034200803789864ba201ac07f019900c60608ab1087e0eda00ac5770431004e00a8f71013e3dfc7be8609006a004c01f90f1001a0302009c031007600547b8809f1efe3df43048013017a00dc03786a71f0202143de8f2d0e7a0244a648f750176148445d8634817715bc2ef8204810b00547b8809f00763dfc2d481d31ee901be018803b002a3dc404f8f7f1efa182403785a91eea3b042ea8f5f21e2035a037c0151ee2027c7bf8f7d0c1215bc2e688430f0e1ef45c282ad1e5a14847c084fb1ee500ee01d8f2d00620e0c00a8f71013e506c7bf8f530b5600dc7c0857f1efa1824a7f82c301823d7c20d832128e900ee00a8f71013e3dfc7a985ab1efa18243de40319f0200547b8809f1efe00c47ba80131ef602d401d868d017900ee00a8f71013e004c018803b1efe3df4304856f1eea3dec05a86ab035a09740378f53063a085c169406f85ba532403780c10316006405393ef096900ee9c881a6806300c401a80bc8063004c07d80151ee217540d34013802a3dc404f8f7f1f02528c7968f7d0ade182401a80bd006200ec05a826102d604f433f8f531eea02142df842100260e74a008634807700d405e80151ee23e0436a803b1eea139410180991eee11c4171403b802a3dc47c0857f05163d7c01a80bd29463cb404f8f7f058622b201ac0151ee24e447c040159f0200d401d8f7f0af6013c0518e570382227c6c38021000a3dec00a84730c3a3dda01acf7d0ae200d47bd803b1efe15ec0108df91eea04147968e030faa496c3e28f5329f2109405d4035806a041601d80b71efd00d601d8f7f0af6068401d8f7f1efa15c47968e030fbe1d8c01a8f5302e209bc05a403b877a042c01d80b504ba167401d80b504ba0ef4082403b829200ec2e186071ea6506c0964149877a02f42e18f71029643c412e941b016a08ac13894b9064e3d7c16184991f0205247bd414b82163dc405e814b06a23dea0a5cf81029302647b8814b02923dda0a5cf190b863dc42ba80bd1af21f7c3c384f5016a1b540a58104829311dc23781490179052e27e941a820b3dc40a581051ef5052e23f8479017a0ac417141059efa3dc408280bd27aa0b2408080b5033a279a082c3c92d2e01e4874810482931c14171412d8b5638747be410b9ee21014796405580c604b4085813501f60c4c62980dd05f207c40a4817f00a905261ce809b15ee1f2c3d58b5d18aa05240a58be7189e14fc62b88a5052a0e043e0412d8632018a02ac09b073a314c02a834f0e464a1a085c39900c73764031828d29c20f6a031cdd929c2018c96f83da80c753846ec806310ae0f6a031c2b1025a12bc6ec80dd09e614dc1df8c4b0216142c1c58062821753846ec81f10c6a05841ed92f502162abc0c380f682ff13ccb3f409b8222026ca1a8bfc81372ff404d943b0221026e088853102fe026c1ce417f97fa072460d817f18260264259816102ca044440684c9153a23e493b808d206105fe0bf8c190a8604420bfc1110c0a05fc21d41c9a9c204420bfd65517f901469e680512581044660b880d17fa38a4011844881eb180406589b90b1903ce00f80a9027d039614d8a21087a110450b8a1b0046288a03ec0050d01011618c8005022203d2002c045062a001409f824f01e501160228eed00fa013c022872701ca1b7c18c931481cb01f4002824f027e125c470407d849e18b4317866d00fa1b9411288e080fb19dc02780450c5e1c9c36f824b008a013c39386df0d3218bc0e484e7049e01f433b80050c5a039411188b7061221da03ec04f008a18b4317872707ca05fc33b8bf911761a640f3824b01ca01f413893f484971ffc11541e782fe093c33b866d049a06ae23284b682ff2344002c24f000a1bfc0d54005800a0c6411580451dda013c928862d0c5e1c9c36f800726ee5bd41128283137222ec07140f38cda06aa022c62d0c5e05fc02282fd2c39011607986bb0da2) (q (ReplayFast.packedGroup 6 0x313422581d48043011c0ed872b27b61b5c010405980b20234035405faa6e18248f24019803e399a008c15f00be0dd4396816300c620d40ff875d17020064008807b022d018e02f801d02be0dd4a0484e702c61cb40f488e50106069202fc06300be4ecc05340638b0e0614993405f80c60204300810507c2594406a86330212017c05c84cd282e28cc08f405f810e4ecc00f805e80c7018c058808782a2007404394790d7a4c9c06a81d0816317540af858080c70204300810507c20f4c03180878102180408283e12ca200140a8801d28f24c9c06a863303a21b240bc8ba280c702040658215037a18042ea80630802021c07680f4810f06f40e280cb18521d144dc940c80c707849d9805f98ea02ea001c05f01420be41868002808b1bec32d40438226315a017c0950a0e02c2010c09702c2008402281eb0a8d00961d783b6803b1b1c36a802f033e23e4017800528661b1c36a819f09c2007435d86d100c6107c067856b0df606a42bf814f0856030c04380cd00320f7c5bf8ba3264e2bac1548a85004a09f4021823a829f12ac06640cfaa5a280c04040c9873a032404c4063882e029a017c00528661b5422a92b5003a06dc28a401d8daa1b44002850b27660c0c01780cf28661154210932b003a095c5bf834714dd00c697b806280030004018414b800206aa073c00101cd05260008e94827b000411841338002063a086c001021904960008124825b000414e40c180020302094c001063d049e0008566823300041f7410b80021062082c00104e903f6000848e81f700041df40e9800225f2070c001065d037e000846481b7000423140d7800249e206ac00108b90336000844c8157000405540c380020a9a05dc001087102c6000841c815b000420a40a78002149204ac001081d024e00083e281230004663408780020602042c0010c05020600088e080ff000439d40798002333a03ac00119f101ce0008bd280e300041c6406d800230fa035c001051d01a6000891e80cf0004683405980022972025c00116ed00de0008cba805f1b1c2858005005e50cc106402fa5be175c0df800106061174b1a845e80470afc035401785fa4c0200ace190169003647c80a9167e12745334001851a01cca1d8073001a100400b8001071200dc0438ee70702008c2508363002a18142b9802d015a57947e9822903f204fa011c00100e600dc043838111f2008c017861a806f01cc00683ff0802005c011800103860e2400a937b0456379401b804b00ce05d40e780590232049a033c363070215cc0f980ad10323f4a025c073004600341ff840111f205d402c8553244d00de0398023001a0ffc9bd8401050e54642408037094201e401f8494806f0e246f2800d00e610040008287006e073c0a784f906c6145c0c9403780e6008c143800d07fe12041158319002e000400a860500c20e041c2809502ea488c98080590ae6160c0ef8fee80673f3c1618fba801b01cc01b83fb0066003201bc033045601cc0118070806701cc266801705f212bc039802300020a1c00a86052876130c01b830d006615cc14a804b00d20d640368817072a0354033406d8f8e1e6c03683a70f961ec4a2982d72bba0b640d88b2905aa0ea2036c789060a000c243945b17a901a6121833c806f12bc03980230002070c143943b099a27b42618033006e0be409a8137061a04bc025854f1b9a2c8c47a8201090603342aa87e107f5012e0998b79166a000caad8361048500de00a857300e6005ca1d802300020a1c302822b047200dc1c08363245e31248d6403782ca007c0f28c75090a04cc2c181570b3e01ac015876b1c7d00ce03980230141005e034803700e6008c000802f002e02d41fc84b5093e0d74036401780d2012c01b801700e6008c000802f06860de456a80a124a60c9c01980750406007c0be4075805e008c56a9253045a0a1c21183ff110208e411582f900ea4dcc29987c70f36332c0428c97016209ac37694ca80eb32dc1a2848d01bd00ce017828700462b549298033040e492c0088ecc806700542b9803280db29dc17283c280d3005c01f8a73006e01cc011802f00d21e4456a4069838600040398023050e37341bc812901521714115404b806e01cc0118001038600bc143804a8067005401786051e7600cc32092a3181e1dfc7a88833047254ac7ce404b91f22b5492983f90f8601849e784f90a323cd412f8fb0806f50ec039401780e600dca1d8016806f01cca5f8320802f01cc0118001005e012c00b806900da00dc1158ad500ea1e4201bc0730802008c01b406d805e0fec0118287002a18142408d1100f248a46908f5104524ba41f9820702b64e4a034c02f00e60fec0118001050e00543028d2f2452494c1fc8f512aca08e200bc04b00e60fec0118001002a181469780172452101412e80b506f201a431a8f5c80d30a1c1938239045602a4793404b80e60fec0178023050e00547cb86411e62005c7ab8d110aba129c56a83f50482351c09480b4802f094c56a40018c0a040c394818900960d2ca5f834b0be617a43948189071210440178287002a1814a1d84230142017c390800100d208b49c1956f1d9a05dc008801701020344ac8924b03fe15cc1a1833507361f1c3cd8269199609ac105858b016208ac1708fef070a05f2034c0a7005e2dfc36a80f68003) (ReplayFast.packedGroup 6 0x130c047808b095e016402e804926e2026a02ec27b26e20eca02cc39d0112033c09a804b0202068c03580388093190c038826d079e4e7c3e5880f022a0124256801280931d0405f80490921010e2578059084e126c021844126e20a5a021c44104cd00de47990c880370a0c00d809b06c200da00dc09b003600de01b8c568037040c02e80430cba579c00d824702fe030a021c043006f0084061401b80ba1974af384af00362ff40108c5700ba040c1b08ae30f961f244268845012e3b8a00dc00d006e06bc87f80cb0036024c1968744806f00344dc8036812f1bac357401b84e60994141801d0e8a04bc09b81350036012c568800d0122015c1878097016a00e447980a5858642d204bcbb5069a0d642888bda8123033c00683f9244623cc45c4085819e40548ed407b819e096a035c08104e636543a24061819e400c12f91a480bb030ca708c54808b27a48cd403d858e00e201bd0ff035d00c610e919a803b08ac006c229003a00340228037003a0084a708635003a012c018803d008a008402189e9070d0116064801c807b011404b803c808b007413880810e7207d497a8eb100c2104c484403d803a003401bc0f700423bea018c01d04e200c497a80808063007401083270aa25592013c5530aba164c2cb81070b79007601b803d004e09c4114808129ba1544193801d0e0e4f2a00ec037007a009c13880810aa20c9c11c94dd045249f4025837106de0e940308eb106861664006801d119a497431f8653270615547288183029a04e4069840b089e00c2013c03d006e1664027800d003a029c061843507be08a409294dd090a03e408e80d901ee4c0431a9413004e35f43bc403d809e00345bf8271010207bc1388081001a029c0278229003a4cd41d586f90e6649749c18e5104a900de01b827f014d00de01b804f001a2dfa01bc01d014e12a43718da5086610c4b5f85b9045204940628707090a0fec02086ce80631464148400d806e00f4022805d06f6003403b839f0aa202dc1f688f9154a55dc77c8031009602f48738353041e11fc086400d810209dc022805d007a007447c8b3f001a351c0ca400d801a1b8c07d405d8452077409f404584520112029c30900950116022808511f1011601e801d0102036c47c840701ba10d40ca81ae807b08a40ee8057027d00de114803703ba021a01bc229003a00f404080fd01be087c13888f9032e067459f803701de024437a813f00ae033c01b85c10b0252dc058403d8452077449181dd006e0e8c1d28077050600f40eb82e70646221a01ec22903ba4d2201bcc75009500d60c8947080630be401b401d8176007401a939101f600c42004035803a08a409f8031814e132407d401d8176033c485803d11f203b400e80310506086c1c08021000a04f2018c90b007a23e406780bb003a109402289fb0b32014c1148125006a12149c888f9019e0a64b0889fb29ba02041d286fb024a494c02e927d054a504c20089b5279600c40b781450c7a009c1ce809929ea3f14099808d08e602bc02481d9092635cc0fb4045819e494c022845880a702ec067890b007a23e492984590b6e164c13c806b015610944fd80459ba61fa43ad87b703464e446af9296807b00f407e85b70b2609e403581e924721a142168920807b007411480bb008a037c13b80531df20e9401e86ff2dea193c31a403d807a01140df80bb003a08a406f83a50df60dbc0b3827700a63be40e682f31ab2089a022c01d045202ec485804500f6065c59f80a501d202e437f86f50d7a2e0435183788173052c05c86c9027e03740a440b98df60d2409f866d2751029600e8045167e129c14183a5014a1bfc17696f4814b00741d282291df201ec01e80bb17020d2427180a5262a18d2052c0bb04523be40638634808b00f411480b8807b007411480bb0daa042406e82cd2601007611480bb019e242c3c88b7f00f6029447c85d5007a0594b088989045e0f1487c80d91246074406e81e52692200408e80d7003a20ec0a480fd029622ec022834881af033c5bf90ef006e23e2063c677000a033c1f688f90baa077403b9577009600dc107820901ad02ee11480f500f6029401e8087017603a4063804a817703d403d80a5007a23e405d813e818f01ec052803d07da2a9406340f5819e242c07b40ed84523072067c04f019300840b040c798ea0ad43388aec8123012c1e58c74806f02ec042819d1df2012c0ee807703c618d4a70809907da55dc10780c70122140401b84410491031e16382bd20bd02ee02b8085033a077403b804b18ea4964058c8fd013100d62158034810b3be40ee82350161020e34a91ba80ef01dc1b788f880ef0c4c03b815511f61bd419f816d00ee0a0c0aa88fb0dea0cfc6888ccd0106394404340778626021416882dd00ee02ec19f408585820c4c043808501771bd425240b18c6a021e9c9804a810b550c04180850506020c04380c7067d021e7288d10810b0c1cadb8e510506387a041c0210e5a0dc434c804f0db623e40a894788097012c15080bb16ba020ca1b8b4c810753845bc80dd0e460e4c21f802116f62d745b6839d06c659546ee8b710f961f2442688450132190c48a84b30c121982035c2790109018e9b193bb000e4d52010c1f10e56150428580212766054c97b805500c6032400540639686026408180c9189e)))) (q (q (ReplayFast.packedGroup 6 0xddc55380632cd10046025800f98ea0006000800f03ba006c00894a3010d004618980108037003c00881dd0002015c1cf813e8023000400794a30002003c01f80110036043c043401b80220004007803f0452043c0258695016a0024016806d21910046000800f00ae00fc008810f027d00461868001001e2a94008812101aa077402b92a50276116a007c0250002003c00d828307460e940708059186d006e00d80258c3e0004002c783000a502a00dc01b0002003e00782290566011c0258695202602d400491cf04be13a4864401b801e011c00082290102006c02080eb0576063448886f9003e10a200dc00f04520204132830d2446011c01280f7018201443c287590036488c02380f700a21df43d386091f72386c86f4025864e158200dc00b1f6e392486e400f8096000404f82b30062087480086412331000601282650002003c0238229005e00e400d8003006a187c91f95b71c6205d4aa1809106d500d602581fd008e00d40ee8695016a00dc0044035806a0dac1fc8e89117100e601792a50096003c023961104520be40128283000201cc02a923f14ea0c3c10287850fba0c6431a802102a208dc4f3827302021d1401c847b0b4a58cc55586671b92016a02ac04700aa010c0ee95fd00c20cda039c02f0096003c114800100e648fc2ce80650592016a039c02f0096003c0238229004a0a0c000807328ba18ec00f85630c4e51bc1c28331050207fc2ce836300c900be186800f804a0a0c000822b001a086c025800f254a010c91f8e330d0200bc4558663231101ce2ce882e80c3101402ed1e31f3213a486740258232009202dd047211a13a47a1403d8102017408d403580f60182012c00101024bd4115800d004900bea4791a6804b030402e8024801f012c01e80bd05925512003c609059d000600080eb000e1e940218229006a48fc31d945d254a157c193802f21fe043c007805b03362e2c04c405b873e010c025958107ae4c441fa83fd0056118201ac30d000d00be09680078002010c200800706520004115812b0086043c007802f255a0ada017c001008608ac0068007005e4a942a39309156500be074822a800f0004021822b0d0248fc18580e8800300d4017839f00b6001c0004035827e001e01780072ace00d202dc0072ac9013e80b8f3109d23f5201ac01d1a5e00bc027803500ee0fb4abb40358456001c1c080df01d200d2027c02f1b52012c027805b000601cc060405b805e36a4081804b00e6013e188806e805f013c02d802f073e0484000c0d50802000202dc13f005f013c054822b001a00bc557404f809e1004027805b00e9013e027839f005634bc03ac04f073e3e6418791e30452433c036c08100bf0994479404f819e013c03a805b00da01e42ce8391043a00c4006825f07823f4202dc0031a5d013e03a805b0ffa013a02dc13f04560c3c03a8143000608143c287f90132000c1fd80cd0a6212ec02d8467084a017c221407580ea0874067803122fa1014800407980da34ea03ac0cf1a42478c08180738c1245ec847901903323e5a038c527000a0a7a036c3cd080a14b201ec2c5007901ae199948680d3029401c4067800e1b242bf80632cd208f411f81a880c706ec0e38c35261501760408049a86e012406640598e9a010c95640558096153c9528082800300ac000405182820812021c04300aa030a021c003005f1324066402b80360202008c02106f9000e26484cd0092020413280cf001a000c008807f005e007c0f289ed00960de41aa809d0012153c8e780b5005623cc0fd924c805f004402480810006010c2648211005e0252008c0490102000c02184c90022012c02c80948007003411584c3099213340248081095e04bc09b805100221444065812900050146024804b00a2132402c8095009604d4040800d21fe032c03587450662153a02cc365005d01462648049001a08ac4f6801100a20d0c035802f01aa0252028c4cd009200341159433009627b434c801109860c342b48137026a1324040826528de1d14a38815d26d22b44a6380910ad6015c028835906ca0392028c0391a0600bc7d5847f01590136132809080930a0c08c801c8023042c00d8011086a00840534043801a5562017c099005e0204257800d00864dc409a804b020200e403590ff0141010e01780d10086020400d80cf009213342618135061a31040258bab02021acc005803917c60e0436a806b09124bcc0f640498102006c068804905f2099425783950f96203c3d8804d099a130c186806719f62f5421f8050809b020400d82f9095e130c18695a12ab5012617c84af04da1334261830d07721144aad402f81a2020400d84af00b200bc13684cd09860ee41d98643095a08ca017c11100c6010c06880590132020400d84af087e1c8c1cd87cb0f9e203c3b88049099a130c6688cc90c8600bc0d981b510d213440b9402f8c86244c068839b0f9e1dc43e5884d101e033c0068bdf009a13cc017926f00ba2f0a031c04301a2016404c8081003612bc067800d00d201c403684cd0986049c073806700ea1f2c3e78643101e21343b8804900f202cc5ef804d09e600bc937807300bb37940319408809b0454434817b0362051c07f804d0921016604c84af26e20284024c081001a26e487f40438132020400d839d011a132406884cd0086) (q (ReplayFast.packedGroup 5 0x1400c800980120b1415f91308033012c0008003000a00440354017800227a48cc400580060014025800100a64e44917401580020b8c16282bd22710016001804b000200140099553057a0b1c2bf80711eca3cf40218f6705fa4c04a198f69035211b43b94005800600040028011808602044dc80e2801f000415182890c820112005c2bd058602f2003c00120b60b1c89540058002012c1518003041e08ac0068de70efe20cc002865d2a090016000804b18ea0a8c107800d1bce1dfc419802d0c6a1a9c0034003862608a40258003000a002c0ee800e8017012c000800b03ba2b42005c1dd005a012c0368018800b02a4001c0030452011c0258001000a002c05a83f9057e34bc7b1400b808e012c000800b00120afc7fa9145080a456a005cd5f008e002c03688b8801713a4697804b0002019415f90b6800b000c11480050016005469780111f29005602180248023011c697804f0c823e5a005c22900060014021800b004a011c697804f0a764782005c2290006001402180250452000c00580050086004402380151abe584410284e90f0a1f7400b885d08f23f6420290d6802f011c001822909d2013c29d90cc802b011c00a902f1a5e476200acd5f008e00540428dc90fbe19ec3c390d51c0a3f5a00acd2f09d2432a008c6d51cdd0016023804b0002001400a8011080a005a008c00104410016023804b0002001400d801106760b0c19c401b800200cc12f8d38802302041328d5f11e500160258001002213a40024011800234bc73040059a5e4e1a001c229000600140ee804b00022b440078019005a01b2002c00b0006020402b831901e6001431a4003801608a4023804b0002000c008801b0042272c1fc801e8043002c11480030022006c023802d0046007c040836b00be22e200fc041035a0c6400f86352816095c010812315b5008e023804b0002270c01184e90ac9008e00090c3057e42e200dc04b00022b44007801909d2013404040198002006416483568033000403440118036004200bcf2505863caa00ac0011e950046001800b2616005c00c8381010200160338376800708a40258001008600145688011000600aa008c04b0086003c2b9800109d24b540698032801f000405a82c9057e3cf2002c00b1d2e000c00580050c32559c01086e5010203043008446801708a4023804b0002008c005839f002a153c86481dd04aa050440c400b8096002c007804300220096200802a8023002c1148d2f00b9002e0258011000231cc0ee800a8023012c0118047045200040088213002a432412a84e88047000401140118022006e040804300820004098801f0702) (ReplayFast.packedGroup 3 0x6e02180010c0e038a00ac00100d500460028003009600042b9822b001a004402980430146006c6f380150efa09944dc925700460b1415e8445227e0564870402380460afcaa24023800234bc894401b807602d200ac015000248bc029822b001a00b46f387850eb24a5c00d82bf057a458c291878b2825006e016822b001a379c3c28759252e1f74000922f00a6006c162913725da44fa00dc00d000244ac894878b1156504c896401180060004008801a804301f498a8dcc803f00041448045080a134a00dc0030456012c000800d018231d407e80f10033182410740138016000400982c71e790016001804b0002))) (q (ReplayFast.packedGroup 2 0xa0c02583a3001e001c051813f03ba007c005c02700b200a2003c04b0086004c005800d0002012433982a5000d003e00680c10096004409f81dd001e006602481ac8023012c00082a300860062002c0030096000400880090096000c00880150086028c00280010102006c115801d137203a4010866300dd) (q (ReplayFast.packedGroup 1 0x5402180a3000a077414183a3001a007c005822a801b00140258003000e005400c8016800f001414180030002001c02980430079001e001822b000a) (ReplayFast.packedGroup 0 0x12c0008003000e00240258003000e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37277 : (runProg 6 (evenMask 217) (s37277,get4 s37277 0) p37277).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.H2 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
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
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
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
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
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
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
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
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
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
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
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
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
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
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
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
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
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
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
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
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1238 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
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
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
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
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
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
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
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
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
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
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2087 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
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
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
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
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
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
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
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
  have Z2516 := (m.upC 48 0 [50, 32] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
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
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2609 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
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
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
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
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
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
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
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
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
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
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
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
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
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
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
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
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3903 := (m.poolC true [13] [16, 32] 1 0 (by decide))
  have Z3911 := (m.poolC true [21] [16, 32] 1 0 (by decide))
  have Z3927 := (m.poolC true [28] [16, 32] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4035 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4259 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4263 := (m.poolC true [21, 26] [32] 0 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4267 := (m.poolC true [21, 28] [32] 0 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4278 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4286 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4578 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4614 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4615 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4635 := (m.poolC true [38, 47] [32] 0 0 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4711 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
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
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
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
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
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
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5918 := (m.poolC false [34] [30, 46] 0 1 (by decide))
  have Z5942 := (m.poolC false [51] [30, 46] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 43] [30] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6077 := (m.poolC false [5, 40] [30] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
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
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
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
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6308 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6320 := (m.poolC false [20, 36] [46] 0 1 (by decide))
  have Z6326 := (m.poolC false [20, 40] [30] 1 0 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6418 := (m.poolC false [24, 36] [30] 1 0 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6447 := (m.poolC false [24, 57] [46] 0 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6462 := (m.poolC false [27, 36] [30] 1 0 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6491 := (m.poolC false [27, 57] [46] 0 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6498 := (m.poolC false [29, 34] [30] 1 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6502 := (m.poolC false [29, 36] [30] 1 0 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6510 := (m.poolC false [29, 40] [30] 1 0 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6518 := (m.poolC false [29, 45] [30] 1 0 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6531 := (m.poolC false [29, 57] [46] 0 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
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
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6610 := (m.poolC false [36, 43] [30] 1 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6666 := (m.poolC false [40, 53] [30] 1 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [30] 1 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 24, 45] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [18, 24, 43] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [18, 45, 53] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [18, 45, 57] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [20, 27, 45] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [20, 29, 40] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [20, 34, 40] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [20, 34, 45] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [20, 40, 45] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [20, 40, 53] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [20, 45, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [24, 27, 34] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [24, 27, 40] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [24, 40, 45] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [24, 45, 53] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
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
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 57] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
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
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h18 h36 h38 h40 h58 h68 h76 h82 h84 h86 h88 h90 h102 h104 h106 h116
  have u18 := posOk (f:=f) (i:=18) ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mpr h18)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u20 := (R u84 Z970 84)
  have u24 := (R u88 Z1182 88)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u17 := (R u49 (R u18 (R u1 Z821 1) 18) 49)
  have good : Claims4 f s37277 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3703,(R Z6981 u58 58),(R u1 Z3 1)⟩,⟨(R (R u18 (R Z885 u17 17) 18) u20 20),(R (R (R Z5106 u38 38) u90 90) u102 102),(R (R Z7816 u58 58) u116 116),(R (R u18 (R Z885 u17 17) 18) u20 20)⟩,⟨(R (R (R Z1870 u68 68) u104 104) u116 116),(R (R Z5710 u36 36) u106 106),(R (R (R Z1870 u68 68) u104 104) u116 116),(R (R (R Z1870 u68 68) u104 104) u116 116)⟩,⟨(R u127 Z2852 127),Z6310,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u65 Z237 65),(R (R Z4014 u38 38) u102 102),Z7124,(R u65 Z237 65)⟩,⟨Z1181,(R (R Z5342 u36 36) u86 86),Z1181,Z1181⟩,⟨(R Z2157 u58 58),(R Z5784 u36 36),(R Z2157 u58 58),(R Z2157 u58 58)⟩,⟨(R Z3121 u116 116),Z6520,(R Z3121 u116 116),(R Z3121 u116 116)⟩⟩,⟨⟨Z478,(R Z4574 u36 36),(R Z7443 u58 58),Z478⟩,⟨Z1407,(R Z5420 u90 90),Z1407,Z1407⟩,⟨Z2360,Z5864,Z2360,Z2360⟩,⟨(R u127 Z3254 127),Z6683,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z703,(R Z4852 u106 106),(R Z7659 u58 58),Z703⟩,⟨(R (R Z1552 u86 86) u90 90),(R Z5561 u90 90),(R (R Z1552 u86 86) u90 90),(R (R Z1552 u86 86) u90 90)⟩,⟨(R (R Z2593 u82 82) u116 116),(R Z6090 u116 116),(R (R Z2593 u82 82) u116 116),(R (R Z2593 u82 82) u116 116)⟩,⟨Z3491,(R (R Z6828 u58 58) u68 68),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3760,(R Z7013 u116 116),(R u65 Z31 65)⟩,⟨(R u84 Z951 84),Z5144,(R u84 Z951 84),(R u84 Z951 84)⟩,⟨(R Z1922 u102 102),Z5728,(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u113 Z2952 113),Z6404,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R Z294 u86 86),Z4186,(R Z7166 u58 58),(R Z294 u86 86)⟩,⟨Z1247,(R (R Z5366 u86 86) u106 106),Z1247,Z1247⟩,⟨Z2229,(R (R (R Z5800 u38 38) u102 102) u106 106),Z2229,Z2229⟩,⟨(R u127 Z3165 127),(R Z6558 u116 116),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u79 Z550 79),Z4726,(R Z7486 u116 116),(R u79 Z550 79)⟩,⟨Z1469,(R (R (R Z5474 u38 38) u102 102) u106 106),Z1469,Z1469⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z5978 u68 68),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u63 Z3271 63),(R Z6711 u58 58),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨Z719,(R (R Z4868 u38 38) u102 102),Z7693,Z719⟩,⟨Z1645,(R Z5585 u90 90),Z1645,Z1645⟩,⟨(R (R Z2671 u20 20) u36 36),Z6128,(R (R Z2671 u20 20) u36 36),(R (R Z2671 u20 20) u36 36)⟩,⟨Z3542,(R (R Z6860 u68 68) u116 116),Z3542,Z3542⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3816,Z7055,(R u65 Z70 65)⟩,⟨Z1065,(R (R Z5162 u38 38) u102 102),Z1065,Z1065⟩,⟨(R u40 Z2050 40),Z5748,(R u40 Z2050 40),(R u40 Z2050 40)⟩,⟨(R u63 Z3023 63),(R Z6440 u116 116),(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨(R u79 Z335 79),(R Z4310 u86 86),Z7343,(R u79 Z335 79)⟩,⟨Z1294,(R (R (R Z5382 u38 38) u86 86) u102 102),Z1294,Z1294⟩,⟨Z2276,(R Z5818 u106 106),Z2276,Z2276⟩,⟨Z3212,(R Z6598 u58 58),Z3212,Z3212⟩⟩,⟨⟨(R u76 (R Z616 u68 68) 76),(R Z4791 u86 86),(R Z7587 u58 58),(R u76 (R Z616 u68 68) 76)⟩,⟨Z1499,(R (R (R Z5523 u38 38) u90 90) u102 102),Z1499,Z1499⟩,⟨(R Z2504 u104 104),(R (R Z6018 u68 68) u116 116),(R Z2504 u104 104),(R Z2504 u104 104)⟩,⟨Z3319,(R Z6737 u68 68),Z3319,Z3319⟩⟩,⟨⟨(R u79 Z745 79),(R Z4885 u106 106),Z7725,(R u79 Z745 79)⟩,⟨(R (R Z1734 u36 36) u38 38),Z5626,(R (R Z1734 u36 36) u38 38),(R (R Z1734 u36 36) u38 38)⟩,⟨Z2750,Z6164,Z2750,Z2750⟩,⟨Z3596,Z6890,Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R (R Z163 u12 12) u36 36),Z3880,(R Z7104 u116 116),(R (R Z163 u12 12) u36 36)⟩,⟨Z1096,(R Z5314 u86 86),Z1096,Z1096⟩,⟨Z2125,(R Z5765 u36 36),Z2125,Z2125⟩,⟨(R Z3092 u58 58),(R Z6484 u116 116),(R Z3092 u58 58),(R Z3092 u58 58)⟩⟩,⟨⟨(R u1 Z414 1),Z4482,Z7412,(R u1 Z414 1)⟩,⟨Z1370,(R (R Z5400 u86 86) u106 106),Z1370,Z1370⟩,⟨Z2330,(R Z5841 u106 106),Z2330,Z2330⟩,⟨Z3228,Z6654,Z3228,Z3228⟩⟩,⟨⟨(R u79 Z660 79),(R (R Z4819 u90 90) u106 106),Z7633,(R u79 Z660 79)⟩,⟨Z1515,(R (R (R Z5544 u36 36) u90 90) u106 106),Z1515,Z1515⟩,⟨(R u113 Z2533 113),Z6056,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3378,(R Z6807 u68 68),Z3378,Z3378⟩⟩,⟨⟨(R u15 Z767 15),(R Z5076 u86 86),(R Z7766 u116 116),(R u15 Z767 15)⟩,⟨Z1797,Z5658,Z1797,Z1797⟩,⟨(R (R Z2802 u86 86) u102 102),Z6272,(R (R Z2802 u86 86) u102 102),(R (R Z2802 u86 86) u102 102)⟩,⟨Z3642,Z6934,Z3642,Z3642⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3715,Z6986,(R u1 Z8 1)⟩,⟨(R u18 (R Z889 u17 17) 18),(R Z5117 u36 36),(R Z7839 u58 58),(R u18 (R Z889 u17 17) 18)⟩,⟨Z1887,(R Z5714 u36 36),Z1887,Z1887⟩,⟨(R u40 Z2871 40),Z6320,(R u40 Z2871 40),(R u40 Z2871 40)⟩⟩,⟨⟨Z247,Z4042,Z7131,Z247⟩,⟨(R u88 Z1216 88),(R Z5349 u86 86),(R u88 Z1216 88),(R u88 Z1216 88)⟩,⟨Z2191,(R Z5788 u36 36),Z2191,Z2191⟩,⟨(R u63 Z3127 63),Z6528,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z484,(R (R Z4606 u38 38) u102 102),Z7455,Z484⟩,⟨(R u76 Z1426 76),(R Z5427 u90 90),(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨(R Z2373 u38 38),Z5870,(R Z2373 u38 38),(R Z2373 u38 38)⟩,⟨(R u127 Z3258 127),(R Z6688 u58 58),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨Z707,Z4856,(R Z7677 u58 58),Z707⟩,⟨(R u63 (R u15 Z1573 15) 63),(R (R Z5566 u90 90) u106 106),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u49 Z2597 49),Z6096,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3498,(R Z6835 u68 68),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3765,Z7025,(R u1 Z36 1)⟩,⟨(R u88 (R u84 Z1001 84) 88),(R Z5149 u36 36),(R u88 (R u84 Z1001 84) 88),(R u88 (R u84 Z1001 84) 88)⟩,⟨Z2015,(R Z5733 u106 106),Z2015,Z2015⟩,⟨(R u113 Z2958 113),Z6412,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R (R Z298 u86 86) u102 102),(R Z4263 u86 86),(R Z7170 u116 116),(R (R Z298 u86 86) u102 102)⟩,⟨Z1273,(R Z5370 u86 86),Z1273,Z1273⟩,⟨Z2238,(R (R Z5805 u38 38) u102 102),Z2238,Z2238⟩,⟨Z3186,Z6563,Z3186,Z3186⟩⟩,⟨⟨(R u79 Z557 79),(R (R Z4759 u38 38) u102 102),Z7568,(R u79 Z557 79)⟩,⟨Z1479,Z5497,Z1479,Z1479⟩,⟨(R u127 (R u79 Z2437 79) 127),(R Z5988 u68 68),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u127 Z3292 127),(R Z6716 u68 68),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨Z723,(R (R Z4872 u38 38) u102 102),Z7701,Z723⟩,⟨(R u88 Z1650 88),(R Z5601 u106 106),(R u88 Z1650 88),(R u88 Z1650 88)⟩,⟨(R u49 Z2706 49),Z6136,(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3563,(R Z6872 u68 68),Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3854,Z7066,(R u1 Z90 1)⟩,⟨(R Z1072 u86 86),Z5168,(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨Z2083,(R (R (R Z5753 u36 36) u38 38) u102 102),Z2083,Z2083⟩,⟨(R u127 Z3045 127),(R Z6447 u58 58),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u79 Z344 79),(R (R (R Z4386 u38 38) u90 90) u102 102),(R Z7352 u58 58),(R u79 Z344 79)⟩,⟨(R u18 Z1305 18),(R (R (R Z5386 u38 38) u86 86) u102 102),(R u18 Z1305 18),(R u18 Z1305 18)⟩,⟨(R u76 Z2286 76),Z5824,(R u76 Z2286 76),(R u76 Z2286 76)⟩,⟨Z3216,Z6610,Z3216,Z3216⟩⟩,⟨⟨(R u15 Z621 15),(R Z4797 u86 86),(R Z7604 u58 58),(R u15 Z621 15)⟩,⟨Z1503,(R Z5531 u90 90),Z1503,Z1503⟩,⟨(R u49 Z2514 49),(R (R Z6026 u58 58) u68 68),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3325,(R Z6744 u68 68),Z3325,Z3325⟩⟩,⟨⟨(R u79 Z749 79),Z4890,(R Z7729 u58 58),(R u79 Z749 79)⟩,⟨Z1754,(R Z5634 u106 106),Z1754,Z1754⟩,⟨Z2768,Z6236,Z2768,Z2768⟩,⟨Z3615,Z6899,Z3615,Z3615⟩⟩⟩,⟨⟨⟨Z194,Z3886,Z7108,Z194⟩,⟨(R Z1151 u24 24),(R (R Z5328 u86 86) u90 90),(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨(R Z2134 u106 106),(R (R Z5770 u36 36) u106 106),(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨Z3096,(R Z6492 u58 58),Z3096,Z3096⟩⟩,⟨⟨(R u65 Z437 65),Z4506,Z7426,(R u65 Z437 65)⟩,⟨Z1382,(R Z5405 u86 86),Z1382,Z1382⟩,⟨Z2342,(R Z5845 u106 106),Z2342,Z2342⟩,⟨(R u63 Z3234 63),(R Z6664 u116 116),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨Z683,Z4827,Z7638,Z683⟩,⟨Z1519,(R (R Z5548 u36 36) u90 90),Z1519,Z1519⟩,⟨(R u113 Z2538 113),Z6064,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3418,(R Z6814 u68 68),Z3418,Z3418⟩⟩,⟨⟨(R u79 Z787 79),(R (R Z5081 u86 86) u106 106),(R Z7775 u58 58),(R u79 Z787 79)⟩,⟨Z1808,(R (R Z5665 u36 36) u106 106),Z1808,Z1808⟩,⟨Z2806,(R Z6282 u116 116),Z2806,Z2806⟩,⟨Z3651,Z6941,Z3651,Z3651⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3722,Z6990,(R u65 Z20 65)⟩,⟨Z936,(R Z5128 u36 36),(R Z7843 u116 116),Z936⟩,⟨(R Z1894 u38 38),(R (R (R Z5718 u38 38) u102 102) u106 106),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R (R Z2906 u104 104) u116 116),Z6332,(R (R Z2906 u104 104) u116 116),(R (R Z2906 u104 104) u116 116)⟩⟩,⟨⟨Z268,Z4138,(R Z7136 u58 58),Z268⟩,⟨(R u88 Z1228 88),(R (R Z5356 u86 86) u106 106),(R u88 Z1228 88),(R u88 Z1228 88)⟩,⟨Z2214,(R (R Z5792 u38 38) u102 102),Z2214,Z2214⟩,⟨(R u63 Z3140 63),Z6534,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z512,(R (R Z4616 u38 38) u102 102),Z7475,Z512⟩,⟨(R u76 Z1430 76),(R Z5447 u106 106),(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨Z2390,(R Z5942 u116 116),Z2390,Z2390⟩,⟨(R u127 Z3263 127),(R Z6699 u58 58),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨Z711,(R Z4860 u36 36),(R Z7681 u58 58),Z711⟩,⟨(R u127 (R u79 Z1599 79) 127),(R (R Z5571 u90 90) u106 106),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2632 113),Z6106,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3517,(R Z6842 u68 68),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3793,Z7029,(R u1 Z40 1)⟩,⟨Z1027,(R Z5154 u36 36),Z1027,Z1027⟩,⟨(R Z2024 u104 104),(R Z5737 u106 106),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R Z3012 u106 106),Z6420,(R Z3012 u106 106),(R Z3012 u106 106)⟩⟩,⟨⟨(R u15 Z308 15),(R (R (R Z4278 u38 38) u86 86) u102 102),Z7305,(R u15 Z308 15)⟩,⟨(R Z1282 u90 90),(R (R Z5374 u36 36) u86 86),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2243,(R (R Z5810 u38 38) u102 102),Z2243,Z2243⟩,⟨(R Z3200 u58 58),(R Z6568 u58 58),(R Z3200 u58 58),(R Z3200 u58 58)⟩⟩,⟨⟨(R u76 Z603 76),Z4764,(R Z7575 u116 116),(R u76 Z603 76)⟩,⟨Z1490,(R (R Z5511 u36 36) u90 90),Z1490,Z1490⟩,⟨Z2454,(R Z5996 u68 68),Z2454,Z2454⟩,⟨(R u127 Z3296 127),(R Z6721 u68 68),(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨(R u15 Z731 15),(R Z4876 u106 106),(R Z7709 u116 116),(R u15 Z731 15)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5610 u36 36) u106 106),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2731 113),Z6148,(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3575,(R Z6879 u68 68),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3863,Z7078,(R u1 Z104 1)⟩,⟨(R u18 Z1082 18),(R Z5175 u106 106),(R u18 Z1082 18),(R u18 Z1082 18)⟩,⟨Z2089,(R (R (R Z5757 u36 36) u38 38) u102 102),Z2089,Z2089⟩,⟨(R u127 Z3056 127),Z6454,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u40 Z360 40),Z4422,Z7368,(R u40 Z360 40)⟩,⟨Z1355,(R (R Z5390 u86 86) u106 106),Z1355,Z1355⟩,⟨Z2295,Z5833,Z2295,Z2295⟩,⟨Z3220,(R Z6619 u116 116),Z3220,Z3220⟩⟩,⟨⟨(R u79 Z645 79),(R Z4803 u36 36),(R Z7624 u116 116),(R u79 Z645 79)⟩,⟨Z1507,(R (R Z5535 u90 90) u106 106),Z1507,Z1507⟩,⟨(R u49 (R Z2524 u17 17) 49),Z6032,(R u49 (R Z2524 u17 17) 49),(R u49 (R Z2524 u17 17) 49)⟩,⟨Z3351,(R Z6777 u68 68),Z3351,Z3351⟩⟩,⟨⟨(R u79 Z753 79),Z4897,Z7744,(R u79 Z753 79)⟩,⟨(R Z1762 u106 106),Z5641,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R Z2776 u38 38),Z6248,(R Z2776 u38 38),(R Z2776 u38 38)⟩,⟨Z3619,Z6920,Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u1 Z212 1),Z3978,Z7114,(R u1 Z212 1)⟩,⟨(R u88 Z1156 88),(R (R Z5332 u86 86) u90 90),(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨Z2140,(R Z5775 u36 36),Z2140,Z2140⟩,⟨Z3107,Z6500,Z3107,Z3107⟩⟩,⟨⟨(R u65 Z447 65),Z4534,(R Z7433 u58 58),(R u65 Z447 65)⟩,⟨Z1389,(R Z5410 u86 86),Z1389,Z1389⟩,⟨Z2347,(R Z5851 u106 106),Z2347,Z2347⟩,⟨(R u63 Z3242 63),(R Z6670 u58 58),(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨Z691,Z4832,(R Z7642 u58 58),Z691⟩,⟨Z1530,(R (R (R Z5553 u38 38) u90 90) u102 102),Z1530,Z1530⟩,⟨(R u49 Z2544 49),Z6072,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3456,(R Z6819 u68 68),Z3456,Z3456⟩⟩,⟨⟨(R u79 (R u76 Z791 76) 79),(R Z5085 u86 86),(R Z7793 u58 58),(R u79 (R u76 Z791 76) 79)⟩,⟨Z1814,(R (R (R Z5673 u38 38) u102 102) u106 106),Z1814,Z1814⟩,⟨(R u127 Z2834 127),(R Z6290 u58 58),(R u127 Z2834 127),(R u127 Z2834 127)⟩,⟨Z3670,(R Z6945 u58 58),Z3670,Z3670⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3745,Z6999,(R u65 Z25 65)⟩,⟨(R (R Z941 u17 17) u20 20),(R (R Z5139 u38 38) u102 102),(R Z7849 u116 116),(R (R Z941 u17 17) u20 20)⟩,⟨Z1913,(R (R Z5722 u38 38) u102 102),Z1913,Z1913⟩,⟨(R u113 Z2940 113),(R Z6340 u116 116),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R Z272 u38 38),Z4170,(R Z7160 u116 116),(R Z272 u38 38)⟩,⟨Z1238,(R Z5362 u86 86),Z1238,Z1238⟩,⟨Z2219,(R (R (R Z5796 u38 38) u102 102) u106 106),Z2219,Z2219⟩,⟨(R u127 Z3154 127),Z6540,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u79 (R u76 Z539 76) 79),Z4698,Z7481,(R u79 (R u76 Z539 76) 79)⟩,⟨(R u84 (R u76 Z1440 76) 84),(R Z5465 u36 36),(R u84 (R u76 Z1440 76) 84),(R u84 (R u76 Z1440 76) 84)⟩,⟨(R Z2398 u102 102),(R Z5960 u68 68),(R Z2398 u102 102),(R Z2398 u102 102)⟩,⟨(R u63 Z3267 63),(R (R Z6706 u58 58) u116 116),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨Z715,(R Z4864 u36 36),(R (R Z7686 u58 58) u116 116),Z715⟩,⟨Z1629,(R Z5578 u90 90),Z1629,Z1629⟩,⟨(R u113 Z2636 113),Z6118,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3531,(R (R Z6847 u58 58) u68 68),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3800,(R Z7033 u58 58),(R u1 Z44 1)⟩,⟨(R Z1046 u17 17),(R (R (R Z5158 u38 38) u102 102) u106 106),(R Z1046 u17 17),(R Z1046 u17 17)⟩,⟨Z2029,Z5743,Z2029,Z2029⟩,⟨(R (R Z3016 u90 90) u106 106),Z6432,(R (R Z3016 u90 90) u106 106),(R (R Z3016 u90 90) u106 106)⟩⟩,⟨⟨(R u15 Z320 15),(R Z4298 u86 86),Z7327,(R u15 Z320 15)⟩,⟨Z1287,(R (R Z5378 u36 36) u86 86),Z1287,Z1287⟩,⟨(R (R Z2267 u12 12) u36 36),(R (R Z5814 u38 38) u102 102),(R (R Z2267 u12 12) u36 36),(R (R Z2267 u12 12) u36 36)⟩,⟨Z3208,Z6588,Z3208,Z3208⟩⟩,⟨⟨(R u76 (R Z612 u68 68) 76),(R Z4786 u86 86),Z7583,(R u76 (R Z612 u68 68) 76)⟩,⟨Z1494,(R Z5518 u90 90),Z1494,Z1494⟩,⟨Z2493,(R Z6010 u68 68),Z2493,Z2493⟩,⟨(R u127 Z3300 127),(R Z6729 u68 68),(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩,⟨⟨(R u15 Z741 15),Z4881,Z7719,(R u15 Z741 15)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R (R Z5618 u38 38) u102 102) u106 106),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2739 113),(R Z6158 u116 116),(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3589,(R (R Z6883 u58 58) u68 68),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3873,Z7097,(R u65 Z129 65)⟩,⟨Z1086,Z5187,Z1086,Z1086⟩,⟨Z2107,(R (R Z5761 u36 36) u106 106),Z2107,Z2107⟩,⟨(R u127 Z3063 127),Z6464,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u88 Z382 88),Z4466,(R Z7394 u58 58),(R u88 Z382 88)⟩,⟨Z1363,(R Z5396 u86 86),Z1363,Z1363⟩,⟨Z2326,Z5837,Z2326,Z2326⟩,⟨Z3224,Z6624,Z3224,Z3224⟩⟩,⟨⟨(R u79 Z656 79),(R Z4815 u90 90),(R Z7629 u58 58),(R u79 Z656 79)⟩,⟨Z1511,(R Z5539 u90 90),Z1511,Z1511⟩,⟨(R u113 Z2528 113),Z6044,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3357,(R (R Z6790 u68 68) u116 116),Z3357,Z3357⟩⟩,⟨⟨(R u15 Z760 15),Z4901,(R Z7760 u116 116),(R u15 Z760 15)⟩,⟨(R Z1787 u36 36),Z5652,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨Z2781,Z6256,Z2781,Z2781⟩,⟨Z3635,Z6928,Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4002,Z7118,(R u65 Z226 65)⟩,⟨(R u88 Z1162 88),(R (R Z5337 u86 86) u90 90),(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨Z2147,(R Z5779 u36 36),Z2147,Z2147⟩,⟨Z3116,Z6512,Z3116,Z3116⟩⟩,⟨⟨Z455,(R (R (R Z4554 u36 36) u38 38) u102 102),Z7439,Z455⟩,⟨Z1394,(R Z5414 u86 86),Z1394,Z1394⟩,⟨Z2352,Z5857,Z2352,Z2352⟩,⟨(R u127 Z3250 127),Z6676,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨Z695,(R Z4842 u106 106),(R Z7649 u116 116),Z695⟩,⟨(R (R Z1548 u86 86) u90 90),(R (R (R Z5557 u38 38) u90 90) u102 102),(R (R Z1548 u86 86) u90 90),(R (R Z1548 u86 86) u90 90)⟩,⟨(R u49 (R u18 Z2551 18) 49),Z6082,(R u49 (R u18 Z2551 18) 49),(R u49 (R u18 Z2551 18) 49)⟩,⟨Z3463,(R Z6824 u68 68),Z3463,Z3463⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R Z5102 u90 90),Z7806,(R u113 (R u65 Z856 65) 113)⟩,⟨(R (R Z1865 u104 104) u116 116),(R (R Z5679 u38 38) u102 102),(R (R Z1865 u104 104) u116 116),(R (R Z1865 u104 104) u116 116)⟩,⟨(R u127 Z2846 127),Z6302,(R u127 Z2846 127),(R u127 Z2846 127)⟩,⟨Z3694,Z6971,Z3694,Z3694⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3708,Z6982,(R u1 Z4 1)⟩,⟨(R (R u18 (R Z886 u17 17) 18) u20 20),(R (R Z5108 u90 90) u106 106),(R Z7817 u58 58),(R (R u18 (R Z886 u17 17) 18) u20 20)⟩,⟨Z1871,(R Z5711 u36 36),Z1871,Z1871⟩,⟨Z2855,Z6312,Z2855,Z2855⟩⟩,⟨⟨(R u65 Z238 65),Z4030,(R Z7125 u116 116),(R u65 Z238 65)⟩,⟨(R u88 (R u84 Z1213 84) 88),(R (R (R Z5343 u38 38) u86 86) u102 102),(R u88 (R u84 Z1213 84) 88),(R u88 (R u84 Z1213 84) 88)⟩,⟨(R Z2159 u58 58),(R Z5785 u36 36),(R Z2159 u58 58),(R Z2159 u58 58)⟩,⟨(R Z3122 u116 116),(R Z6522 u116 116),(R Z3122 u116 116),(R Z3122 u116 116)⟩⟩,⟨⟨(R Z480 u12 12),(R Z4578 u36 36),Z7449,(R Z480 u12 12)⟩,⟨(R (R Z1415 u12 12) u20 20),(R (R Z5421 u36 36) u90 90),(R (R Z1415 u12 12) u20 20),(R (R Z1415 u12 12) u20 20)⟩,⟨Z2361,Z5867,Z2361,Z2361⟩,⟨(R u127 Z3255 127),Z6684,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨Z704,Z4853,Z7662,Z704⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z5562 u90 90),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨Z2594,(R Z6092 u116 116),Z2594,Z2594⟩,⟨Z3493,(R Z6829 u68 68),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3762,(R Z7015 u58 58),(R u65 Z32 65)⟩,⟨(R u84 Z952 84),Z5145,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1923,Z5729,Z1923,Z1923⟩,⟨(R u113 Z2953 113),Z6406,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R Z295 u102 102),(R (R Z4258 u86 86) u90 90),(R Z7167 u116 116),(R Z295 u102 102)⟩,⟨Z1248,(R Z5367 u86 86),Z1248,Z1248⟩,⟨Z2235,(R (R (R Z5801 u38 38) u102 102) u106 106),Z2235,Z2235⟩,⟨(R u127 Z3166 127),(R Z6559 u116 116),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u79 Z551 79),Z4730,(R (R Z7487 u58 58) u116 116),(R u79 Z551 79)⟩,⟨Z1470,(R (R Z5476 u38 38) u102 102),Z1470,Z1470⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z5980 u68 68),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u63 Z3273 63),(R Z6712 u58 58),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨Z720,(R (R (R Z4869 u38 38) u102 102) u106 106),(R Z7694 u116 116),Z720⟩,⟨(R u88 Z1646 88),(R (R Z5589 u38 38) u102 102),(R u88 Z1646 88),(R u88 Z1646 88)⟩,⟨(R (R Z2672 u20 20) u36 36),Z6130,(R (R Z2672 u20 20) u36 36),(R (R Z2672 u20 20) u36 36)⟩,⟨Z3543,(R (R Z6862 u58 58) u68 68),Z3543,Z3543⟩⟩⟩,⟨⟨⟨(R (R Z87 u68 68) u82 82),Z3817,Z7056,(R (R Z87 u68 68) u82 82)⟩,⟨Z1069,(R (R Z5163 u38 38) u102 102),Z1069,Z1069⟩,⟨(R u40 (R (R Z2051 u36 36) u38 38) 40),Z5749,(R u40 (R (R Z2051 u36 36) u38 38) 40),(R u40 (R (R Z2051 u36 36) u38 38) 40)⟩,⟨(R u63 Z3024 63),Z6442,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u79 Z340 79),(R (R Z4334 u38 38) u102 102),Z7348,(R u79 Z340 79)⟩,⟨(R u18 Z1296 18),(R (R (R (R Z5383 u38 38) u86 86) u102 102) u106 106),(R u18 Z1296 18),(R u18 Z1296 18)⟩,⟨(R u76 Z2277 76),(R Z5819 u106 106),(R u76 Z2277 76),(R u76 Z2277 76)⟩,⟨Z3213,(R Z6599 u58 58),Z3213,Z3213⟩⟩,⟨⟨(R u76 (R Z617 u68 68) 76),(R (R Z4792 u86 86) u106 106),Z7593,(R u76 (R Z617 u68 68) 76)⟩,⟨Z1500,(R (R Z5525 u90 90) u106 106),Z1500,Z1500⟩,⟨(R Z2505 u104 104),(R (R Z6020 u68 68) u116 116),(R Z2505 u104 104),(R Z2505 u104 104)⟩,⟨Z3320,(R Z6738 u68 68),Z3320,Z3320⟩⟩,⟨⟨(R u79 Z746 79),(R Z4886 u106 106),(R Z7726 u58 58),(R u79 Z746 79)⟩,⟨(R (R Z1735 u36 36) u38 38),Z5628,(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨Z2753,(R Z6166 u58 58),Z2753,Z2753⟩,⟨Z3602,Z6891,Z3602,Z3602⟩⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),Z3881,Z7105,(R (R Z164 u20 20) u36 36)⟩,⟨(R Z1100 u24 24),(R Z5315 u86 86),(R Z1100 u24 24),(R Z1100 u24 24)⟩,⟨(R Z2130 u106 106),(R Z5766 u36 36),(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨(R Z3093 u58 58),Z6486,(R Z3093 u58 58),(R Z3093 u58 58)⟩⟩,⟨⟨(R u1 Z415 1),Z4494,(R Z7422 u58 58),(R u1 Z415 1)⟩,⟨Z1371,(R (R Z5401 u86 86) u106 106),Z1371,Z1371⟩,⟨Z2338,(R Z5842 u106 106),Z2338,Z2338⟩,⟨Z3229,Z6656,Z3229,Z3229⟩⟩,⟨⟨Z669,(R Z4822 u90 90),Z7634,Z669⟩,⟨Z1516,(R (R Z5545 u36 36) u90 90),Z1516,Z1516⟩,⟨(R u113 Z2534 113),Z6058,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3380,(R Z6808 u68 68),Z3380,Z3380⟩⟩,⟨⟨(R u15 Z768 15),(R Z5077 u86 86),(R (R Z7767 u58 58) u116 116),(R u15 Z768 15)⟩,⟨Z1798,Z5659,Z1798,Z1798⟩,⟨(R (R Z2803 u86 86) u102 102),Z6274,(R (R Z2803 u86 86) u102 102),(R (R Z2803 u86 86) u102 102)⟩,⟨Z3644,Z6935,Z3644,Z3644⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3716,Z6987,(R u1 Z9 1)⟩,⟨Z917,(R (R Z5118 u38 38) u102 102),(R Z7840 u116 116),Z917⟩,⟨Z1891,(R Z5715 u36 36),Z1891,Z1891⟩,⟨(R u40 Z2876 40),Z6326,(R u40 Z2876 40),(R u40 Z2876 40)⟩⟩,⟨⟨Z255,Z4046,Z7133,Z255⟩,⟨(R u88 (R u84 Z1225 84) 88),(R Z5352 u86 86),(R u88 (R u84 Z1225 84) 88),(R u88 (R u84 Z1225 84) 88)⟩,⟨Z2203,(R (R (R Z5789 u38 38) u102 102) u106 106),Z2203,Z2203⟩,⟨(R u63 Z3128 63),(R Z6530 u58 58),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u76 Z486 76),(R (R Z4610 u38 38) u102 102),Z7457,(R u76 Z486 76)⟩,⟨Z1427,(R Z5430 u90 90),Z1427,Z1427⟩,⟨Z2377,Z5871,Z2377,Z2377⟩,⟨(R u127 Z3259 127),(R Z6692 u116 116),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨Z708,Z4857,Z7678,Z708⟩,⟨(R u127 (R u79 Z1589 79) 127),(R (R Z5567 u90 90) u106 106),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u49 Z2598 49),(R Z6098 u58 58),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3500,(R (R Z6836 u68 68) u116 116),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3767,(R Z7026 u58 58),(R u1 Z37 1)⟩,⟨(R (R u84 (R (R Z1020 u68 68) u82 82) 84) u116 116),(R (R Z5150 u36 36) u106 106),(R (R u84 (R (R Z1020 u68 68) u82 82) 84) u116 116),(R (R u84 (R (R Z1020 u68 68) u82 82) 84) u116 116)⟩,⟨Z2016,(R Z5734 u106 106),Z2016,Z2016⟩,⟨Z2961,Z6414,Z2961,Z2961⟩⟩,⟨⟨(R (R Z299 u86 86) u102 102),(R Z4266 u86 86),(R (R Z7171 u58 58) u116 116),(R (R Z299 u86 86) u102 102)⟩,⟨Z1274,(R Z5371 u86 86),Z1274,Z1274⟩,⟨Z2240,(R (R Z5807 u38 38) u102 102),Z2240,Z2240⟩,⟨Z3197,Z6564,Z3197,Z3197⟩⟩,⟨⟨(R u76 Z594 76),Z4760,Z7569,(R u76 Z594 76)⟩,⟨Z1480,Z5504,Z1480,Z1480⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z5990 u68 68),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u127 Z3293 127),(R Z6718 u68 68),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨(R u15 Z726 15),(R (R Z4873 u38 38) u102 102),Z7703,(R u15 Z726 15)⟩,⟨Z1655,Z5604,Z1655,Z1655⟩,⟨(R u49 Z2707 49),Z6138,(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3566,(R (R Z6873 u58 58) u68 68),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3858,(R Z7067 u58 58),(R u1 Z91 1)⟩,⟨(R Z1074 u86 86),Z5169,(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨Z2084,(R (R (R (R Z5754 u36 36) u38 38) u102 102) u106 106),Z2084,Z2084⟩,⟨(R u127 Z3049 127),(R Z6448 u58 58),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u79 Z346 79),(R Z4406 u90 90),Z7357,(R u79 Z346 79)⟩,⟨(R Z1311 u58 58),(R (R (R Z5387 u38 38) u86 86) u102 102),(R Z1311 u58 58),(R Z1311 u58 58)⟩,⟨(R u76 Z2287 76),Z5825,(R u76 Z2287 76),(R u76 Z2287 76)⟩,⟨Z3217,Z6612,Z3217,Z3217⟩⟩,⟨⟨(R u15 Z622 15),(R Z4798 u86 86),(R Z7611 u58 58),(R u15 Z622 15)⟩,⟨Z1504,(R (R Z5532 u36 36) u90 90),Z1504,Z1504⟩,⟨(R u49 Z2515 49),(R (R Z6027 u58 58) u68 68),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3326,(R Z6746 u68 68),Z3326,Z3326⟩⟩,⟨⟨(R u79 Z750 79),Z4891,(R Z7730 u116 116),(R u79 Z750 79)⟩,⟨(R (R Z1759 u102 102) u106 106),(R Z5635 u106 106),(R (R Z1759 u102 102) u106 106),(R (R Z1759 u102 102) u106 106)⟩,⟨Z2771,Z6242,Z2771,Z2771⟩,⟨Z3616,(R Z6900 u58 58),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),Z3903,Z7109,(R u1 Z200 1)⟩,⟨(R Z1153 u24 24),(R (R Z5329 u86 86) u90 90),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2135,(R (R Z5772 u36 36) u106 106),Z2135,Z2135⟩,⟨(R Z3097 u58 58),Z6494,(R Z3097 u58 58),(R Z3097 u58 58)⟩⟩,⟨⟨(R u65 Z440 65),Z4510,Z7429,(R u65 Z440 65)⟩,⟨Z1383,(R Z5406 u86 86),Z1383,Z1383⟩,⟨Z2343,(R Z5847 u106 106),Z2343,Z2343⟩,⟨(R u63 Z3237 63),Z6666,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨Z688,(R Z4828 u36 36),Z7639,Z688⟩,⟨Z1520,(R (R Z5550 u36 36) u90 90),Z1520,Z1520⟩,⟨(R u113 Z2540 113),Z6066,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3420,(R Z6816 u68 68),Z3420,Z3420⟩⟩,⟨⟨(R u79 Z788 79),(R Z5082 u86 86),(R Z7784 u116 116),(R u79 Z788 79)⟩,⟨Z1809,(R Z5668 u36 36),Z1809,Z1809⟩,⟨(R u63 Z2814 63),(R Z6284 u116 116),(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3661,Z6942,Z3661,Z3661⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3729,(R Z6991 u58 58),(R u65 Z21 65)⟩,⟨(R (R Z938 u17 17) u20 20),(R (R Z5129 u38 38) u102 102),(R Z7845 u58 58),(R (R Z938 u17 17) u20 20)⟩,⟨(R Z1896 u38 38),(R (R Z5719 u38 38) u102 102),(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨Z2912,Z6334,Z2912,Z2912⟩⟩,⟨⟨(R Z269 u38 38),Z4142,(R Z7144 u58 58),(R Z269 u38 38)⟩,⟨(R u88 (R Z1232 u86 86) 88),(R Z5358 u86 86),(R u88 (R Z1232 u86 86) 88),(R u88 (R Z1232 u86 86) 88)⟩,⟨Z2215,(R (R Z5793 u38 38) u102 102),Z2215,Z2215⟩,⟨(R u127 Z3151 127),Z6536,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u15 Z524 15),Z4635,Z7477,(R u15 Z524 15)⟩,⟨(R u84 (R u76 Z1437 76) 84),(R Z5454 u36 36),(R u84 (R u76 Z1437 76) 84),(R u84 (R u76 Z1437 76) 84)⟩,⟨(R (R Z2395 u102 102) u106 106),(R Z5954 u68 68),(R (R Z2395 u102 102) u106 106),(R (R Z2395 u102 102) u106 106)⟩,⟨Z3264,(R Z6700 u58 58),Z3264,Z3264⟩⟩,⟨⟨Z712,(R (R Z4861 u36 36) u106 106),Z7683,Z712⟩,⟨Z1606,(R Z5572 u90 90),Z1606,Z1606⟩,⟨(R u113 Z2633 113),Z6108,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3521,(R Z6843 u68 68),Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z41 1) 18),Z3794,(R Z7030 u58 58),(R u18 (R u1 Z41 1) 18)⟩,⟨Z1032,(R Z5155 u36 36),Z1032,Z1032⟩,⟨(R Z2025 u104 104),Z5739,(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R Z3013 u90 90),Z6426,(R Z3013 u90 90),(R Z3013 u90 90)⟩⟩,⟨⟨(R u15 Z309 15),(R (R Z4286 u86 86) u106 106),(R Z7306 u58 58),(R u15 Z309 15)⟩,⟨(R Z1283 u90 90),(R (R (R Z5375 u36 36) u86 86) u106 106),(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨Z2245,(R (R Z5811 u38 38) u102 102),Z2245,Z2245⟩,⟨Z3201,Z6572,Z3201,Z3201⟩⟩,⟨⟨(R u76 Z604 76),Z4765,Z7576,(R u76 Z604 76)⟩,⟨Z1491,(R (R Z5514 u90 90) u106 106),Z1491,Z1491⟩,⟨(R u40 Z2465 40),(R Z5998 u68 68),(R u40 Z2465 40),(R u40 Z2465 40)⟩,⟨(R u127 Z3297 127),(R Z6726 u68 68),(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨(R u15 Z732 15),Z4877,Z7710,(R u15 Z732 15)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5613 u36 36),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2732 113),Z6150,(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3578,(R (R Z6880 u58 58) u68 68),Z3578,Z3578⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3864,Z7080,(R u65 Z126 65)⟩,⟨(R u18 Z1083 18),(R Z5176 u106 106),(R u18 Z1083 18),(R u18 Z1083 18)⟩,⟨Z2095,(R (R (R Z5758 u36 36) u38 38) u102 102),Z2095,Z2095⟩,⟨(R u127 Z3057 127),Z6456,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u40 Z366 40),Z4426,(R Z7387 u58 58),(R u40 Z366 40)⟩,⟨Z1356,(R Z5393 u86 86),Z1356,Z1356⟩,⟨Z2300,Z5834,Z2300,Z2300⟩,⟨Z3221,(R Z6620 u116 116),Z3221,Z3221⟩⟩,⟨⟨(R u79 Z646 79),(R (R Z4804 u38 38) u102 102),(R Z7626 u58 58),(R u79 Z646 79)⟩,⟨Z1508,(R Z5536 u90 90),Z1508,Z1508⟩,⟨(R u113 Z2525 113),Z6038,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3352,(R Z6781 u68 68),Z3352,Z3352⟩⟩,⟨⟨(R u79 Z754 79),Z4898,Z7755,(R u79 Z754 79)⟩,⟨(R (R Z1763 u102 102) u106 106),Z5647,(R (R Z1763 u102 102) u106 106),(R (R Z1763 u102 102) u106 106)⟩,⟨(R Z2777 u38 38),Z6250,(R Z2777 u38 38),(R Z2777 u38 38)⟩,⟨Z3620,Z6921,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u1 Z213 1),(R Z3986 u86 86),(R Z7115 u116 116),(R u1 Z213 1)⟩,⟨(R u88 Z1158 88),(R (R (R Z5333 u86 86) u90 90) u106 106),(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨Z2141,(R Z5776 u36 36),Z2141,Z2141⟩,⟨Z3109,Z6502,Z3109,Z3109⟩⟩,⟨⟨(R u65 Z449 65),Z4538,Z7434,(R u65 Z449 65)⟩,⟨Z1390,(R Z5411 u86 86),Z1390,Z1390⟩,⟨Z2348,(R Z5852 u106 106),Z2348,Z2348⟩,⟨(R u63 Z3247 63),(R Z6671 u58 58),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨Z692,Z4834,Z7646,Z692⟩,⟨Z1536,(R (R (R Z5554 u38 38) u90 90) u102 102),Z1536,Z1536⟩,⟨(R u49 (R u18 Z2545 18) 49),Z6077,(R u49 (R u18 Z2545 18) 49),(R u49 (R u18 Z2545 18) 49)⟩,⟨Z3458,(R Z6820 u68 68),Z3458,Z3458⟩⟩,⟨⟨(R u79 Z793 79),(R Z5086 u86 86),(R (R Z7795 u58 58) u116 116),(R u79 Z793 79)⟩,⟨Z1815,(R (R Z5675 u38 38) u102 102),Z1815,Z1815⟩,⟨(R u127 Z2837 127),(R Z6291 u58 58),(R u127 Z2837 127),(R u127 Z2837 127)⟩,⟨Z3689,Z6960,Z3689,Z3689⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3756,(R Z7000 u58 58),(R u65 Z26 65)⟩,⟨(R u84 Z948 84),Z5140,(R (R Z7850 u58 58) u116 116),(R u84 Z948 84)⟩,⟨(R Z1918 u102 102),(R (R Z5723 u38 38) u102 102),(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R u113 Z2943 113),Z6342,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R Z273 u38 38),Z4174,Z7161,(R Z273 u38 38)⟩,⟨Z1239,(R (R Z5363 u36 36) u86 86),Z1239,Z1239⟩,⟨Z2223,(R (R (R Z5797 u38 38) u102 102) u106 106),Z2223,Z2223⟩,⟨(R u127 Z3162 127),Z6548,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u79 (R u76 Z543 76) 79),Z4706,(R Z7483 u116 116),(R u79 (R u76 Z543 76) 79)⟩,⟨Z1447,(R Z5471 u36 36),Z1447,Z1447⟩,⟨(R (R Z2399 u102 102) u106 106),(R Z5966 u68 68),(R (R Z2399 u102 102) u106 106),(R (R Z2399 u102 102) u106 106)⟩,⟨(R u63 Z3268 63),(R (R Z6707 u58 58) u116 116),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨Z716,(R Z4865 u36 36),(R Z7687 u58 58),Z716⟩,⟨(R Z1630 u24 24),(R Z5580 u90 90),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R Z2645 u116 116),Z6120,(R Z2645 u116 116),(R Z2645 u116 116)⟩,⟨Z3536,(R Z6850 u68 68),Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z45 1) 18),Z3810,(R Z7034 u116 116),(R u18 (R u1 Z45 1) 18)⟩,⟨(R Z1048 u17 17),(R (R Z5159 u38 38) u102 102),(R Z1048 u17 17),(R Z1048 u17 17)⟩,⟨(R u40 Z2038 40),Z5744,(R u40 Z2038 40),(R u40 Z2038 40)⟩,⟨(R (R Z3017 u90 90) u106 106),Z6434,(R (R Z3017 u90 90) u106 106),(R (R Z3017 u90 90) u106 106)⟩⟩,⟨⟨(R u79 Z328 79),(R Z4302 u86 86),Z7330,(R u79 Z328 79)⟩,⟨Z1289,(R (R Z5379 u36 36) u86 86),Z1289,Z1289⟩,⟨Z2273,(R (R Z5815 u38 38) u102 102),Z2273,Z2273⟩,⟨Z3209,(R Z6592 u116 116),Z3209,Z3209⟩⟩,⟨⟨(R u76 (R Z613 u68 68) 76),(R Z4788 u86 86),Z7584,(R u76 (R Z613 u68 68) 76)⟩,⟨Z1495,(R Z5520 u90 90),Z1495,Z1495⟩,⟨(R Z2501 u104 104),(R Z6012 u68 68),(R Z2501 u104 104),(R Z2501 u104 104)⟩,⟨Z3316,(R (R Z6730 u58 58) u68 68),Z3316,Z3316⟩⟩,⟨⟨(R u79 Z742 79),Z4882,(R Z7722 u58 58),(R u79 Z742 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5621 u38 38) u102 102),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2743 113),(R Z6160 u116 116),(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3591,Z6885,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3874,Z7098,(R u65 Z130 65)⟩,⟨(R u18 Z1093 18),Z5188,(R u18 Z1093 18),(R u18 Z1093 18)⟩,⟨Z2108,(R Z5762 u36 36),Z2108,Z2108⟩,⟨Z3068,Z6472,Z3068,Z3068⟩⟩,⟨⟨(R u88 Z393 88),Z4470,(R Z7395 u116 116),(R u88 Z393 88)⟩,⟨Z1364,(R (R Z5397 u86 86) u106 106),Z1364,Z1364⟩,⟨Z2327,(R Z5838 u106 106),Z2327,Z2327⟩,⟨Z3225,(R Z6626 u58 58),Z3225,Z3225⟩⟩,⟨⟨(R u79 Z657 79),(R (R Z4816 u36 36) u90 90),(R Z7630 u116 116),(R u79 Z657 79)⟩,⟨Z1512,(R Z5541 u90 90),Z1512,Z1512⟩,⟨(R u113 Z2529 113),Z6050,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3359,(R Z6791 u68 68),Z3359,Z3359⟩⟩,⟨⟨(R u15 Z761 15),Z4902,Z7761,(R u15 Z761 15)⟩,⟨(R Z1788 u36 36),(R Z5653 u36 36),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z2790,Z6258,Z2790,Z2790⟩,⟨Z3637,(R Z6929 u116 116),Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4006,Z7119,(R u65 Z227 65)⟩,⟨(R u88 Z1165 88),(R (R Z5339 u86 86) u90 90),(R u88 Z1165 88),(R u88 Z1165 88)⟩,⟨Z2149,(R Z5780 u36 36),Z2149,Z2149⟩,⟨(R Z3118 u116 116),Z6514,(R Z3118 u116 116),(R Z3118 u116 116)⟩⟩,⟨⟨Z459,(R (R (R Z4556 u36 36) u38 38) u102 102),Z7440,Z459⟩,⟨Z1395,(R Z5415 u86 86),Z1395,Z1395⟩,⟨Z2354,Z5858,Z2354,Z2354⟩,⟨(R u127 Z3251 127),(R Z6679 u116 116),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨Z696,(R Z4849 u36 36),Z7650,Z696⟩,⟨(R Z1549 u90 90),(R (R (R Z5558 u38 38) u90 90) u102 102),(R Z1549 u90 90),(R Z1549 u90 90)⟩,⟨(R u113 Z2572 113),Z6084,(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3465,(R Z6825 u68 68),Z3465,Z3465⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R Z5103 u90 90),(R Z7807 u58 58),(R u113 (R u65 Z857 65) 113)⟩,⟨(R (R (R Z1867 u68 68) u104 104) u116 116),Z5704,(R (R (R Z1867 u68 68) u104 104) u116 116),(R (R (R Z1867 u68 68) u104 104) u116 116)⟩,⟨(R u127 Z2847 127),Z6304,(R u127 Z2847 127),(R u127 Z2847 127)⟩,⟨Z3696,Z6977,Z3696,Z3696⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3710,Z6983,(R u1 Z5 1)⟩,⟨(R (R u18 (R Z887 u17 17) 18) u20 20),(R Z5111 u90 90),Z7833,(R (R u18 (R Z887 u17 17) 18) u20 20)⟩,⟨Z1885,(R Z5712 u36 36),Z1885,Z1885⟩,⟨Z2859,Z6316,Z2859,Z2859⟩⟩,⟨⟨(R u65 Z239 65),Z4035,Z7126,(R u65 Z239 65)⟩,⟨(R u88 (R u84 Z1214 84) 88),(R (R Z5345 u86 86) u106 106),(R u88 (R u84 Z1214 84) 88),(R u88 (R u84 Z1214 84) 88)⟩,⟨(R Z2162 u58 58),(R Z5786 u36 36),(R Z2162 u58 58),(R Z2162 u58 58)⟩,⟨(R Z3123 u116 116),(R Z6524 u116 116),(R Z3123 u116 116),(R Z3123 u116 116)⟩⟩,⟨⟨(R Z481 u12 12),(R (R Z4590 u38 38) u102 102),Z7451,(R Z481 u12 12)⟩,⟨(R (R Z1418 u12 12) u20 20),(R (R (R Z5422 u38 38) u90 90) u102 102),(R (R Z1418 u12 12) u20 20),(R (R Z1418 u12 12) u20 20)⟩,⟨Z2364,Z5868,Z2364,Z2364⟩,⟨(R u127 Z3256 127),(R Z6686 u58 58),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨Z705,Z4854,Z7673,Z705⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5563 u90 90),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u49 Z2595 49),Z6094,(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3495,(R Z6831 u68 68),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3763,Z7023,(R u65 Z34 65)⟩,⟨(R u84 Z953 84),Z5147,(R u84 Z953 84),(R u84 Z953 84)⟩,⟨Z1977,Z5731,Z1977,Z1977⟩,⟨(R u113 Z2955 113),Z6408,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R (R Z296 u86 86) u102 102),(R (R Z4259 u86 86) u90 90),Z7168,(R (R Z296 u86 86) u102 102)⟩,⟨(R Z1259 u17 17),(R Z5368 u86 86),(R Z1259 u17 17),(R Z1259 u17 17)⟩,⟨Z2236,(R (R Z5803 u38 38) u102 102),Z2236,Z2236⟩,⟨Z3175,(R Z6560 u116 116),Z3175,Z3175⟩⟩,⟨⟨(R u79 Z555 79),Z4757,(R Z7488 u58 58),(R u79 Z555 79)⟩,⟨Z1471,(R (R Z5477 u38 38) u102 102),Z1471,Z1471⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z5984 u68 68),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u63 Z3274 63),(R Z6713 u68 68),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨Z721,(R (R Z4870 u38 38) u102 102),Z7695,Z721⟩,⟨(R u88 Z1647 88),(R Z5591 u106 106),(R u88 Z1647 88),(R u88 Z1647 88)⟩,⟨(R (R Z2673 u20 20) u36 36),Z6132,(R (R Z2673 u20 20) u36 36),(R (R Z2673 u20 20) u36 36)⟩,⟨Z3553,(R Z6869 u68 68),Z3553,Z3553⟩⟩⟩,⟨⟨⟨Z88,Z3823,Z7057,Z88⟩,⟨(R Z1070 u86 86),(R (R Z5164 u38 38) u102 102),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨(R u40 (R (R Z2052 u36 36) u38 38) 40),Z5750,(R u40 (R (R Z2052 u36 36) u38 38) 40),(R u40 (R (R Z2052 u36 36) u38 38) 40)⟩,⟨(R u63 Z3025 63),Z6444,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u79 Z341 79),(R Z4374 u90 90),(R Z7350 u116 116),(R u79 Z341 79)⟩,⟨(R u18 Z1299 18),(R (R (R Z5384 u38 38) u86 86) u102 102),(R u18 Z1299 18),(R u18 Z1299 18)⟩,⟨(R u76 Z2278 76),(R Z5820 u106 106),(R u76 Z2278 76),(R u76 Z2278 76)⟩,⟨Z3214,(R Z6600 u58 58),Z3214,Z3214⟩⟩,⟨⟨Z618,(R Z4795 u86 86),(R Z7594 u116 116),Z618⟩,⟨Z1501,(R Z5528 u90 90),Z1501,Z1501⟩,⟨(R u49 Z2509 49),(R Z6022 u68 68),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3322,(R Z6742 u68 68),Z3322,Z3322⟩⟩,⟨⟨(R u79 Z747 79),(R Z4887 u106 106),(R Z7727 u116 116),(R u79 Z747 79)⟩,⟨(R Z1736 u36 36),Z5631,(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨Z2757,(R Z6167 u58 58),Z2757,Z2757⟩,⟨Z3613,Z6896,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R (R (R Z165 u12 12) u20 20) u36 36),Z3882,(R Z7106 u58 58),(R (R (R Z165 u12 12) u20 20) u36 36)⟩,⟨Z1129,(R (R Z5317 u36 36) u86 86),Z1129,Z1129⟩,⟨(R Z2131 u106 106),(R (R Z5768 u36 36) u106 106),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R Z3094 u58 58),Z6488,(R Z3094 u58 58),(R Z3094 u58 58)⟩⟩,⟨⟨(R u1 Z426 1),Z4498,Z7423,(R u1 Z426 1)⟩,⟨Z1377,(R (R Z5402 u86 86) u106 106),Z1377,Z1377⟩,⟨Z2340,(R Z5843 u106 106),Z2340,Z2340⟩,⟨(R u63 Z3232 63),Z6660,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨Z671,(R Z4823 u90 90),Z7635,Z671⟩,⟨Z1517,(R (R Z5546 u36 36) u90 90),Z1517,Z1517⟩,⟨(R u113 Z2536 113),Z6060,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3397,(R Z6812 u68 68),Z3397,Z3397⟩⟩,⟨⟨(R u79 (R u76 Z785 76) 79),(R (R Z5078 u36 36) u86 86),(R Z7768 u58 58),(R u79 (R u76 Z785 76) 79)⟩,⟨Z1799,Z5662,Z1799,Z1799⟩,⟨(R (R Z2804 u86 86) u102 102),Z6276,(R (R Z2804 u86 86) u102 102),(R (R Z2804 u86 86) u102 102)⟩,⟨Z3645,Z6936,Z3645,Z3645⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u17 17),Z3718,Z6988,(R (R u1 Z18 1) u17 17)⟩,⟨Z934,Z5123,(R (R Z7841 u58 58) u116 116),Z934⟩,⟨(R Z1892 u38 38),(R Z5716 u36 36),(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R u88 Z2889 88),Z6328,(R u88 Z2889 88),(R u88 Z2889 88)⟩⟩,⟨⟨Z261,(R Z4126 u86 86),(R Z7134 u116 116),Z261⟩,⟨(R u88 (R u84 Z1226 84) 88),(R (R Z5353 u36 36) u86 86),(R u88 (R u84 Z1226 84) 88),(R u88 (R u84 Z1226 84) 88)⟩,⟨Z2204,(R (R Z5790 u38 38) u102 102),Z2204,Z2204⟩,⟨(R u63 Z3137 63),(R Z6531 u58 58),(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨(R u76 Z496 76),(R (R Z4614 u38 38) u102 102),Z7459,(R u76 Z496 76)⟩,⟨(R u84 (R u76 Z1428 76) 84),(R Z5436 u106 106),(R u84 (R u76 Z1428 76) 84),(R u84 (R u76 Z1428 76) 84)⟩,⟨Z2378,Z5890,Z2378,Z2378⟩,⟨(R u127 Z3260 127),Z6695,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨Z709,Z4858,(R Z7679 u116 116),Z709⟩,⟨(R u127 (R u79 Z1595 79) 127),(R (R Z5568 u90 90) u106 106),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u49 Z2609 49),(R Z6099 u58 58),(R u49 Z2609 49),(R u49 Z2609 49)⟩,⟨Z3505,(R Z6837 u68 68),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z38 1) 18),Z3773,Z7027,(R u18 (R u1 Z38 1) 18)⟩,⟨Z1023,(R Z5152 u36 36),Z1023,Z1023⟩,⟨Z2019,(R Z5735 u106 106),Z2019,Z2019⟩,⟨Z2992,Z6416,Z2992,Z2992⟩⟩,⟨⟨Z300,(R Z4267 u86 86),(R Z7172 u58 58),Z300⟩,⟨Z1277,(R Z5372 u86 86),Z1277,Z1277⟩,⟨Z2241,(R (R Z5808 u38 38) u102 102),Z2241,Z2241⟩,⟨(R Z3198 u58 58),(R Z6566 u58 58),(R Z3198 u58 58),(R Z3198 u58 58)⟩⟩,⟨⟨(R u76 Z595 76),(R Z4761 u106 106),Z7572,(R u76 Z595 76)⟩,⟨Z1481,(R Z5509 u90 90),Z1481,Z1481⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z5992 u68 68),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u127 Z3294 127),(R Z6719 u68 68),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨(R u15 Z727 15),(R (R Z4874 u38 38) u102 102),(R Z7704 u58 58),(R u15 Z727 15)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5605,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2719 49),Z6140,(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3572,(R Z6876 u68 68),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3860,Z7070,(R u1 Z92 1)⟩,⟨Z1075,(R Z5173 u106 106),Z1075,Z1075⟩,⟨Z2086,(R (R (R Z5755 u36 36) u38 38) u102 102),Z2086,Z2086⟩,⟨(R u127 Z3050 127),Z6450,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨Z349,(R Z4410 u90 90),Z7360,Z349⟩,⟨Z1341,(R (R (R Z5388 u38 38) u86 86) u102 102),Z1341,Z1341⟩,⟨(R u76 Z2288 76),Z5828,(R u76 Z2288 76),(R u76 Z2288 76)⟩,⟨Z3218,Z6616,Z3218,Z3218⟩⟩,⟨⟨(R u15 Z630 15),(R Z4799 u90 90),Z7619,(R u15 Z630 15)⟩,⟨Z1505,(R (R (R Z5533 u38 38) u90 90) u102 102),Z1505,Z1505⟩,⟨(R u49 Z2516 49),(R (R Z6028 u58 58) u68 68),(R u49 Z2516 49),(R u49 Z2516 49)⟩,⟨Z3327,(R (R Z6747 u58 58) u68 68),Z3327,Z3327⟩⟩,⟨⟨(R u79 Z751 79),Z4892,(R (R Z7731 u58 58) u116 116),(R u79 Z751 79)⟩,⟨(R (R Z1760 u102 102) u106 106),(R Z5636 u106 106),(R (R Z1760 u102 102) u106 106),(R (R Z1760 u102 102) u106 106)⟩,⟨(R Z2774 u38 38),Z6244,(R Z2774 u38 38),(R Z2774 u38 38)⟩,⟨Z3617,Z6917,Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),(R Z3911 u86 86),Z7110,(R u1 Z201 1)⟩,⟨(R Z1154 u24 24),(R (R (R Z5330 u36 36) u86 86) u90 90),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2137,(R (R Z5773 u36 36) u106 106),Z2137,Z2137⟩,⟨Z3100,Z6496,Z3100,Z3100⟩⟩,⟨⟨(R u65 Z441 65),(R (R Z4518 u38 38) u102 102),Z7430,(R u65 Z441 65)⟩,⟨Z1387,(R Z5408 u86 86),Z1387,Z1387⟩,⟨Z2344,(R Z5848 u106 106),Z2344,Z2344⟩,⟨(R u63 Z3238 63),Z6667,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨Z689,(R (R Z4829 u38 38) u102 102),(R Z7640 u116 116),Z689⟩,⟨Z1525,(R (R (R Z5551 u38 38) u90 90) u102 102),Z1525,Z1525⟩,⟨Z2541,Z6068,Z2541,Z2541⟩,⟨Z3452,(R (R Z6817 u58 58) u68 68),Z3452,Z3452⟩⟩,⟨⟨(R u79 (R u76 Z789 76) 79),(R Z5083 u86 86),Z7785,(R u79 (R u76 Z789 76) 79)⟩,⟨Z1812,(R Z5669 u36 36),Z1812,Z1812⟩,⟨(R u63 Z2815 63),Z6286,(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3663,(R Z6943 u116 116),Z3663,Z3663⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3735,Z6996,(R u65 Z22 65)⟩,⟨(R (R Z939 u17 17) u20 20),Z5137,(R Z7846 u116 116),(R (R Z939 u17 17) u20 20)⟩,⟨Z1911,(R (R Z5720 u38 38) u102 102),Z1911,Z1911⟩,⟨(R u49 Z2927 49),Z6336,(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨(R Z270 u38 38),Z4146,(R Z7151 u58 58),(R Z270 u38 38)⟩,⟨Z1235,(R Z5359 u86 86),Z1235,Z1235⟩,⟨Z2217,(R (R Z5794 u38 38) u102 102),Z2217,Z2217⟩,⟨(R u127 Z3152 127),Z6538,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u15 Z525 15),Z4638,(R Z7478 u58 58),(R u15 Z525 15)⟩,⟨(R u84 Z1438 84),Z5460,(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨(R (R Z2396 u102 102) u106 106),(R Z5956 u68 68),(R (R Z2396 u102 102) u106 106),(R (R Z2396 u102 102) u106 106)⟩,⟨(R u63 Z3265 63),(R Z6702 u116 116),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨Z713,(R Z4862 u36 36),(R Z7684 u58 58),Z713⟩,⟨(R Z1627 u24 24),(R Z5573 u90 90),(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u113 Z2634 113),Z6110,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3527,(R (R Z6845 u68 68) u116 116),Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3795,(R Z7031 u116 116),(R u1 Z42 1)⟩,⟨Z1037,(R Z5156 u36 36),Z1037,Z1037⟩,⟨(R Z2027 u104 104),Z5740,(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R (R Z3014 u90 90) u106 106),Z6428,(R (R Z3014 u90 90) u106 106),(R (R Z3014 u90 90) u106 106)⟩⟩,⟨⟨(R u15 Z314 15),(R Z4290 u86 86),Z7321,(R u15 Z314 15)⟩,⟨(R Z1285 u90 90),(R (R Z5376 u36 36) u86 86),(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨Z2248,(R (R Z5812 u38 38) u102 102),Z2248,Z2248⟩,⟨(R Z3202 u58 58),Z6580,(R Z3202 u58 58),(R Z3202 u58 58)⟩⟩,⟨⟨(R u76 Z607 76),Z4766,(R Z7577 u58 58),(R u76 Z607 76)⟩,⟨Z1492,(R Z5515 u90 90),Z1492,Z1492⟩,⟨Z2477,(R Z6000 u68 68),Z2477,Z2477⟩,⟨(R u127 Z3298 127),(R Z6727 u68 68),(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩,⟨⟨(R u15 Z735 15),Z4878,(R Z7711 u58 58),(R u15 Z735 15)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5614 u36 36),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2733 113),Z6154,(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3579,(R (R Z6881 u68 68) u116 116),Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3866,(R Z7081 u58 58),(R u65 Z127 65)⟩,⟨Z1084,(R Z5177 u106 106),Z1084,Z1084⟩,⟨Z2096,(R (R (R Z5759 u36 36) u38 38) u102 102),Z2096,Z2096⟩,⟨(R u127 Z3061 127),Z6460,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u40 Z371 40),(R (R Z4434 u38 38) u102 102),Z7390,(R u40 Z371 40)⟩,⟨Z1361,(R Z5394 u86 86),Z1361,Z1361⟩,⟨Z2318,Z5835,Z2318,Z2318⟩,⟨Z3222,Z6622,Z3222,Z3222⟩⟩,⟨⟨(R u79 Z647 79),(R Z4813 u90 90),(R Z7627 u116 116),(R u79 Z647 79)⟩,⟨Z1509,(R Z5537 u90 90),Z1509,Z1509⟩,⟨(R u113 Z2526 113),Z6040,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3353,(R Z6782 u68 68),Z3353,Z3353⟩⟩,⟨⟨(R u79 Z755 79),Z4899,(R Z7758 u58 58),(R u79 Z755 79)⟩,⟨Z1765,Z5648,Z1765,Z1765⟩,⟨(R Z2778 u38 38),Z6252,(R Z2778 u38 38),(R Z2778 u38 38)⟩,⟨Z3632,Z6922,Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),(R Z3994 u90 90),Z7116,(R u65 Z221 65)⟩,⟨(R u88 Z1159 88),(R (R Z5334 u86 86) u90 90),(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨Z2143,(R Z5777 u36 36),Z2143,Z2143⟩,⟨Z3110,Z6504,Z3110,Z3110⟩⟩,⟨⟨(R u65 Z450 65),Z4542,Z7435,(R u65 Z450 65)⟩,⟨Z1392,(R Z5412 u86 86),Z1392,Z1392⟩,⟨Z2349,Z5853,Z2349,Z2349⟩,⟨(R u127 Z3248 127),(R Z6672 u58 58),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨Z693,Z4836,Z7647,Z693⟩,⟨Z1542,(R (R (R Z5555 u38 38) u90 90) u102 102),Z1542,Z1542⟩,⟨(R u49 Z2547 49),Z6078,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3460,(R Z6821 u68 68),Z3460,Z3460⟩⟩,⟨⟨(R u79 Z794 79),(R Z5087 u86 86),(R Z7796 u58 58),(R u79 Z794 79)⟩,⟨Z1817,(R (R Z5676 u38 38) u102 102),Z1817,Z1817⟩,⟨(R u127 Z2840 127),(R Z6292 u58 58),(R u127 Z2840 127),(R u127 Z2840 127)⟩,⟨Z3690,(R Z6968 u116 116),Z3690,Z3690⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3758,Z7007,(R u65 Z28 65)⟩,⟨(R u84 Z949 84),(R Z5141 u106 106),(R Z7851 u58 58),(R u84 Z949 84)⟩,⟨(R Z1919 u102 102),(R (R Z5724 u38 38) u102 102),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u113 Z2946 113),Z6344,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨Z275,Z4178,(R Z7162 u58 58),Z275⟩,⟨Z1241,(R (R (R Z5364 u38 38) u86 86) u102 102),Z1241,Z1241⟩,⟨Z2224,(R (R (R Z5798 u38 38) u102 102) u106 106),Z2224,Z2224⟩,⟨(R u127 Z3163 127),Z6552,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u79 (R u76 Z544 76) 79),Z4710,Z7484,(R u79 (R u76 Z544 76) 79)⟩,⟨Z1452,(R Z5472 u36 36),Z1452,Z1452⟩,⟨(R (R Z2400 u102 102) u106 106),(R Z5968 u68 68),(R (R Z2400 u102 102) u106 106),(R (R Z2400 u102 102) u106 106)⟩,⟨(R u63 Z3269 63),(R (R Z6708 u58 58) u116 116),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨Z717,(R Z4866 u36 36),Z7691,Z717⟩,⟨(R Z1631 u24 24),(R Z5581 u90 90),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R Z2669 u20 20),Z6124,(R Z2669 u20 20),(R Z2669 u20 20)⟩,⟨Z3538,(R Z6854 u68 68),Z3538,Z3538⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3811,(R (R Z7035 u58 58) u116 116),(R u65 Z66 65)⟩,⟨Z1063,(R (R Z5160 u38 38) u102 102),Z1063,Z1063⟩,⟨(R u40 Z2039 40),Z5746,(R u40 Z2039 40),(R u40 Z2039 40)⟩,⟨Z3018,Z6436,Z3018,Z3018⟩⟩,⟨⟨(R u79 Z331 79),(R Z4306 u86 86),(R Z7331 u58 58),(R u79 Z331 79)⟩,⟨(R u18 Z1290 18),(R (R Z5380 u36 36) u86 86),(R u18 Z1290 18),(R u18 Z1290 18)⟩,⟨Z2274,(R (R Z5816 u38 38) u102 102),Z2274,Z2274⟩,⟨Z3210,Z6594,Z3210,Z3210⟩⟩,⟨⟨(R u76 Z614 76),(R (R Z4789 u36 36) u86 86),(R Z7585 u116 116),(R u76 Z614 76)⟩,⟨Z1496,(R Z5521 u90 90),Z1496,Z1496⟩,⟨(R Z2502 u104 104),(R Z6014 u68 68),(R Z2502 u104 104),(R Z2502 u104 104)⟩,⟨Z3317,(R Z6735 u68 68),Z3317,Z3317⟩⟩,⟨⟨(R u79 Z743 79),(R Z4883 u106 106),Z7723,(R u79 Z743 79)⟩,⟨Z1712,(R (R Z5622 u38 38) u102 102),Z1712,Z1712⟩,⟨(R u113 Z2744 113),Z6162,(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3593,Z6886,Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R Z139 u68 68),Z3875,Z7102,(R Z139 u68 68)⟩,⟨(R u18 Z1094 18),Z5190,(R u18 Z1094 18),(R u18 Z1094 18)⟩,⟨Z2109,(R Z5763 u36 36),Z2109,Z2109⟩,⟨Z3071,Z6480,Z3071,Z3071⟩⟩,⟨⟨(R (R Z401 u68 68) u104 104),(R Z4474 u36 36),(R (R Z7396 u58 58) u116 116),(R (R Z401 u68 68) u104 104)⟩,⟨Z1366,(R (R Z5398 u86 86) u106 106),Z1366,Z1366⟩,⟨Z2328,(R Z5839 u106 106),Z2328,Z2328⟩,⟨Z3226,(R Z6627 u58 58),Z3226,Z3226⟩⟩,⟨⟨(R u79 Z658 79),(R (R (R Z4817 u38 38) u90 90) u102 102),(R (R Z7631 u58 58) u116 116),(R u79 Z658 79)⟩,⟨Z1513,(R (R (R (R Z5542 u36 36) u38 38) u90 90) u102 102),Z1513,Z1513⟩,⟨(R u113 Z2530 113),Z6052,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3372,(R (R Z6792 u58 58) u68 68),Z3372,Z3372⟩⟩,⟨⟨(R u15 Z762 15),Z4903,(R Z7762 u58 58),(R u15 Z762 15)⟩,⟨(R Z1789 u36 36),(R (R Z5654 u38 38) u102 102),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R Z2800 u102 102),Z6260,(R Z2800 u102 102),(R Z2800 u102 102)⟩,⟨Z3639,Z6930,Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u65 Z232 65),(R Z4010 u36 36),Z7120,(R u65 Z232 65)⟩,⟨Z1167,(R Z5340 u86 86),Z1167,Z1167⟩,⟨Z2151,(R Z5781 u36 36),Z2151,Z2151⟩,⟨(R Z3119 u116 116),Z6516,(R Z3119 u116 116),(R Z3119 u116 116)⟩⟩,⟨⟨Z469,(R Z4558 u36 36),(R Z7441 u116 116),Z469⟩,⟨Z1398,(R Z5416 u86 86),Z1398,Z1398⟩,⟨Z2355,Z5859,Z2355,Z2355⟩,⟨(R u127 Z3252 127),(R Z6680 u116 116),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨Z697,(R (R Z4850 u38 38) u102 102),(R Z7651 u58 58),Z697⟩,⟨(R Z1550 u86 86),(R (R Z5559 u90 90) u106 106),(R Z1550 u86 86),(R Z1550 u86 86)⟩,⟨(R u113 Z2573 113),Z6086,(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3488,(R (R Z6826 u68 68) u116 116),Z3488,Z3488⟩⟩,⟨⟨(R u18 Z881 18),(R Z5104 u90 90),Z7813,(R u18 Z881 18)⟩,⟨(R (R Z1868 u68 68) u116 116),(R (R (R Z5708 u36 36) u38 38) u102 102),(R (R Z1868 u68 68) u116 116),(R (R Z1868 u68 68) u116 116)⟩,⟨(R u127 Z2849 127),Z6306,(R u127 Z2849 127),(R u127 Z2849 127)⟩,⟨Z3697,(R Z6979 u116 116),Z3697,Z3697⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3713,Z6984,(R u1 Z7 1)⟩,⟨(R (R u18 (R Z888 u17 17) 18) u20 20),(R Z5114 u90 90),(R Z7836 u58 58),(R (R u18 (R Z888 u17 17) 18) u20 20)⟩,⟨Z1886,(R Z5713 u36 36),Z1886,Z1886⟩,⟨Z2860,Z6318,Z2860,Z2860⟩⟩,⟨⟨Z244,Z4038,(R Z7127 u58 58),Z244⟩,⟨(R u88 (R u84 Z1215 84) 88),(R Z5348 u86 86),(R u88 (R u84 Z1215 84) 88),(R u88 (R u84 Z1215 84) 88)⟩,⟨Z2189,(R Z5787 u36 36),Z2189,Z2189⟩,⟨Z3124,Z6526,Z3124,Z3124⟩⟩,⟨⟨(R Z483 u12 12),(R (R (R Z4594 u38 38) u102 102) u106 106),(R Z7452 u58 58),(R Z483 u12 12)⟩,⟨(R u84 Z1425 84),(R (R Z5424 u90 90) u106 106),(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨Z2367,Z5869,Z2367,Z2367⟩,⟨(R u127 Z3257 127),(R Z6687 u58 58),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z706,Z4855,Z7674,Z706⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5565 u90 90),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u49 Z2596 49),Z6095,(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3496,(R Z6834 u68 68),Z3496,Z3496⟩⟩⟩,⟨⟨⟨Z35,Z3764,(R Z7024 u116 116),Z35⟩,⟨Z969,(R (R (R Z5148 u36 36) u38 38) u102 102),Z969,Z969⟩,⟨(R u40 Z1978 40),(R Z5732 u106 106),(R u40 Z1978 40),(R u40 Z1978 40)⟩,⟨(R u113 Z2956 113),Z6410,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R (R Z297 u86 86) u102 102),(R Z4262 u86 86),(R Z7169 u58 58),(R (R Z297 u86 86) u102 102)⟩,⟨(R Z1260 u17 17),(R Z5369 u86 86),(R Z1260 u17 17),(R Z1260 u17 17)⟩,⟨Z2237,(R (R Z5804 u38 38) u102 102),Z2237,Z2237⟩,⟨Z3177,Z6562,Z3177,Z3177⟩⟩,⟨⟨(R u79 Z556 79),(R Z4758 u36 36),Z7567,(R u79 Z556 79)⟩,⟨Z1478,(R (R Z5479 u38 38) u102 102),Z1478,Z1478⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z5986 u68 68),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u127 Z3291 127),(R Z6715 u68 68),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨Z722,(R (R Z4871 u38 38) u102 102),(R Z7696 u58 58),Z722⟩,⟨(R u88 Z1649 88),(R Z5598 u36 36),(R u88 Z1649 88),(R u88 Z1649 88)⟩,⟨Z2700,Z6134,Z2700,Z2700⟩,⟨Z3557,(R (R Z6871 u68 68) u116 116),Z3557,Z3557⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3830,Z7058,(R u1 Z89 1)⟩,⟨(R Z1071 u86 86),Z5167,(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨(R u40 (R (R Z2053 u36 36) u38 38) 40),Z5752,(R u40 (R (R Z2053 u36 36) u38 38) 40),(R u40 (R (R Z2053 u36 36) u38 38) 40)⟩,⟨(R u63 Z3037 63),(R Z6446 u58 58),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u79 Z343 79),(R Z4378 u90 90),Z7351,(R u79 Z343 79)⟩,⟨(R u18 Z1302 18),(R (R (R Z5385 u38 38) u86 86) u102 102),(R u18 Z1302 18),(R u18 Z1302 18)⟩,⟨Z2285,(R Z5821 u106 106),Z2285,Z2285⟩,⟨Z3215,Z6608,Z3215,Z3215⟩⟩,⟨⟨(R u15 Z620 15),(R Z4796 u86 86),(R Z7596 u58 58),(R u15 Z620 15)⟩,⟨Z1502,(R Z5529 u90 90),Z1502,Z1502⟩,⟨(R u49 Z2510 49),(R Z6024 u68 68),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3324,(R Z6743 u68 68),Z3324,Z3324⟩⟩,⟨⟨(R u79 Z748 79),(R Z4888 u106 106),Z7728,(R u79 Z748 79)⟩,⟨(R Z1737 u38 38),(R Z5632 u106 106),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨Z2766,(R Z6168 u58 58),Z2766,Z2766⟩,⟨Z3614,(R Z6898 u116 116),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R (R (R Z167 u12 12) u20 20) u36 36),Z3884,Z7107,(R (R (R Z167 u12 12) u20 20) u36 36)⟩,⟨(R Z1150 u24 24),(R (R Z5327 u86 86) u90 90),(R Z1150 u24 24),(R Z1150 u24 24)⟩,⟨(R Z2133 u106 106),(R (R Z5769 u36 36) u106 106),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R Z3095 u58 58),(R Z6491 u58 58),(R Z3095 u58 58),(R Z3095 u58 58)⟩⟩,⟨⟨(R u65 Z434 65),Z4502,Z7424,(R u65 Z434 65)⟩,⟨Z1381,(R Z5404 u86 86),Z1381,Z1381⟩,⟨Z2341,(R Z5844 u106 106),Z2341,Z2341⟩,⟨(R u63 Z3233 63),(R Z6663 u116 116),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨Z676,(R Z4825 u90 90),Z7637,Z676⟩,⟨Z1518,(R (R Z5547 u36 36) u90 90),Z1518,Z1518⟩,⟨(R u113 Z2537 113),Z6062,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3417,(R Z6813 u68 68),Z3417,Z3417⟩⟩,⟨⟨(R u79 Z786 79),(R (R (R Z5079 u38 38) u86 86) u102 102),Z7770,(R u79 Z786 79)⟩,⟨Z1800,(R (R (R Z5663 u36 36) u38 38) u102 102),Z1800,Z1800⟩,⟨(R (R Z2805 u86 86) u102 102),Z6280,(R (R Z2805 u86 86) u102 102),(R (R Z2805 u86 86) u102 102)⟩,⟨Z3649,Z6937,Z3649,Z3649⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3719,(R Z6989 u116 116),(R u65 Z19 65)⟩,⟨Z935,Z5127,(R Z7842 u58 58),Z935⟩,⟨(R Z1893 u38 38),(R (R Z5717 u38 38) u102 102),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u88 Z2900 88),Z6330,(R u88 Z2900 88),(R u88 Z2900 88)⟩⟩,⟨⟨Z264,(R Z4134 u90 90),Z7135,Z264⟩,⟨(R u88 (R u84 Z1227 84) 88),(R (R (R Z5354 u38 38) u86 86) u102 102),(R u88 (R u84 Z1227 84) 88),(R u88 (R u84 Z1227 84) 88)⟩,⟨Z2212,(R (R Z5791 u38 38) u102 102),Z2212,Z2212⟩,⟨(R u63 Z3139 63),(R Z6532 u58 58),(R u63 Z3139 63),(R u63 Z3139 63)⟩⟩,⟨⟨(R (R Z510 u90 90) u106 106),(R (R Z4615 u38 38) u102 102),(R Z7467 u58 58),(R (R Z510 u90 90) u106 106)⟩,⟨(R u84 Z1429 84),Z5442,(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨Z2384,Z5918,Z2384,Z2384⟩,⟨(R u127 Z3261 127),Z6696,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨Z710,(R (R (R Z4859 u36 36) u38 38) u102 102),Z7680,Z710⟩,⟨(R u127 (R u79 Z1598 79) 127),(R (R Z5569 u90 90) u106 106),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u49 Z2610 49),(R Z6100 u58 58),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3506,(R (R Z6838 u58 58) u68 68),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3774,(R Z7028 u116 116),(R u1 Z39 1)⟩,⟨Z1025,(R Z5153 u36 36),Z1025,Z1025⟩,⟨Z2022,(R Z5736 u106 106),Z2022,Z2022⟩,⟨Z3002,Z6418,Z3002,Z3002⟩⟩,⟨⟨(R u15 Z305 15),(R Z4270 u86 86),Z7296,(R u15 Z305 15)⟩,⟨Z1280,(R (R (R (R Z5373 u36 36) u38 38) u86 86) u102 102),Z1280,Z1280⟩,⟨Z2242,(R (R Z5809 u38 38) u102 102),Z2242,Z2242⟩,⟨(R Z3199 u58 58),(R Z6567 u58 58),(R Z3199 u58 58),(R Z3199 u58 58)⟩⟩,⟨⟨(R u76 Z601 76),Z4763,Z7573,(R u76 Z601 76)⟩,⟨Z1482,(R Z5510 u90 90),Z1482,Z1482⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z5994 u68 68),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u127 Z3295 127),(R Z6720 u68 68),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨(R u15 Z728 15),(R (R Z4875 u38 38) u102 102),Z7707,(R u15 Z728 15)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5607,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2727 113),Z6146,(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3574,(R (R Z6878 u68 68) u116 116),Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3861,Z7071,(R u1 Z100 1)⟩,⟨(R u18 Z1081 18),(R Z5174 u106 106),(R u18 Z1081 18),(R u18 Z1081 18)⟩,⟨Z2087,(R (R (R Z5756 u36 36) u38 38) u102 102),Z2087,Z2087⟩,⟨(R u127 Z3051 127),Z6452,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨Z353,(R Z4418 u90 90),(R Z7361 u58 58),Z353⟩,⟨Z1343,(R (R (R Z5389 u38 38) u86 86) u102 102),Z1343,Z1343⟩,⟨(R Z2289 u106 106),Z5832,(R Z2289 u106 106),(R Z2289 u106 106)⟩,⟨Z3219,(R Z6618 u116 116),Z3219,Z3219⟩⟩,⟨⟨(R u15 Z634 15),Z4802,Z7623,(R u15 Z634 15)⟩,⟨Z1506,(R Z5534 u90 90),Z1506,Z1506⟩,⟨(R u49 Z2518 49),Z6030,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3328,(R Z6768 u68 68),Z3328,Z3328⟩⟩,⟨⟨(R u79 Z752 79),Z4894,(R Z7732 u58 58),(R u79 Z752 79)⟩,⟨(R Z1761 u102 102),Z5639,(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨Z2775,Z6246,Z2775,Z2775⟩,⟨Z3618,Z6919,Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u1 Z211 1),Z3927,Z7113,(R u1 Z211 1)⟩,⟨Z1155,(R (R (R (R Z5331 u38 38) u86 86) u90 90) u102 102),Z1155,Z1155⟩,⟨Z2138,(R Z5774 u36 36),Z2138,Z2138⟩,⟨Z3101,Z6498,Z3101,Z3101⟩⟩,⟨⟨(R u65 Z446 65),Z4522,Z7432,(R u65 Z446 65)⟩,⟨Z1388,(R Z5409 u86 86),Z1388,Z1388⟩,⟨Z2345,(R Z5849 u106 106),Z2345,Z2345⟩,⟨(R u63 Z3241 63),Z6668,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨Z690,(R Z4831 u106 106),Z7641,Z690⟩,⟨Z1529,(R (R (R (R Z5552 u38 38) u90 90) u102 102) u106 106),Z1529,Z1529⟩,⟨(R u49 Z2542 49),Z6070,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3454,(R Z6818 u68 68),Z3454,Z3454⟩⟩,⟨⟨(R u79 (R u76 Z790 76) 79),(R Z5084 u86 86),Z7792,(R u79 (R u76 Z790 76) 79)⟩,⟨Z1813,(R Z5671 u36 36),Z1813,Z1813⟩,⟨(R u63 Z2826 63),Z6288,(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3665,Z6944,Z3665,Z3665⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3739,(R Z6998 u116 116),(R u65 Z24 65)⟩,⟨(R (R Z940 u17 17) u20 20),(R Z5138 u36 36),(R Z7848 u58 58),(R (R Z940 u17 17) u20 20)⟩,⟨Z1912,(R (R Z5721 u38 38) u102 102),Z1912,Z1912⟩,⟨(R u49 Z2932 49),(R Z6338 u116 116),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R Z271 u38 38),(R (R Z4154 u38 38) u102 102),Z7159,(R Z271 u38 38)⟩,⟨Z1236,(R Z5360 u86 86),Z1236,Z1236⟩,⟨Z2218,(R (R Z5795 u38 38) u102 102),Z2218,Z2218⟩,⟨(R u127 Z3153 127),Z6539,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u15 Z531 15),Z4694,Z7479,(R u15 Z531 15)⟩,⟨(R u76 Z1439 76),(R (R (R Z5464 u36 36) u38 38) u102 102),(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨(R Z2397 u106 106),(R Z5958 u68 68),(R Z2397 u106 106),(R Z2397 u106 106)⟩,⟨(R u63 Z3266 63),(R Z6704 u116 116),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨Z714,(R Z4863 u36 36),(R Z7685 u116 116),Z714⟩,⟨(R Z1628 u24 24),(R Z5577 u90 90),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u113 Z2635 113),Z6112,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3528,(R Z6846 u68 68),Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z43 1) 18),Z3799,Z7032,(R u18 (R u1 Z43 1) 18)⟩,⟨Z1038,(R (R Z5157 u38 38) u102 102),Z1038,Z1038⟩,⟨(R Z2028 u104 104),Z5741,(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R (R Z3015 u90 90) u106 106),Z6430,(R (R Z3015 u90 90) u106 106),(R (R Z3015 u90 90) u106 106)⟩⟩,⟨⟨(R u15 Z317 15),(R Z4294 u86 86),Z7322,(R u15 Z317 15)⟩,⟨(R Z1286 u90 90),(R (R Z5377 u36 36) u86 86),(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨Z2254,(R (R Z5813 u38 38) u102 102),Z2254,Z2254⟩,⟨(R Z3203 u58 58),Z6584,(R Z3203 u58 58),(R Z3203 u58 58)⟩⟩,⟨⟨(R u76 Z610 76),(R (R Z4785 u86 86) u90 90),Z7578,(R u76 Z610 76)⟩,⟨Z1493,(R Z5517 u90 90),Z1493,Z1493⟩,⟨Z2492,(R Z6008 u68 68),Z2492,Z2492⟩,⟨(R u127 Z3299 127),(R (R Z6728 u68 68) u116 116),(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩,⟨⟨(R u15 Z737 15),Z4879,Z7718,(R u15 Z737 15)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5615 u36 36),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2738 113),Z6156,(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3585,(R (R (R Z6882 u58 58) u68 68) u116 116),Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3868,Z7096,(R u65 Z128 65)⟩,⟨Z1085,Z5184,Z1085,Z1085⟩,⟨Z2105,(R (R (R Z5760 u36 36) u38 38) u102 102),Z2105,Z2105⟩,⟨(R u127 Z3062 127),Z6462,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R Z374 u24 24),Z4450,Z7393,(R Z374 u24 24)⟩,⟨Z1362,(R Z5395 u86 86),Z1362,Z1362⟩,⟨Z2319,Z5836,Z2319,Z2319⟩,⟨Z3223,Z6623,Z3223,Z3223⟩⟩,⟨⟨(R u79 Z648 79),(R Z4814 u90 90),Z7628,(R u79 Z648 79)⟩,⟨Z1510,(R Z5538 u90 90),Z1510,Z1510⟩,⟨(R u113 Z2527 113),Z6042,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3355,(R Z6783 u68 68),Z3355,Z3355⟩⟩,⟨⟨(R u79 Z757 79),Z4900,Z7759,(R u79 Z757 79)⟩,⟨Z1783,Z5650,Z1783,Z1783⟩,⟨(R Z2779 u38 38),Z6254,(R Z2779 u38 38),(R Z2779 u38 38)⟩,⟨Z3633,Z6927,Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3998,(R Z7117 u58 58),(R u65 Z225 65)⟩,⟨(R u88 Z1161 88),(R (R Z5336 u86 86) u90 90),(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨Z2145,(R Z5778 u36 36),Z2145,Z2145⟩,⟨Z3113,Z6510,Z3113,Z3113⟩⟩,⟨⟨(R u65 Z452 65),Z4550,Z7438,(R u65 Z452 65)⟩,⟨Z1393,(R Z5413 u86 86),Z1393,Z1393⟩,⟨Z2351,Z5855,Z2351,Z2351⟩,⟨(R u127 Z3249 127),Z6674,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨Z694,Z4838,Z7648,Z694⟩,⟨(R (R Z1547 u86 86) u90 90),(R (R (R Z5556 u38 38) u90 90) u102 102),(R (R Z1547 u86 86) u90 90),(R (R Z1547 u86 86) u90 90)⟩,⟨(R u49 (R u18 Z2548 18) 49),Z6080,(R u49 (R u18 Z2548 18) 49),(R u49 (R u18 Z2548 18) 49)⟩,⟨Z3462,(R Z6823 u68 68),Z3462,Z3462⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R (R Z5093 u38 38) u102 102),Z7804,(R u113 (R u65 Z853 65) 113)⟩,⟨Z1846,(R (R Z5678 u38 38) u102 102),Z1846,Z1846⟩,⟨(R u127 Z2841 127),Z6298,(R u127 Z2841 127),(R u127 Z2841 127)⟩,⟨Z3691,(R Z6970 u58 58),Z3691,Z3691⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3759,(R Z7008 u58 58),(R u65 Z29 65)⟩,⟨(R u84 Z950 84),Z5143,(R (R Z7852 u58 58) u116 116),(R u84 Z950 84)⟩,⟨(R Z1920 u102 102),(R Z5725 u106 106),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u113 Z2947 113),(R Z6346 u58 58),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨Z284,Z4182,Z7163,Z284⟩,⟨Z1242,(R Z5365 u86 86),Z1242,Z1242⟩,⟨Z2225,(R (R (R Z5799 u38 38) u102 102) u106 106),Z2225,Z2225⟩,⟨(R u127 Z3164 127),Z6556,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u79 (R u76 Z545 76) 79),Z4711,(R Z7485 u58 58),(R u79 (R u76 Z545 76) 79)⟩,⟨Z1468,(R (R Z5473 u38 38) u102 102),Z1468,Z1468⟩,⟨Z2401,(R Z5970 u68 68),Z2401,Z2401⟩,⟨(R u63 Z3270 63),(R Z6710 u58 58),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨Z718,(R Z4867 u36 36),Z7692,Z718⟩,⟨(R u88 Z1643 88),(R Z5583 u90 90),(R u88 Z1643 88),(R u88 Z1643 88)⟩,⟨(R (R Z2670 u20 20) u36 36),Z6126,(R (R Z2670 u20 20) u36 36),(R (R Z2670 u20 20) u36 36)⟩,⟨Z3540,(R (R Z6855 u58 58) u68 68),Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3813,(R Z7036 u58 58),(R u65 Z68 65)⟩,⟨Z1064,(R (R Z5161 u38 38) u102 102),Z1064,Z1064⟩,⟨(R u40 Z2040 40),Z5747,(R u40 Z2040 40),(R u40 Z2040 40)⟩,⟨(R u63 Z3019 63),(R Z6438 u116 116),(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨(R u79 Z334 79),(R Z4308 u86 86),Z7338,(R u79 Z334 79)⟩,⟨(R u18 Z1293 18),(R (R Z5381 u36 36) u86 86),(R u18 Z1293 18),(R u18 Z1293 18)⟩,⟨(R u76 Z2275 76),(R Z5817 u106 106),(R u76 Z2275 76),(R u76 Z2275 76)⟩,⟨Z3211,Z6596,Z3211,Z3211⟩⟩,⟨⟨(R u76 (R Z615 u68 68) 76),(R (R (R Z4790 u38 38) u86 86) u102 102),Z7586,(R u76 (R Z615 u68 68) 76)⟩,⟨Z1497,(R (R Z5522 u36 36) u90 90),Z1497,Z1497⟩,⟨Z2503,(R Z6016 u68 68),Z2503,Z2503⟩,⟨Z3318,(R Z6736 u68 68),Z3318,Z3318⟩⟩,⟨⟨(R u79 Z744 79),(R Z4884 u106 106),(R Z7724 u116 116),(R u79 Z744 79)⟩,⟨(R (R Z1733 u36 36) u38 38),(R Z5625 u106 106),(R (R Z1733 u36 36) u38 38),(R (R Z1733 u36 36) u38 38)⟩,⟨(R u113 Z2745 113),Z6163,(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3595,Z6889,Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R (R Z162 u12 12) u20 20),Z3879,Z7103,(R (R Z162 u12 12) u20 20)⟩,⟨(R u18 Z1095 18),(R (R Z5313 u86 86) u90 90),(R u18 Z1095 18),(R u18 Z1095 18)⟩,⟨Z2122,(R Z5764 u36 36),Z2122,Z2122⟩,⟨Z3091,(R Z6482 u116 116),Z3091,Z3091⟩⟩,⟨⟨Z406,(R (R Z4478 u38 38) u102 102),(R Z7397 u58 58),Z406⟩,⟨Z1369,(R (R Z5399 u86 86) u106 106),Z1369,Z1369⟩,⟨Z2329,(R Z5840 u106 106),Z2329,Z2329⟩,⟨Z3227,(R Z6628 u58 58),Z3227,Z3227⟩⟩,⟨⟨(R u79 Z659 79),(R Z4818 u90 90),(R Z7632 u58 58),(R u79 Z659 79)⟩,⟨Z1514,(R (R Z5543 u36 36) u90 90),Z1514,Z1514⟩,⟨(R u113 Z2531 113),Z6054,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3375,(R Z6806 u68 68),Z3375,Z3375⟩⟩,⟨⟨(R u15 Z766 15),(R (R Z5074 u86 86) u90 90),(R Z7765 u58 58),(R u15 Z766 15)⟩,⟨Z1796,(R Z5656 u106 106),Z1796,Z1796⟩,⟨(R Z2801 u86 86),Z6264,(R Z2801 u86 86),(R Z2801 u86 86)⟩,⟨Z3641,(R Z6931 u58 58),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u65 Z233 65),(R Z4011 u36 36),Z7123,(R u65 Z233 65)⟩,⟨Z1171,(R Z5341 u86 86),Z1171,Z1171⟩,⟨Z2154,(R Z5783 u36 36),Z2154,Z2154⟩,⟨Z3120,Z6518,Z3120,Z3120⟩⟩,⟨⟨Z477,(R (R Z4562 u36 36) u106 106),Z7442,Z477⟩,⟨Z1401,(R Z5419 u90 90),Z1401,Z1401⟩,⟨Z2358,Z5863,Z2358,Z2358⟩,⟨(R u127 Z3253 127),Z6682,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨Z702,Z4851,Z7655,Z702⟩,⟨(R (R Z1551 u86 86) u90 90),(R Z5560 u90 90),(R (R Z1551 u86 86) u90 90),(R (R Z1551 u86 86) u90 90)⟩,⟨(R u113 Z2575 113),Z6088,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3489,(R Z6827 u68 68),Z3489,Z3489⟩⟩,⟨⟨(R u18 Z882 18),(R (R Z5105 u36 36) u90 90),(R Z7815 u116 116),(R u18 Z882 18)⟩,⟨(R (R (R Z1869 u68 68) u104 104) u116 116),(R Z5709 u36 36),(R (R (R Z1869 u68 68) u104 104) u116 116),(R (R (R Z1869 u68 68) u104 104) u116 116)⟩,⟨(R u127 Z2850 127),Z6308,(R u127 Z2850 127),(R u127 Z2850 127)⟩,⟨Z3701,Z6980,Z3701,Z3701⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37277 ok37277)
