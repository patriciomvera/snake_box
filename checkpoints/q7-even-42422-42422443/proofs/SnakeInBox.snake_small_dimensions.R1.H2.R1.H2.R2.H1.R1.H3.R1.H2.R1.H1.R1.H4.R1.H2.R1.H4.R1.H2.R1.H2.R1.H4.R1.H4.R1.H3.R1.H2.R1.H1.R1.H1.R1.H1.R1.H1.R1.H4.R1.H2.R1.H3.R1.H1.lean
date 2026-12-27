import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H3_R1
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
private def s28173 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3473755) (lf 134153975529546) (lf 57349)) (node (lf 12282306727) (lf 123152819290128) (lf 12282306727) (lf 12282306727)) (node (lf 99740291179273090748661770) (lf 119854284357708) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 138554371817644) (lf 7231970430594467725324) (lf 138554371817644) (lf 138554371817644))) (node (node (lf 109962438189188) (lf 10939662360) (lf 109962438189188) (lf 109962438189188)) (node (lf 16040386703) (lf 756690502795198492) (lf 16040386703) (lf 16040386703)) (node (lf 53331750395921) (lf 1062926485121916940) (lf 53331750395921) (lf 53331750395921)) (node (lf 136905775554745) (lf 8117504222524730900500) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 46732801155093) (lf 113260637093966) (lf 46732801155093) (lf 46732801155093)) (node (lf 1107986675685277862) (lf 94563100688428) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 120410684874907) (lf 1004418178241675324) (lf 120410684874907) (lf 120410684874907)) (node (lf 2105591) (lf 101166210285606) (lf 2105591) (lf 2105591))) (node (node (lf 121506840682637) (lf 900814488306286608) (lf 121506840682637) (lf 121506840682637)) (node (lf 139100905906333) (lf 136347495825460) (lf 139100905906333) (lf 139100905906333)) (node (lf 942181) (lf 1098953083654012936) (lf 942181) (lf 942181)) (node (lf 3211559) (lf 114361557975096) (lf 3211559) (lf 3211559)))) (node (node (node (lf 1597579) (lf 3285391) (lf 134156257230956) (lf 1597579)) (node (lf 3825541129) (lf 92364614205464) (lf 3825541129) (lf 3825541129)) (node (lf 59928551710789) (lf 8265123242996786741326) (lf 59928551710789) (lf 59928551710789)) (node (lf 16577896691) (lf 8117504218126684389388) (lf 16577896691) (lf 16577896691))) (node (node (lf 1155085) (lf 900814494413422636) (lf 1155085) (lf 1155085)) (node (lf 92487031301390908245950482) (lf 1134992876326256668) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 102158438020456222141603906) (lf 1099000914557960212) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 16846315707) (lf 936842186350477348) (lf 16846315707) (lf 16846315707))) (node (node (lf 12282159239) (lf 117658683834454) (lf 12282159239) (lf 12282159239)) (node (lf 8120639541) (lf 1008900880974053420) (lf 8120639541) (lf 8120639541)) (node (lf 51133398229021) (lf 936859779543466058) (lf 51133398229021) (lf 51133398229021)) (node (lf 8658034785) (lf 8707800044979138199594) (lf 8658034785) (lf 8658034785))) (node (node (lf 221207) (lf 119852807651344) (lf 221207) (lf 221207)) (node (lf 1613893) (lf 102262098198586) (lf 1613893) (lf 1613893)) (node (lf 7315693605) (lf 7231970428395444469768) (lf 7315693605) (lf 7315693605)) (node (lf 3506487) (lf 8707746011679214305340) (lf 3506487) (lf 3506487)))) (node (node (node (lf 10000343173) (lf 3416479) (lf 10000343173) (lf 10000343173)) (node (lf 4094009387) (lf 136347495333912) (lf 4094009387) (lf 4094009387)) (node (lf 100948774286038799349235726) (lf 138546787516500) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 112434676557187077582389300) (lf 1098959680723779604) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 94568470126724) (lf 13087146036) (lf 94568470126724) (lf 94568470126724)) (node (lf 29140480991253) (lf 7896134290838605381660) (lf 29140480991253) (lf 29140480991253)) (node (lf 51132995624981) (lf 1004400584578973734) (lf 51132995624981) (lf 51132995624981)) (node (lf 139105067245789) (lf 1062950674377408548) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 12550643867) (lf 109955994812432) (lf 12550643867) (lf 12550643867)) (node (lf 67623924949035) (lf 100063074762804) (lf 67623924949035) (lf 67623924949035)) (node (lf 139103322218653) (lf 1099000918718709842) (lf 139103322218653) (lf 139103322218653)) (node (lf 3178761) (lf 9002893911361545863218) (lf 3178761) (lf 3178761))) (node (node (lf 999887088542466190) (lf 963880277192015888) (lf 999887088542466190) (lf 999887088542466190)) (node (lf 98531217821732469624815622) (lf 927851481917931592) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 15503794345) (lf 9003074032256896827400) (lf 15503794345) (lf 15503794345)) (node (lf 3227973) (lf 108864805060676) (lf 3227973) (lf 3227973)))) (node (node (node (lf 11208417415) (lf 109964249595920) (lf 11208417415) (lf 11208417415)) (node (lf 59927477723173) (lf 7516815384) (lf 59927477723173) (lf 59927477723173)) (node (lf 8781650092016033906830) (lf 945830694914506760) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16712130791) (lf 8117396136133673811988) (lf 16712130791) (lf 16712130791))) (node (node (lf 3422724115) (lf 109964249694280) (lf 3422724115) (lf 3422724115)) (node (lf 93091568025198314593222676) (lf 92366493351976) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 999917328870719638) (lf 1004411580500721714) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 9445872513900345131196) (lf 936859778536783908) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 85835946946058649289785356) (lf 85769423388688) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 4094124085) (lf 123151745384500) (lf 4094124085) (lf 4094124085)) (node (lf 1843297) (lf 666607514057605128) (lf 1843297) (lf 1843297)) (node (lf 3391773) (lf 7453367412465659838520) (lf 3391773) (lf 3391773))) (node (node (lf 417827) (lf 981897974504865808) (lf 417827) (lf 417827)) (node (lf 44535120437257) (lf 1008919572671742028) (lf 44535120437257) (lf 44535120437257)) (node (lf 16846250187) (lf 6789167508031340363788) (lf 16846250187) (lf 16846250187)) (node (lf 3408207) (lf 9003002007648207601732) (lf 3408207) (lf 3408207))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3318163) (lf 120960238452816) (lf 77978150488493595035746308)) (node (lf 12282290311) (lf 756690501989793816) (lf 12282290311) (lf 12282290311)) (node (lf 120410416439435) (lf 1135030259721961548) (lf 120410416439435) (lf 120410416439435)) (node (lf 16040943823) (lf 8707709956493916209164) (lf 16040943823) (lf 16040943823))) (node (node (lf 5033271307) (lf 107212853313564) (lf 5033271307) (lf 5033271307)) (node (lf 15973269646) (lf 774704901304713244) (lf 15973269646) (lf 15973269646)) (node (lf 62127843385361) (lf 1004400583371014164) (lf 62127843385361) (lf 62127843385361)) (node (lf 16712114361) (lf 9002956945263654748180) (lf 16712114361) (lf 16712114361))) (node (node (lf 85771907383428) (lf 113260637323342) (lf 85771907383428) (lf 85771907383428)) (node (lf 1515577) (lf 1008900880973856812) (lf 1515577) (lf 1515577)) (node (lf 9224371956933029675162) (lf 909834883244310596) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 2056431) (lf 108862791794726) (lf 2056431) (lf 2056431))) (node (node (lf 121508719730837) (lf 963864884028997648) (lf 121508719730837) (lf 121508719730837)) (node (lf 138551150084252) (lf 100061195894838) (lf 138551150084252) (lf 138551150084252)) (node (lf 1925351) (lf 93467615510536) (lf 1925351) (lf 1925351)) (node (lf 3195179) (lf 115461069619256) (lf 3195179) (lf 3195179)))) (node (node (node (lf 1089541) (lf 3277173) (lf 1089541) (lf 1089541)) (node (lf 101166412513416) (lf 819749693805658136) (lf 101166412513416) (lf 101166412513416)) (node (lf 59928551710733) (lf 1008919573745631310) (lf 59928551710733) (lf 59928551710733)) (node (lf 16577880275) (lf 129751768203276) (lf 16577880275) (lf 16577880275))) (node (node (lf 42334217805837) (lf 927848737165393964) (lf 42334217805837) (lf 42334217805837)) (node (lf 133603213598867) (lf 837755300114546716) (lf 133603213598867) (lf 133603213598867)) (node (lf 102158438020456222074355730) (lf 122608834625572) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 2072701) (lf 846774590507466788) (lf 2072701) (lf 2072701))) (node (node (lf 31337759285257) (lf 119859854573658) (lf 31337759285257) (lf 31337759285257)) (node (lf 8120639529) (lf 9150512896649229615148) (lf 8120639529) (lf 8120639529)) (node (lf 53332555767837) (lf 14966931530) (lf 53332555767837) (lf 53332555767837)) (node (lf 1056865) (lf 7305739413381651562546) (lf 1056865) (lf 1056865))) (node (node (lf 778263) (lf 138546787024912) (lf 778263) (lf 778263)) (node (lf 97926681079912863791333380) (lf 102262098264122) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 6912794663) (lf 9002857859474782650376) (lf 6912794663) (lf 6912794663)) (node (lf 3440955) (lf 9002902924058358759484) (lf 3440955) (lf 3440955)))) (node (node (node (lf 13221666949) (lf 3383707) (lf 13221666949) (lf 13221666949)) (node (lf 24741897609229) (lf 100063074762776) (lf 24741897609229) (lf 24741897609229)) (node (lf 114912858300615) (lf 9298140915524447191126) (lf 114912858300615) (lf 114912858300615)) (node (lf 138555110105330) (lf 6936777493816350752788) (lf 138555110105330) (lf 138555110105330))) (node (node (lf 13892706443) (lf 927841589735833654) (lf 13892706443) (lf 13892706443)) (node (lf 33538930286613) (lf 981870486714220572) (lf 33538930286613) (lf 33538930286613)) (node (lf 64327672045637) (lf 11140849702) (lf 64327672045637) (lf 64327672045637)) (node (lf 139105067049149) (lf 12616957988) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 12550627467) (lf 123151744958480) (lf 12550627467) (lf 12550627467)) (node (lf 11585104750433446215706) (lf 102260219002932) (lf 11585104750433446215706) (lf 11585104750433446215706)) (node (lf 1135030266232520860) (lf 15839518828) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 3195149) (lf 114361155321906) (lf 3195149) (lf 3195149))) (node (node (lf 6509830173) (lf 1117002666804314128) (lf 6509830173) (lf 6509830173)) (node (lf 127008023060679) (lf 8043744296414825070664) (lf 127008023060679) (lf 127008023060679)) (node (lf 15436677288) (lf 7453151215494289850380) (lf 15436677288) (lf 15436677288)) (node (lf 3162439) (lf 8707773037675025088580) (lf 3162439) (lf 3162439)))) (node (node (node (lf 1122313) (lf 10939432976) (lf 1122313) (lf 1122313)) (node (lf 130304812884139) (lf 981897974504865816) (lf 130304812884139) (lf 130304812884139)) (node (lf 62127843434573) (lf 666609717040283660) (lf 62127843434573) (lf 62127843434573)) (node (lf 16577880247) (lf 103364025614356) (lf 16577880247) (lf 16577880247))) (node (node (lf 10403094675) (lf 109964249923656) (lf 10403094675) (lf 10403094675)) (node (lf 65424633258023) (lf 927833887450169384) (lf 65424633258023) (lf 65424633258023)) (node (lf 1794139) (lf 14966734898) (lf 1794139) (lf 1794139)) (node (lf 9445872510601273245884) (lf 13959299108) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 85837127663780156267462668) (lf 837761893560287248) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 33539064504349) (lf 1008919572671742004) (lf 33539064504349) (lf 33539064504349)) (node (lf 106390194929471084095471648) (lf 7231790284410349322248) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 3359007) (lf 8117450199120411656248) (lf 3359007) (lf 3359007))) (node (node (lf 29140078370853) (lf 1135020364117164048) (lf 29140078370853) (lf 29140078370853)) (node (lf 14027399367) (lf 117653516222540) (lf 14027399367) (lf 14027399367)) (node (lf 1941613) (lf 8707628891700623392780) (lf 1941613) (lf 1941613)) (node (lf 3539279) (lf 114362497499206) (lf 3539279) (lf 3539279))))) (node (node (node (node (lf 1335429) (lf 3473761) (lf 9003002014245277368400) (lf 1335429)) (node (lf 31338833174565) (lf 85767007469592) (lf 31338833174565) (lf 31338833174565)) (node (lf 1053955576127045770) (lf 963883575726997582) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 1958095) (lf 8117450174931155845132) (lf 1958095) (lf 1958095))) (node (node (lf 10403029131) (lf 963859940924637212) (lf 10403029131) (lf 10403029131)) (node (lf 925741) (lf 774704905331245084) (lf 925741) (lf 925741)) (node (lf 123159329751240) (lf 1004411578487455764) (lf 123159329751240) (lf 123159329751240)) (node (lf 8389615707) (lf 9003001981259928535060) (lf 8389615707) (lf 8389615707))) (node (node (lf 85771907383428) (lf 119859854393428) (lf 85771907383428) (lf 85771907383428)) (node (lf 3825655849) (lf 819749697698054188) (lf 3825655849) (lf 3825655849)) (node (lf 53332555817045) (lf 13154115652) (lf 53332555817045) (lf 53332555817045)) (node (lf 1958111) (lf 101166478721066) (lf 1958111) (lf 1958111))) (node (node (lf 8117414157133615939732) (lf 1135001672419213328) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 565315) (lf 8265069186607118663734) (lf 565315) (lf 565315)) (node (lf 1990891) (lf 8707664918298619166728) (lf 1990891) (lf 1990891)) (node (lf 3244337) (lf 134152767569976) (lf 3244337) (lf 3244337)))) (node (node (node (lf 4630585349) (lf 3424633) (lf 4630585349) (lf 4630585349)) (node (lf 12550774955) (lf 1116987273641295896) (lf 12550774955) (lf 12550774955)) (node (lf 59929625501773) (lf 1135020364117442638) (lf 59929625501773) (lf 59929625501773)) (node (lf 16309182643) (lf 747678904554389524) (lf 16309182643) (lf 16309182643))) (node (node (lf 81000834017453136398098436) (lf 107213927350316) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 1089973376418857106) (lf 900805694897848348) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 133605361344659) (lf 115455096930340) (lf 133605361344659) (lf 133605361344659)) (node (lf 68727329366077) (lf 1062947375842476068) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 10330428900450345598984) (lf 1135030264486920288) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 12416630952) (lf 8265123224305089069100) (lf 12416630952) (lf 12416630952)) (node (lf 68725718556749) (lf 1099000918181838922) (lf 68725718556749) (lf 68725718556749)) (node (lf 3162371) (lf 8117396152626348228658) (lf 3162371) (lf 3162371))) (node (node (lf 1319055) (lf 100063074762768) (lf 1319055) (lf 1319055)) (node (lf 109964384813188) (lf 1135009369001164858) (lf 109964384813188) (lf 109964384813188)) (node (lf 1892519) (lf 111059801817096) (lf 1892519) (lf 1892519)) (node (lf 3375425) (lf 114361826410556) (lf 3375425) (lf 3375425)))) (node (node (node (lf 2617368583) (lf 89620666875920) (lf 2617368583) (lf 2617368583)) (node (lf 59926403964941) (lf 109956800512024) (lf 59926403964941) (lf 59926403964941)) (node (lf 114912858267791) (lf 1117010363386036310) (lf 114912858267791) (lf 114912858267791)) (node (lf 16913465589) (lf 8707664924895688933396) (lf 16913465589) (lf 16913465589))) (node (node (lf 1140973581) (lf 900827140340645946) (lf 1140973581) (lf 1140973581)) (node (lf 64325255864341) (lf 8043744272225569259548) (lf 64325255864341) (lf 64325255864341)) (node (lf 12544308438262509764628) (lf 1004413778987139114) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 141304224653533) (lf 909834881834975268) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 15944730714125) (lf 756690501989793808) (lf 15944730714125) (lf 15944730714125)) (node (lf 103916399583387) (lf 109956263641140) (lf 103916399583387) (lf 103916399583387)) (node (lf 794719) (lf 5460866824533992112136) (lf 794719) (lf 794719)) (node (lf 3457297) (lf 134152364916786) (lf 3457297) (lf 3457297))) (node (node (lf 270353) (lf 117653516156944) (lf 270353) (lf 270353)) (node (lf 7896134315035445444742) (lf 981894677446475848) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 7315742763) (lf 765688905285795852) (lf 7315742763) (lf 7315742763)) (node (lf 3293511) (lf 9002947964452679057476) (lf 3293511) (lf 3293511)))) (node (node (node (lf 79791760605864921497911300) (lf 123156241842192) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 129754989961386) (lf 7516880920) (lf 129754989961386) (lf 129754989961386)) (node (lf 44535523123217) (lf 828739303625916428) (lf 44535523123217) (lf 44535523123217)) (node (lf 9150697582724241866934) (lf 107762072190996) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 14161207443) (lf 13086916684) (lf 14161207443) (lf 14161207443)) (node (lf 11437512781245968597014) (lf 927833889731887144) (lf 11437512781245968597014) (lf 11437512781245968597014)) (node (lf 104576584825608357357961242) (lf 1004406083345154104) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 1056863) (lf 14093533220) (lf 1056863) (lf 1056863))) (node (node (lf 121506572230805) (lf 92364614205456) (lf 121506572230805) (lf 121506572230805)) (node (lf 4094074909) (lf 123151745450036) (lf 4094074909) (lf 4094074909)) (node (lf 141302345474209) (lf 801715503818375176) (lf 141302345474209) (lf 141302345474209)) (node (lf 3522847) (lf 108863999754296) (lf 3522847) (lf 3522847))) (node (node (lf 88255274414891845003001860) (lf 138546787287056) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 14027399305) (lf 136347495596108) (lf 14027399305) (lf 14027399305)) (node (lf 62129722466349) (lf 7231952416195958210572) (lf 62129722466349) (lf 62129722466349)) (node (lf 3424597) (lf 129755660517446) (lf 3424597) (lf 3424597))))) (node (node (node (node (lf 1335431) (lf 3162467) (lf 134154512400466) (lf 1335431)) (node (lf 31338833174537) (lf 85769423388696) (lf 31338833174537) (lf 31338833174537)) (node (lf 51132727140427) (lf 8043744299713359953998) (lf 51132727140427) (lf 51132727140427)) (node (lf 7852679251) (lf 111060070252556) (lf 7852679251) (lf 7852679251))) (node (node (lf 13624270987) (lf 107213658423336) (lf 13624270987) (lf 13624270987)) (node (lf 925713) (lf 85767544537116) (lf 925713) (lf 925713)) (node (lf 15034097864) (lf 1004418175557320724) (lf 15034097864) (lf 15034097864)) (node (lf 16980599019) (lf 828755793682972708) (lf 16980599019) (lf 16980599019))) (node (node (lf 5838675991) (lf 136352529055828) (lf 5838675991) (lf 5838675991)) (node (lf 66524279136297) (lf 8265042159511796252716) (lf 66524279136297) (lf 66524279136297)) (node (lf 51133398294605) (lf 1004418178912763974) (lf 51133398294605) (lf 51133398294605)) (node (lf 8658067569) (lf 107763548586026) (lf 8658067569) (lf 8658067569))) (node (node (lf 270363) (lf 5100699664) (lf 270363) (lf 270363)) (node (lf 1614019) (lf 900822187572265018) (lf 1614019) (lf 1614019)) (node (lf 1990819) (lf 7674674271766769500168) (lf 1990819) (lf 1990819)) (node (lf 3424565) (lf 7305793462074738245692) (lf 3424565) (lf 3424565)))) (node (node (node (lf 2483200005) (lf 3187075) (lf 2483200005) (lf 2483200005)) (node (lf 12550758539) (lf 113254932578328) (lf 12550758539) (lf 12550758539)) (node (lf 51132458639373) (lf 1008926169741606996) (lf 51132458639373) (lf 51132458639373)) (node (lf 68727597867061) (lf 882786895388770324) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 85771370446980) (lf 113262784528436) (lf 85771370446980) (lf 85771370446980)) (node (lf 64325255864371) (lf 1008892084881031196) (lf 64325255864371) (lf 64325255864371)) (node (lf 1089990970752647314) (lf 120952655151140) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 114852675792889672121417788) (lf 909828284765110308) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 6107144219) (lf 92361661284368) (lf 6107144219) (lf 6107144219)) (node (lf 16644513960) (lf 1116987273641852972) (lf 16644513960) (lf 16644513960)) (node (lf 105181121531399715726983244) (lf 14093639762) (lf 105181121531399715726983244) (lf 105181121531399715726983244)) (node (lf 3285391) (lf 103366038880306) (lf 3285391) (lf 3285391))) (node (node (lf 1826971) (lf 1135009369000722448) (lf 1826971) (lf 1826971)) (node (lf 47834058006599) (lf 109958679593032) (lf 47834058006599) (lf 47834058006599)) (node (lf 16577781927) (lf 115457848393736) (lf 16577781927) (lf 16577781927)) (node (lf 3522881) (lf 115461338054716) (lf 3522881) (lf 3522881)))) (node (node (node (lf 11208302727) (lf 10939170832) (lf 11208302727) (lf 11208302727)) (node (lf 4094009357) (lf 5637767192) (lf 4094009357) (lf 4094009357)) (node (lf 8781650092566125297862) (lf 1117015860944175200) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 8121147479) (lf 7453313349478921994260) (lf 8121147479) (lf 8121147479))) (node (node (lf 5435957261) (lf 102265521045562) (lf 5435957261) (lf 5435957261)) (node (lf 64324987297813) (lf 819747494782468136) (lf 64324987297813) (lf 64324987297813)) (node (lf 135804116164807) (lf 11409285162) (lf 135804116164807) (lf 135804116164807)) (node (lf 139104664527037) (lf 1098986069003108388) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 33537050976269) (lf 85767007469584) (lf 33537050976269) (lf 33537050976269)) (node (lf 1126003273486450842) (lf 109958679560244) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 1843423) (lf 6936606350433440595976) (lf 1843423) (lf 1843423)) (node (lf 3375385) (lf 103366441533496) (lf 3375385) (lf 3375385))) (node (node (lf 15033704604) (lf 136347495530512) (lf 15033704604) (lf 15033704604)) (node (lf 1646665) (lf 1135017065582559304) (lf 1646665) (lf 1646665)) (node (lf 15906726091) (lf 909804095509135372) (lf 15906726091) (lf 15906726091)) (node (lf 3244363) (lf 120959433146436) (lf 3244363) (lf 3244363)))) (node (node (node (lf 92368171745412) (lf 138549404860432) (lf 92368171745412) (lf 92368171745412)) (node (lf 129754989961356) (lf 123152819290136) (lf 129754989961356) (lf 129754989961356)) (node (lf 53331750395977) (lf 1004418175020449804) (lf 53331750395977) (lf 53331750395977)) (node (lf 1693419988264583224) (lf 108861583835156) (lf 1693419988264583224) (lf 1693419988264583224))) (node (node (lf 7748434236364146507923) (lf 119859854393420) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 100617327796375) (lf 1008898683024703528) (lf 100617327796375) (lf 100617327796375)) (node (lf 121510733439131) (lf 14966784056) (lf 121510733439131) (lf 121510733439131)) (node (lf 974959) (lf 16375513124) (lf 974959) (lf 974959))) (node (node (lf 88521223348365) (lf 1116985074618007568) (lf 88521223348365) (lf 88521223348365)) (node (lf 68723570810909) (lf 1008923970718318644) (lf 68723570810909) (lf 68723570810909)) (node (lf 9445746397716005126304) (lf 891787497707962376) (lf 9445746397716005126304) (lf 9445746397716005126304)) (node (lf 3260709) (lf 8117477220718175928376) (lf 3260709) (lf 3260709))) (node (node (lf 56628540153895) (lf 1117010363385823248) (lf 56628540153895) (lf 56628540153895)) (node (lf 58829979639883) (lf 117655261069388) (lf 58829979639883) (lf 58829979639883)) (node (lf 139104127639725) (lf 101164465455116) (lf 139104127639725) (lf 139104127639725)) (node (lf 3490135) (lf 8707800062571324244042) (lf 3490135) (lf 3490135)))))) (node (node (node (node (node (lf 90117) (lf 3490139) (lf 8707854105766852788298) (lf 90117)) (node (lf 11342766215) (lf 136347495825424) (lf 11342766215) (lf 11342766215)) (node (lf 99740291233316286277107722) (lf 1135026961187029068) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 16913375404) (lf 7453331359479384997900) (lf 16913375404) (lf 16913375404))) (node (node (lf 1138699) (lf 13087146008) (lf 1138699) (lf 1138699)) (node (lf 11409866894) (lf 6862945485923151052828) (lf 11409866894) (lf 11409866894)) (node (lf 62127843418129) (lf 1062972117002059788) (lf 62127843418129) (lf 62127843418129)) (node (lf 16712130745) (lf 9002947938064399990804) (lf 16712130745) (lf 16712130745))) (node (node (lf 46732801187861) (lf 963883580894396494) (lf 46732801187861) (lf 46732801187861)) (node (lf 1107986675685277846) (lf 927836086473228332) (lf 1107986675685277846) (lf 1107986675685277846)) (node (lf 138003407855771) (lf 14966816828) (lf 138003407855771) (lf 138003407855771)) (node (lf 2105583) (lf 7674692302657953431590) (lf 2105583) (lf 2105583))) (node (node (lf 121508719763613) (lf 94563100622864) (lf 121508719763613) (lf 121508719763613)) (node (lf 103916332482716) (lf 138546787516468) (lf 103916332482716) (lf 103916332482716)) (node (lf 876647) (lf 7674593206973476683784) (lf 876647) (lf 876647)) (node (lf 3309863) (lf 8117504242315940200504) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1335443) (lf 3457393) (lf 1335443) (lf 1335443)) (node (lf 12416524455) (lf 92366493253656) (lf 12416524455) (lf 12416524455)) (node (lf 42336231399437) (lf 981897975981359182) (lf 42336231399437) (lf 42336231399437)) (node (lf 16846332147) (lf 8707800028486463782924) (lf 16846332147) (lf 16846332147))) (node (node (lf 42332338626571) (lf 900827139401121836) (lf 42332338626571) (lf 42332338626571)) (node (lf 92487031319405306755432466) (lf 837755297698627612) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 102157552558725185994768402) (lf 122606955348004) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 16846250203) (lf 11408850980) (lf 16846250203) (lf 16846250203))) (node (node (lf 14429642887) (lf 117660831318102) (lf 14429642887) (lf 14429642887)) (node (lf 31339638497305) (lf 94565516804140) (lf 31339638497305) (lf 31339638497305)) (node (lf 68725718605853) (lf 945866978798223434) (lf 68725718605853) (lf 68725718605853)) (node (lf 1056889) (lf 129753781469226) (lf 1056889) (lf 1056889))) (node (node (lf 221199) (lf 123151745187856) (lf 221199) (lf 221199)) (node (lf 46734412161093) (lf 1116994970222952506) (lf 46734412161093) (lf 46734412161093)) (node (lf 7852564549) (lf 7305757404690416893960) (lf 7852564549) (lf 7852564549)) (node (lf 3522871) (lf 9002893916859104002108) (lf 3522871) (lf 3522871)))) (node (node (node (lf 13221568645) (lf 3506557) (lf 13221568645) (lf 13221568645)) (node (lf 3020251149) (lf 138546787024920) (lf 3020251149) (lf 3020251149)) (node (lf 100949364644900102929465358) (lf 8265123247394833252438) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 112434528969722038816768052) (lf 7231871355800711905300) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 1171471) (lf 138551552344116) (lf 1171471) (lf 1171471)) (node (lf 64324987412517) (lf 8043708243428550230044) (lf 64324987412517) (lf 64324987412517)) (node (lf 64327135158341) (lf 1004413778718703654) (lf 64327135158341) (lf 64327135158341)) (node (lf 139105067245757) (lf 1098979471933243428) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 14698127515) (lf 5100470288) (lf 14698127515) (lf 14698127515)) (node (lf 11584825526706189451290) (lf 1116992771199516724) (lf 11584825526706189451290) (lf 11584825526706189451290)) (node (lf 138553499295962) (lf 14764728412) (lf 138553499295962) (lf 138553499295962)) (node (lf 3211529) (lf 108863597101106) (lf 3211529) (lf 3211529))) (node (node (lf 2214830105) (lf 981894675969933328) (lf 2214830105) (lf 2214830105)) (node (lf 98531217821735768159698950) (lf 9298086864632337252424) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 16711753897) (lf 666609713080860684) (lf 16711753897) (lf 16711753897)) (node (lf 3260741) (lf 7674755369545411149892) (lf 3260741) (lf 3260741)))) (node (node (node (lf 13355901063) (lf 10939367440) (lf 13355901063) (lf 13355901063)) (node (lf 59926403915789) (lf 136347495530520) (lf 59926403915789) (lf 59926403915789)) (node (lf 1712209) (lf 9127583752) (lf 1712209) (lf 1712209)) (node (lf 16712130775) (lf 8707691946493453205524) (lf 16712130775) (lf 16712130775))) (node (node (lf 5570207763) (lf 981894683016511560) (lf 5570207763) (lf 5570207763)) (node (lf 1499191) (lf 819747498674798632) (lf 1499191) (lf 1499191)) (node (lf 1108007568553951382) (lf 1004413779524010034) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 9445872513900345000124) (lf 945866977925742628) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 85837127537679366701088780) (lf 1134992876326060048) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 4094124077) (lf 7516815412) (lf 4094124077) (lf 4094124077)) (node (lf 12987084341976450695248) (lf 6124985639985762959368) (lf 12987084341976450695248) (lf 12987084341976450695248)) (node (lf 3440925) (lf 7674728341350577111096) (lf 3440925) (lf 3440925))) (node (node (lf 1368227) (lf 1008919572671741968) (lf 1368227) (lf 1368227)) (node (lf 1477224663142154308) (lf 113257214492748) (lf 1477224663142154308) (lf 1477224663142154308)) (node (lf 16846250155) (lf 6936741460621285212172) (lf 16846250155) (lf 16846250155)) (node (lf 3440975) (lf 9003074065242245660740) (lf 3440975) (lf 3440975))))) (node (node (node (node (lf 1106053) (lf 3375457) (lf 129756331606096) (lf 1106053)) (node (lf 8486322021408760414342) (lf 774704900767711256) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 129207314768011) (lf 136347495825484) (lf 129207314768011) (lf 129207314768011)) (node (lf 1958123) (lf 7453367388276404027404) (lf 1958123) (lf 1958123))) (node (node (lf 2885804043) (lf 927831143905607708) (lf 2885804043) (lf 2885804043)) (node (lf 130853293572238) (lf 774704902915325980) (lf 130853293572238) (lf 130853293572238)) (node (lf 62128917192721) (lf 828743701672427540) (lf 62128917192721) (lf 62128917192721)) (node (lf 17249018041) (lf 120956211920916) (lf 17249018041) (lf 17249018041))) (node (node (lf 85771907383428) (lf 113262784806990) (lf 85771907383428) (lf 85771907383428)) (node (lf 3825655861) (lf 94565516607532) (lf 3825655861) (lf 3825655861)) (node (lf 9224371956933029609626) (lf 936856481008582724) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 2056415) (lf 7748542329347709157414) (lf 2056415) (lf 2056415))) (node (node (lf 121508719730829) (lf 1008900880973791248) (lf 121508719730829) (lf 121508719730829)) (node (lf 499769) (lf 1008906378532192310) (lf 499769) (lf 499769)) (node (lf 1990887) (lf 6789203534629336137736) (lf 1990887) (lf 1990887)) (node (lf 3244331) (lf 9002956965054864048184) (lf 3244331) (lf 3244331)))) (node (node (node (lf 872488965) (lf 3309941) (lf 872488965) (lf 872488965)) (node (lf 1400875) (lf 927836086473162776) (lf 1400875) (lf 1400875)) (node (lf 51132727140421) (lf 9150593980134220103758) (lf 51132727140421) (lf 51132727140421)) (node (lf 16577880243) (lf 134149814779916) (lf 16577880243) (lf 16577880243))) (node (node (lf 81000834017446539126980612) (lf 981879287706239020) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 837769598262853778) (lf 9297996768450533867548) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 133605361377491) (lf 111057050353700) (lf 133605361377491) (lf 133605361377491)) (node (lf 68727732019261) (lf 882803388063301668) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 84626873552489231146975240) (lf 1135026965952036954) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 8120639513) (lf 94565516869676) (lf 8120639513) (lf 8120639513)) (node (lf 68725987057741) (lf 990902975072010314) (lf 68725987057741) (lf 68725987057741)) (node (lf 17249050873) (lf 7453313365971596410930) (lf 17249050873) (lf 17249050873))) (node (node (lf 10551960966120767406094) (lf 900819985864507408) (lf 10551960966120767406094) (lf 10551960966120767406094)) (node (lf 97926681115941660810297348) (lf 1116994970223018042) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1958119) (lf 107761266884616) (lf 1958119) (lf 1958119)) (node (lf 3506491) (lf 7674755365147364638780) (lf 3506491) (lf 3506491)))) (node (node (node (lf 882786900221427845) (lf 3441023) (lf 882786900221427845) (lf 882786900221427845)) (node (lf 59926403964965) (lf 1116992771199516696) (lf 59926403964965) (lf 59926403964965)) (node (lf 131405666967755) (lf 1008923971792142422) (lf 131405666967755) (lf 131405666967755)) (node (lf 138555110105330) (lf 7231925398996240449556) (lf 138555110105330) (lf 138555110105330))) (node (node (lf 1171591) (lf 100066497560630) (lf 1171591) (lf 1171591)) (node (lf 64325524332597) (lf 1008892084881096732) (lf 64325524332597) (lf 64325524332597)) (node (lf 51132995510293) (lf 14966636582) (lf 51132995510293) (lf 51132995510293)) (node (lf 141304224719085) (lf 1062952873400696868) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 14698111115) (lf 7516389392) (lf 14698111115) (lf 14698111115)) (node (lf 11585104749883086422042) (lf 1008908577555300404) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 138553297944732) (lf 16375513183) (lf 138553297944732) (lf 138553297944732)) (node (lf 3244301) (lf 9002947954557074407474) (lf 3244301) (lf 3244301))) (node (node (lf 2214797329) (lf 1135017065582231568) (lf 2214797329) (lf 2214797329)) (node (lf 118210990497927) (lf 8265105225299742343240) (lf 118210990497927) (lf 118210990497927)) (node (lf 16644636840) (lf 7674512144379207122956) (lf 16644636840) (lf 16644636840)) (node (lf 3211591) (lf 114362363281476) (lf 3211591) (lf 3211591)))) (node (node (node (lf 22541666230281) (lf 13086916624) (lf 22541666230281) (lf 22541666230281)) (node (lf 130303739125901) (lf 1008919572671741976) (lf 130303739125901) (lf 130303739125901)) (node (lf 44535523155985) (lf 76972189581324) (lf 44535523155985) (lf 44535523155985)) (node (lf 16577781975) (lf 9002857866071852417044) (lf 16577781975) (lf 16577781975))) (node (node (lf 12013707411) (lf 1135017070347386952) (lf 12013707411) (lf 12013707411)) (node (lf 11437233557518980268054) (lf 1008898681950797864) (lf 11437233557518980268054) (lf 11437233557518980268054)) (node (lf 51133398278219) (lf 1062972119552196658) (lf 51133398278219) (lf 51133398278219)) (node (lf 1056891) (lf 990906273405468708) (lf 1056891) (lf 1056891))) (node (node (lf 85837127663781805736230924) (lf 900812289282998288) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 68723570860085) (lf 113257214492724) (lf 68723570860085) (lf 68723570860085)) (node (lf 12987084341976450596896) (lf 81372987424776) (lf 12987084341976450596896) (lf 12987084341976450596896)) (node (lf 3408159) (lf 8707746009480191049784) (lf 3408159) (lf 3408159))) (node (node (lf 88253503491431971867082756) (lf 117653516222480) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 13490512009) (lf 119852807913548) (lf 13490512009) (lf 13490512009)) (node (lf 62129722662989) (lf 6789203536828359393292) (lf 62129722662989) (lf 62129722662989)) (node (lf 3162451) (lf 9002947965552190685254) (lf 3162451) (lf 3162451))))) (node (node (node (node (lf 1597573) (lf 3490145) (lf 9003074071839315427408) (lf 1597573)) (node (lf 22542605918217) (lf 85767544340504) (lf 22542605918217) (lf 22542605918217)) (node (lf 1053962173196812426) (lf 981897974504915022) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 7584194641) (lf 8707745985290935238668) (lf 7584194641) (lf 7584194641))) (node (node (lf 11476770955) (lf 1008892084880695324) (lf 11476770955) (lf 11476770955)) (node (lf 335889) (lf 837755296490618908) (lf 335889) (lf 335889)) (node (lf 14027440328) (lf 909808494965243924) (lf 14027440328) (lf 14027440328)) (node (lf 8389615675) (lf 9003074038853966594068) (lf 8389615675) (lf 8389615675))) (node (node (lf 10470203524) (lf 123156241842260) (lf 10470203524) (lf 10470203524)) (node (lf 3825655833) (lf 9150404810258172526636) (lf 3825655833) (lf 3825655833)) (node (lf 53332555817037) (lf 14966882372) (lf 53332555817037) (lf 53332555817037)) (node (lf 1153058960071049438) (lf 7674692304856976687146) (lf 1153058960071049438) (lf 1153058960071049438))) (node (node (lf 8117414157133615939724) (lf 100059182432272) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 581699) (lf 100063075008566) (lf 581699) (lf 581699)) (node (lf 1925315) (lf 9002812823478508863496) (lf 1925315) (lf 1925315)) (node (lf 3162419) (lf 8707854095871248138296) (lf 3162419) (lf 3162419)))) (node (node (node (lf 1409392645) (lf 3449251) (lf 1409392645) (lf 1409392645)) (node (lf 11611234443) (lf 100059182432280) (lf 11611234443) (lf 11611234443)) (node (lf 51132727140365) (lf 981902372551442516) (lf 51132727140365) (lf 51132727140365)) (node (lf 9224480056519836713138) (lf 801722100888141844) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 95118293049483) (lf 107214597963828) (lf 95118293049483) (lf 95118293049483)) (node (lf 33538930286643) (lf 927827290380402716) (lf 33538930286643) (lf 33538930286643)) (node (lf 1089990970954113218) (lf 122609640030244) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 114852675792889672658419804) (lf 1098976173398310948) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 10330428900450345582600) (lf 136352529055856) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 16644513974) (lf 981879284283686956) (lf 16644513974) (lf 16644513974)) (node (lf 51132995575837) (lf 945870277333106768) (lf 51132995575837) (lf 51132995575837)) (node (lf 3187075) (lf 8707691962986127622194) (lf 3187075) (lf 3187075))) (node (node (lf 1826977) (lf 900822184887795728) (lf 1826977) (lf 1826977)) (node (lf 109964384813188) (lf 927851479636213832) (lf 109964384813188) (lf 109964384813188)) (node (lf 16040911047) (lf 114358336749576) (lf 16040911047) (lf 16040911047)) (node (lf 3408193) (lf 8117504244514963456060) (lf 3408193) (lf 3408193)))) (node (node (node (lf 4765048839) (lf 107213658325008) (lf 4765048839) (lf 4765048839)) (node (lf 4094009381) (lf 1008916274136809496) (lf 4094009381) (lf 4094009381)) (node (lf 131405532717255) (lf 1135024762163953750) (lf 131405532717255) (lf 131405532717255)) (node (lf 2023543) (lf 9002812830075578630164) (lf 2023543) (lf 2023543))) (node (node (lf 1140973577) (lf 102265520750650) (lf 1140973577) (lf 1140973577)) (node (lf 33538661720085) (lf 8265105201110486532124) (lf 33538661720085) (lf 33538661720085)) (node (lf 1761367) (lf 936842187357421610) (lf 1761367) (lf 1761367)) (node (lf 141304224653501) (lf 936856480001851428) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 33537051025429) (lf 774704900767711248) (lf 33537051025429) (lf 33537051025429)) (node (lf 138001260109995) (lf 927851479636181044) (lf 138001260109995) (lf 138001260109995)) (node (lf 778331) (lf 630578717038575624) (lf 778331) (lf 778331)) (node (lf 3277077) (lf 9003074055346641010738) (lf 3277077) (lf 3277077))) (node (node (lf 6509830161) (lf 119852807847952) (lf 6509830161) (lf 6509830161)) (node (lf 8486430125394151096454) (lf 1008916275210747976) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 7181262891) (lf 828739301008506892) (lf 7181262891) (lf 7181262891)) (node (lf 3342663) (lf 115461874925636) (lf 3342663) (lf 3342663)))) (node (node (node (lf 79791760605869320014209028) (lf 123158389325840) (lf 79791760605869320014209028) (lf 79791760605869320014209028)) (node (lf 129753983303820) (lf 136347495596056) (lf 129753983303820) (lf 129753983303820)) (node (lf 62128917192783) (lf 882782499154460684) (lf 62128917192783) (lf 62128917192783)) (node (lf 2039929) (lf 8117450179329202356244) (lf 2039929) (lf 2039929))) (node (node (lf 12013756563) (lf 117658683621452) (lf 12013756563) (lf 12013756563)) (node (lf 101717107957927) (lf 92366493614120) (lf 101717107957927) (lf 101717107957927)) (node (lf 104576584825608357357895706) (lf 882806688410271800) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 1007735) (lf 1062964968028782628) (lf 1007735) (lf 1007735))) (node (node (lf 103914386186381) (lf 963862685005709328) (lf 103914386186381) (lf 103914386186381)) (node (lf 8389107765) (lf 7516880948) (lf 8389107765) (lf 8389107765)) (node (lf 1153045214564942032) (lf 828737101985251336) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3178789) (lf 9002902921859335503928) (lf 3178789) (lf 3178789))) (node (node (lf 88255274414894044026257412) (lf 981902372551442448) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 936859236700815496) (lf 138546787287116) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 68726792233005) (lf 7305739392490930634764) (lf 68726792233005) (lf 68726792233005)) (node (lf 3490133) (lf 134153707094086) (lf 3490133) (lf 3490133))))) (node (node (node (node (lf 1597575) (lf 3228003) (lf 9003002015344788996178) (lf 1597575)) (node (lf 3825541157) (lf 1116978477548142616) (lf 3825541157) (lf 3825541157)) (node (lf 59928820162635) (lf 8265105228598277226574) (lf 59928820162635) (lf 59928820162635)) (node (lf 7852679219) (lf 8117477196528920117260) (lf 7852679219) (lf 7852679219))) (node (node (lf 11476885643) (lf 900827139132686376) (lf 11476885643) (lf 11476885643)) (node (lf 1369155862324903952) (lf 963856087936040988) (lf 1369155862324903952) (lf 1369155862324903952)) (node (lf 1728595) (lf 9932890132) (lf 1728595) (lf 1728595)) (node (lf 16980599003) (lf 846770192460890148) (lf 16980599003) (lf 16980599003))) (node (node (lf 5838921751) (lf 138551552344148) (lf 5838921751) (lf 5838921751)) (node (lf 66524279136281) (lf 900814490990870572) (lf 66524279136281) (lf 66524279136281)) (node (lf 68725718605909) (lf 13288333382) (lf 68725718605909) (lf 68725718605909)) (node (lf 8658067553) (lf 108863060230186) (lf 8658067553) (lf 8658067553))) (node (node (lf 270359) (lf 113254932578320) (lf 270359) (lf 270359)) (node (lf 1630403) (lf 927843783054819386) (lf 1630403) (lf 1630403)) (node (lf 1089999768120737954) (lf 101164197019656) (lf 1089999768120737954) (lf 1089999768120737954)) (node (lf 3359031) (lf 7453367414664683094076) (lf 3359031) (lf 3359031)))) (node (node (node (lf 4630683653) (lf 3219847) (lf 4630683653) (lf 4630683653)) (node (lf 8633913990596238000266) (lf 5637570584) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 59928551661581) (lf 119854284357716) (lf 59928551661581) (lf 59928551661581)) (node (lf 66528305913909) (lf 936830091722522644) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 94567463469188) (lf 13086916660) (lf 94567463469188) (lf 94567463469188)) (node (lf 33538661834789) (lf 85769423781916) (lf 33538661834789) (lf 33538661834789)) (node (lf 8929206034056095482002) (lf 129757338239012) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 114852565098911132447113276) (lf 936849882931986468) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 6107389979) (lf 94560952975376) (lf 6107389979) (lf 6107389979)) (node (lf 1531963) (lf 1135001672419770412) (lf 1531963) (lf 1531963)) (node (lf 139103322218715) (lf 14966997074) (lf 139103322218715) (lf 139103322218715)) (node (lf 3318163) (lf 9002857882564526833714) (lf 3318163) (lf 3318163))) (node (node (lf 1237135) (lf 109956263641104) (lf 1237135) (lf 1237135)) (node (lf 47834057990151) (lf 927851480038883400) (lf 47834057990151) (lf 47834057990151)) (node (lf 15503777959) (lf 120955406614536) (lf 15503777959) (lf 15503777959)) (node (lf 3547567) (lf 120958896275516) (lf 3547567) (lf 3547567)))) (node (node (node (lf 13355786375) (lf 13086654480) (lf 13355786375) (lf 13355786375)) (node (lf 7315365933) (lf 117653516156952) (lf 7315365933) (lf 7315365933)) (node (lf 8191291231262545068174) (lf 1135030259722092640) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 8121147447) (lf 7674674278363839266836) (lf 8121147447) (lf 8121147447))) (node (node (lf 5435957257) (lf 109962102145096) (lf 5435957257) (lf 5435957257)) (node (lf 93089501971846011145191444) (lf 837761893560385576) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 118211661586583) (lf 1062972119015325738) (lf 118211661586583) (lf 118211661586583)) (node (lf 139104664395965) (lf 936857579513495588) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 51129237020685) (lf 927827290380009488) (lf 51129237020685) (lf 51129237020685)) (node (lf 1126003273486385306) (lf 113254932774964) (lf 1126003273486385306) (lf 1126003273486385306)) (node (lf 1827035) (lf 7231754255613330292744) (lf 1827035) (lf 1827035)) (node (lf 3424537) (lf 8117414170323392626744) (lf 3424537) (lf 3424537))) (node (node (lf 303139) (lf 138546787221520) (lf 303139) (lf 303139)) (node (lf 44535120453701) (lf 113255335444556) (lf 44535120453701) (lf 44535120453701)) (node (lf 15906726059) (lf 936825693676011532) (lf 15906726059) (lf 15906726059)) (node (lf 3293515) (lf 129755526299716) (lf 3293515) (lf 3293515)))) (node (node (node (lf 109960357789828) (lf 138551552344080) (lf 109960357789828) (lf 109960357789828)) (node (lf 11476983951) (lf 136347495825432) (lf 11476983951) (lf 11476983951)) (node (lf 62127843418185) (lf 9396019212) (lf 62127843418185) (lf 62127843418185)) (node (lf 1693423836756623416) (lf 111060607123476) (lf 1693423836756623416) (lf 1693423836756623416))) (node (node (lf 1220629) (lf 123156241842252) (lf 1220629) (lf 1220629)) (node (lf 135801968418983) (lf 1116985074618597416) (lf 135801968418983) (lf 135801968418983)) (node (lf 138003542139083) (lf 1062950674377728056) (lf 138003542139083) (lf 138003542139083)) (node (lf 974943) (lf 1062970465587003428) (lf 974943) (lf 974943))) (node (node (lf 103914654638229) (lf 1134999473395925008) (lf 103914654638229) (lf 103914654638229)) (node (lf 103916399599773) (lf 117655261069364) (lf 103916399599773) (lf 103916399599773)) (node (lf 1153045214564843680) (lf 936823494652755976) (lf 1153045214564843680) (lf 1153045214564843680)) (node (lf 3309861) (lf 8707773031077955321912) (lf 3309861) (lf 3309861))) (node (node (lf 10846928731713944436742) (lf 1135024762163740688) (lf 10846928731713944436742) (lf 10846928731713944436742)) (node (lf 50033081278475) (lf 1117010363385823308) (lf 50033081278475) (lf 50033081278475)) (node (lf 16913375466) (lf 8117396131735627300876) (lf 16913375466) (lf 16913375466)) (node (lf 3359067) (lf 115462277578826) (lf 3359067) (lf 3359067)))))) (node (node (node (node (node (lf 155653) (lf 3539291) (lf 9003074068540780544074) (lf 155653)) (node (lf 15503532199) (lf 138546787516432) (lf 15503532199) (lf 15503532199)) (node (lf 99740291233317385788735498) (lf 123152819290188) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1957999) (lf 7674692288364302270476) (lf 1957999) (lf 1957999))) (node (node (lf 1006739467) (lf 900827138327379996) (lf 1006739467) (lf 1006739467)) (node (lf 15973302438) (lf 756690504942682140) (lf 15973302438) (lf 15973302438)) (node (lf 62128917192777) (lf 122605478903828) (lf 62128917192777) (lf 62128917192777)) (node (lf 17249018101) (lf 115458653700116) (lf 17249018101) (lf 17249018101))) (node (node (lf 83418980840614172431630340) (lf 1008919577168183374) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 1107986675685179542) (lf 94563637559340) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 9224371956933029675210) (lf 990895278490615868) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 2105567) (lf 107763280150566) (lf 2105567) (lf 2105567))) (node (node (lf 103914386137229) (lf 927836086473162768) (lf 103914386137229) (lf 103914386137229)) (node (lf 138551150198956) (lf 8265042165009354391606) (lf 138551150198956) (lf 138551150198956)) (node (lf 942183) (lf 91268592222216) (lf 942183) (lf 942183)) (node (lf 3326247) (lf 8707800052675719594040) (lf 3326247) (lf 3326247)))) (node (node (node (lf 1597587) (lf 3482023) (lf 1597587) (lf 1597587)) (node (lf 11342766217) (lf 1116985074618007576) (lf 11342766217) (lf 11342766217)) (node (lf 59929625469003) (lf 9150566958536455831630) (lf 59929625469003) (lf 59929625469003)) (node (lf 16443662547) (lf 115458116829196) (lf 16443662547) (lf 16443662547))) (node (node (lf 42333143965709) (lf 94568939356204) (lf 42333143965709) (lf 42333143965709)) (node (lf 133603213631667) (lf 837755298235498524) (lf 133603213631667) (lf 133603213631667)) (node (lf 102158438002440724053245970) (lf 122607492284452) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 16846250171) (lf 1062942977795899428) (lf 16846250171) (lf 16846250171))) (node (node (lf 14429905047) (lf 1008926176385433690) (lf 14429905047) (lf 14429905047)) (node (lf 66524279119897) (lf 8265069181109560524844) (lf 66524279119897) (lf 66524279119897)) (node (lf 53332555767885) (lf 1004418179181199434) (lf 53332555767885) (lf 53332555767885)) (node (lf 8657969249) (lf 6936804531906789441586) (lf 8657969249) (lf 8657969249))) (node (node (lf 778267) (lf 7516618768) (lf 778267) (lf 778267)) (node (lf 97926681115943860034904130) (lf 1135009369000869946) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 7852564517) (lf 7674692286165279014920) (lf 7852564517) (lf 7852564517)) (node (lf 3359035) (lf 7674737350748855124028) (lf 3359035) (lf 3359035)))) (node (node (node (lf 10000375941) (lf 3539325) (lf 10000375941) (lf 10000375941)) (node (lf 7315234859) (lf 100060658843672) (lf 7315234859) (lf 7315234859)) (node (lf 100949364644900102929432590) (lf 981902374027870294) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 112434676543674628493180980) (lf 91269397528596) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 5301739535) (lf 900827140072210486) (lf 5301739535) (lf 5301739535)) (node (lf 64324987412501) (lf 8265069172313467502620) (lf 64324987412501) (lf 64324987412501)) (node (lf 46734814781461) (lf 945847187588923430) (lf 46734814781461) (lf 46734814781461)) (node (lf 139105067180253) (lf 882808885621522468) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 12550627475) (lf 5637341200) (lf 12550627475) (lf 12550627475)) (node (lf 11585104750433446281258) (lf 900822184887795764) (lf 11585104750433446281258) (lf 11585104750433446281258)) (node (lf 123160135155868) (lf 14967079004) (lf 123160135155868) (lf 123160135155868)) (node (lf 3293449) (lf 111062620389426) (lf 3293449) (lf 3293449))) (node (node (lf 2214830097) (lf 1008916274136809488) (lf 2214830097) (lf 2214830097)) (node (lf 118211393167559) (lf 1008916274136907848) (lf 118211393167559) (lf 118211393167559)) (node (lf 16644882632) (lf 6567707499954620760076) (lf 16644882632) (lf 16644882632)) (node (lf 3293509) (lf 111063828348996) (lf 3293509) (lf 3293509)))) (node (node (node (lf 13356032135) (lf 13086851088) (lf 13356032135) (lf 13356032135)) (node (lf 59927477723149) (lf 138546787221528) (lf 59927477723149) (lf 59927477723149)) (node (lf 44535523156041) (lf 14966390792) (lf 44535523156041) (lf 44535523156041)) (node (lf 16712130743) (lf 9002839851673342902292) (lf 16712130743) (lf 16712130743))) (node (node (lf 5570453523) (lf 1008916278633300040) (lf 5570453523) (lf 5570453523)) (node (lf 31339772796967) (lf 837761897184313384) (lf 31339772796967) (lf 31339772796967)) (node (lf 1108007568553853078) (lf 1004417078058942514) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 9445872513899808129212) (lf 13556596772) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 85837127663781805736280084) (lf 774711497837576208) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 4094124061) (lf 138546787221556) (lf 4094124061) (lf 4094124061)) (node (lf 12986944728738600452128) (lf 6567707497755597504520) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 3490077) (lf 7748515317645549535288) (lf 3490077) (lf 3490077))) (node (node (lf 1400995) (lf 113257214492688) (lf 1400995) (lf 1400995)) (node (lf 114912455614661) (lf 1117005965339246668) (lf 114912455614661) (lf 114912455614661)) (node (lf 15772246187) (lf 7674611223571009454092) (lf 15772246187) (lf 15772246187)) (node (lf 3457359) (lf 7748542346939895201862) (lf 3457359) (lf 3457359))))) (node (node (node (node (lf 1138821) (lf 3408225) (lf 134154378182736) (lf 1138821)) (node (lf 1384489) (lf 85765396856856) (lf 1384489) (lf 1384489)) (node (lf 1053962173398212802) (lf 138546787516492) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 16040911055) (lf 7674728317161321299980) (lf 16040911055) (lf 16040911055))) (node (node (lf 5033517067) (lf 89620667334684) (lf 5033517067) (lf 5033517067)) (node (lf 368681) (lf 774704903452196892) (lf 368681) (lf 368681)) (node (lf 123709085573321) (lf 882786897200971796) (lf 123709085573321) (lf 123709085573321)) (node (lf 1153058410315284664) (lf 129752305074196) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 10470203538) (lf 1135020366734786638) (lf 10470203538) (lf 10470203538)) (node (lf 31339772813337) (lf 7600878308063751618604) (lf 31339772813337) (lf 31339772813337)) (node (lf 9224371956382669815962) (lf 1004417079266902084) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 2023663) (lf 114360350015526) (lf 2023663) (lf 2023663))) (node (node (lf 6936696433977169445004) (lf 94565516541968) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 1441222253529727008) (lf 100063074943030) (lf 1441222253529727008) (lf 1441222253529727008)) (node (lf 1892547) (lf 7231925392399170682888) (lf 1892547) (lf 1892547)) (node (lf 3309867) (lf 120958627840056) (lf 3309867) (lf 3309867)))) (node (node (node (lf 1409359877) (lf 3252619) (lf 1409359877) (lf 1409359877)) (node (lf 10994736873683535806474) (lf 94563637493784) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 59928820162629) (lf 9298167932724164952142) (lf 59928820162629) (lf 59928820162629)) (node (lf 16846315731) (lf 8707854071681992327180) (lf 16846315731) (lf 16846315731))) (node (node (lf 81000834017453136398098442) (lf 981891932693938220) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 1089973376620322978) (lf 7600959364060951412764) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 120410953375891) (lf 122609103093796) (lf 120410953375891) (lf 120410953375891)) (node (lf 70926889558125) (lf 936846584397053988) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 10330428900450345598996) (lf 123156241973344) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 66524279021593) (lf 8265105209906579554348) (lf 66524279021593) (lf 66524279021593)) (node (lf 53332555702301) (lf 1062960569982378058) (lf 53332555702301) (lf 53332555702301)) (node (lf 17249050849) (lf 7674674294856513683506) (lf 17249050849) (lf 17249050849))) (node (node (lf 1319067) (lf 100060658843664) (lf 1319067) (lf 1319067)) (node (lf 97926681115943859833552900) (lf 1135009369000935482) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 2023655) (lf 9002893888271801679880) (lf 2023655) (lf 2023655)) (node (lf 3522875) (lf 111063291478076) (lf 3522875) (lf 3522875)))) (node (node (node (lf 2617319431) (lf 3506559) (lf 2617319431) (lf 2617319431)) (node (lf 33538124898317) (lf 102260219002904) (lf 33538124898317) (lf 33538124898317)) (node (lf 114912858300559) (lf 9150593984532266614870) (lf 114912858300559) (lf 114912858300559)) (node (lf 16645005554) (lf 7674647256766074994708) (lf 16645005554) (lf 16645005554))) (node (node (lf 13892706439) (lf 100066497790006) (lf 13892706439) (lf 13892706439)) (node (lf 31339638464533) (lf 85769423847452) (lf 31339638464533) (lf 31339638464533)) (node (lf 64327672045589) (lf 1004400584847409194) (lf 64327672045589) (lf 64327672045589)) (node (lf 141304224719069) (lf 1098981670956531748) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 14698373275) (lf 136347495104528) (lf 14698373275) (lf 14698373275)) (node (lf 103916399648939) (lf 102262098051124) (lf 103916399648939) (lf 103916399648939)) (node (lf 138553499295900) (lf 16376389748) (lf 138553499295900) (lf 138553499295900)) (node (lf 3293453) (lf 120958225186866) (lf 3293453) (lf 3293453))) (node (node (lf 270361) (lf 113254932774928) (lf 270361) (lf 270361)) (node (lf 127008023109831) (lf 963880278936961096) (lf 127008023109831) (lf 127008023109831)) (node (lf 1925227) (lf 81373255860236) (lf 1925227) (lf 1925227)) (node (lf 3227975) (lf 8117504248913009967172) (lf 3227975) (lf 3227975)))) (node (node (node (lf 40133852274697) (lf 119857706909712) (lf 40133852274697) (lf 40133852274697)) (node (lf 130304812884109) (lf 113257214492696) (lf 130304812884109) (lf 130304812884109)) (node (lf 53331750412361) (lf 1004396184787566604) (lf 53331750412361) (lf 53331750412361)) (node (lf 16577781943) (lf 7453367392674450538516) (lf 16577781943) (lf 16577781943))) (node (node (lf 14161191059) (lf 113260637044812) (lf 14161191059) (lf 14161191059)) (node (lf 11437512781245968695334) (lf 92366493548584) (lf 11437512781245968695334) (lf 11437512781245968695334)) (node (lf 67626206978123) (lf 1099000916571226162) (lf 67626206978123) (lf 67626206978123)) (node (lf 1056887) (lf 1062963868517138468) (lf 1056887) (lf 1056887))) (node (node (lf 86322065875085) (lf 92364077334544) (lf 86322065875085) (lf 86322065875085)) (node (lf 68723570860061) (lf 117653516222516) (lf 68723570860061) (lf 68723570860061)) (node (lf 141302345474257) (lf 9002677715489687502856) (lf 141302345474257) (lf 141302345474257)) (node (lf 3440927) (lf 9002893914660080746552) (lf 3440927) (lf 3440927))) (node (node (lf 88255274414894044227608610) (lf 7516880912) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 14027399365) (lf 123151745450060) (lf 14027399365) (lf 14027399365)) (node (lf 68727060930637) (lf 97865930522636) (lf 68727060930637) (lf 68727060930637)) (node (lf 3195219) (lf 115462009143366) (lf 3195219) (lf 3195219))))) (node (node (node (node (lf 1138823) (lf 3514795) (lf 120960372670546) (lf 1138823)) (node (lf 3825541159) (lf 963856087935844376) (lf 3825541159) (lf 3825541159)) (node (lf 8634058124478159274122) (lf 1008919572671791182) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 13577380161132323242064) (lf 7674755338759085572108) (lf 13577380161132323242064) (lf 13577380161132323242064))) (node (node (lf 13624254603) (lf 89620667564060) (lf 13624254603) (lf 13624254603)) (node (lf 925737) (lf 900805692213329948) (lf 925737) (lf 925737)) (node (lf 15034097870) (lf 1004413777510744084) (lf 15034097870) (lf 15034097870)) (node (lf 8255135803) (lf 936839987327189028) (lf 8255135803) (lf 8255135803))) (node (node (lf 1237015) (lf 10939662420) (lf 1237015) (lf 1237015)) (node (lf 8120639543) (lf 900814488574951468) (lf 8120639543) (lf 8120639543)) (node (lf 68725987057755) (lf 990899676537126980) (lf 68725987057755) (lf 68725987057755)) (node (lf 2105473) (lf 103365502009386) (lf 2105473) (lf 2105473))) (node (node (lf 8117414155484147122316) (lf 102258474123280) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 614467) (lf 8265105215404137693238) (lf 614467) (lf 614467)) (node (lf 1925283) (lf 7231952413996934955016) (lf 1925283) (lf 1925283)) (node (lf 3309875) (lf 9003002001051137835064) (lf 3309875) (lf 3309875)))) (node (node (node (lf 2483134469) (lf 3506553) (lf 2483134469) (lf 2483134469)) (node (lf 15772000427) (lf 109955995041816) (lf 15772000427) (lf 15772000427)) (node (lf 59928820162573) (lf 1008923970718318676) (lf 59928820162573) (lf 59928820162573)) (node (lf 2007157) (lf 828743699055018004) (lf 2007157) (lf 2007157))) (node (node (lf 95118293049477) (lf 109964249595956) (lf 95118293049477) (lf 95118293049477)) (node (lf 31339638579237) (lf 85767544733724) (lf 31339638579237) (lf 31339638579237)) (node (lf 981902380672499858) (lf 778276) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 114852675792889672658419772) (lf 846777889042399268) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 1269787) (lf 138549404860528) (lf 1269787) (lf 1269787)) (node (lf 136351858475176) (lf 1008900882047959084) (lf 136351858475176) (lf 136351858475176)) (node (lf 68725718556701) (lf 13959422032) (lf 68725718556701) (lf 68725718556701)) (node (lf 3219847) (lf 9002839868166017318962) (lf 3219847) (lf 3219847))) (node (node (lf 1269911) (lf 102259682131984) (lf 1269911) (lf 1269911)) (node (lf 13222035588) (lf 981894675969966152) (lf 13222035588) (lf 13222035588)) (node (lf 16040911015) (lf 8117504215927661133832) (lf 16040911015) (lf 16040911015)) (node (lf 3440961) (lf 8707800054874742849596) (lf 3440961) (lf 3440961)))) (node (node (node (lf 9597689991) (lf 94568939094032) (lf 9597689991) (lf 9597689991)) (node (lf 3020201997) (lf 109958679560216) (lf 3020201997) (lf 3020201997)) (node (lf 113813078204559) (lf 1008926170815397978) (lf 113813078204559) (lf 113813078204559)) (node (lf 8121147507) (lf 6936804515414115024916) (lf 8121147507) (lf 8121147507))) (node (node (lf 1140957193) (lf 927843788759089210) (lf 1140957193) (lf 1140957193)) (node (lf 64325524299813) (lf 8265123215508996046876) (lf 64325524299813) (lf 64325524299813)) (node (lf 12618104422856248672278) (lf 945849386612178986) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 141304224522429) (lf 13153894436) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 18143888187405) (lf 85765396856848) (lf 18143888187405) (lf 18143888187405)) (node (lf 846779546229620890) (lf 109956800512052) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 778327) (lf 6567671468958578475016) (lf 778327) (lf 778327)) (node (lf 3293461) (lf 7231970454783723536440) (lf 3293461) (lf 3293461))) (node (node (lf 794657) (lf 123151745384464) (lf 794657) (lf 794657)) (node (lf 8486466154191170060422) (lf 9298167929425630068808) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16040960235) (lf 846753699786424332) (lf 16040960235) (lf 16040960235)) (node (lf 3424585) (lf 8117513256112264724548) (lf 3424585) (lf 3424585)))) (node (node (node (lf 110512261111943) (lf 10939662352) (lf 110512261111943) (lf 110512261111943)) (node (lf 1062952877763674252) (lf 981902372551442456) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 53331750412305) (lf 909804096918732812) (lf 53331750412305) (lf 53331750412305)) (node (lf 13872528070710259515448) (lf 8707745989688981749780) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 14161240211) (lf 117660831105100) (lf 14161240211) (lf 14161240211)) (node (lf 135802102669491) (lf 963862686750916648) (lf 135802102669491) (lf 135802102669491)) (node (lf 121510733439179) (lf 909828286174543928) (lf 121510733439179) (lf 121510733439179)) (node (lf 1007727) (lf 14764703780) (lf 1007727) (lf 1007727))) (node (node (lf 121506572230797) (lf 1008898681950502928) (lf 121506572230797) (lf 121506572230797)) (node (lf 8389107757) (lf 138546787287092) (lf 8389107757) (lf 8389107757)) (node (lf 1013431976714698912) (lf 846751500763168776) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 3195173) (lf 7674755362948341383224) (lf 3195173) (lf 3195173))) (node (node (lf 1368103) (lf 1008923970718318608) (lf 1368103) (lf 1368103)) (node (lf 1663051) (lf 981902372551442508) (lf 1663051) (lf 1663051)) (node (lf 110016382146554406048989228) (lf 7453313345080875483148) (lf 110016382146554406048989228) (lf 110016382146554406048989228)) (node (lf 3359063) (lf 114362765934666) (lf 3359063) (lf 3359063))))) (node (node (node (node (lf 1204363) (lf 3309923) (lf 129757136912476) (lf 1204363)) (node (lf 2751766537) (lf 92362466721816) (lf 2751766537) (lf 2751766537)) (node (lf 44535388921869) (lf 963883577471844430) (lf 44535388921869) (lf 44535388921869)) (node (lf 8255332403) (lf 8707773006888699510796) (lf 8255332403) (lf 8255332403))) (node (node (lf 13624369291) (lf 107213658619944) (lf 13624369291) (lf 13624369291)) (node (lf 1466419) (lf 1008892084880834588) (lf 1466419) (lf 1466419)) (node (lf 50033618231379) (lf 14966489108) (lf 50033618231379) (lf 50033618231379)) (node (lf 16980598971) (lf 882798990016725028) (lf 16980598971) (lf 16980598971))) (node (node (lf 12282159251) (lf 1008923975214694486) (lf 12282159251) (lf 12282159251)) (node (lf 3825639465) (lf 94563637755948) (lf 3825639465) (lf 3825639465)) (node (lf 51133398294557) (lf 14966898758) (lf 51133398294557) (lf 51133398294557)) (node (lf 1056893) (lf 7748542331546732412970) (lf 1056893) (lf 1056893))) (node (node (lf 270351) (lf 5637570576) (lf 270351) (lf 270351)) (node (lf 1663171) (lf 102260219150394) (lf 1663171) (lf 1663171)) (node (lf 7852630117) (lf 8707691939896383438856) (lf 7852630117) (lf 7852630117)) (node (lf 3408183) (lf 7674728343549600366652) (lf 3408183) (lf 3408183)))) (node (node (node (lf 4630814725) (lf 3375485) (lf 4630814725) (lf 4630814725)) (node (lf 1417261) (lf 119852807651352) (lf 1417261) (lf 1417261)) (node (lf 59929625468941) (lf 123152819290196) (lf 59929625468941) (lf 59929625468941)) (node (lf 68727329300565) (lf 9932406804) (lf 68727329300565) (lf 68727329300565))) (node (node (lf 94568470126730) (lf 119859854393396) (lf 94568470126730) (lf 94568470126730)) (node (lf 33538661834773) (lf 1116978477548535836) (lf 33538661834773) (lf 33538661834773)) (node (lf 51132995625029) (lf 134155384815652) (lf 51132995625029) (lf 51132995625029)) (node (lf 114852675792886373586534460) (lf 12348489764) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 10537361555) (lf 3489857552) (lf 10537361555) (lf 10537361555)) (node (lf 33539064487979) (lf 100060658843700) (lf 33539064487979) (lf 33539064487979)) (node (lf 123709890977949) (lf 1062964968028889170) (lf 123709890977949) (lf 123709890977949)) (node (lf 3326211) (lf 107764085456946) (lf 3326211) (lf 3326211))) (node (node (lf 1826967) (lf 927851479636181008) (lf 1826967) (lf 1826967)) (node (lf 98530627489893313900199942) (lf 7896134315027861192776) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 16711999689) (lf 129751499767816) (lf 16711999689) (lf 16711999689)) (node (lf 3178821) (lf 129754989428796) (lf 3178821) (lf 3178821)))) (node (node (node (lf 11208351879) (lf 100066497314832) (lf 11208351879) (lf 11208351879)) (node (lf 7315234829) (lf 119852807847960) (lf 7315234829) (lf 7315234829)) (node (lf 8781650092566125297806) (lf 1135043453861691504) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 7986667575) (lf 7748461254658811691028) (lf 7986667575) (lf 7986667575))) (node (node (lf 82209907356971112272592904) (lf 109964249628744) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (node (lf 93091568025198314593337380) (lf 900812289283096616) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 135804116066455) (lf 1004403883919212594) (lf 135804116066455) (lf 135804116066455)) (node (lf 139104127525053) (lf 13288128548) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 51131384569877) (lf 85767544340496) (lf 51131384569877) (lf 51131384569877)) (node (lf 1126002723126591642) (lf 5637767220) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 1827031) (lf 76974940848136) (lf 1827031) (lf 1827031)) (node (lf 3490073) (lf 9002857885863061717048) (lf 3490073) (lf 3490073))) (node (node (lf 319523) (lf 113255335444496) (lf 319523) (lf 319523)) (node (lf 40136939708425) (lf 963883575726948428) (lf 40136939708425) (lf 40136939708425)) (node (lf 16040943819) (lf 9395535884) (lf 16040943819) (lf 16040943819)) (node (lf 3342667) (lf 134153572876356) (lf 3342667) (lf 3342667)))) (node (node (node (lf 900812293645844612) (lf 13086654488) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 16040419495) (lf 138546787516440) (lf 16040419495) (lf 16040419495)) (node (lf 44535388905489) (lf 14966423564) (lf 44535388905489) (lf 44535388905489)) (node (lf 1693423836756607032) (lf 8707773011286746021908) (lf 1693423836756607032) (lf 1693423836756607032))) (node (node (lf 29139004497941) (lf 123158389325900) (lf 29139004497941) (lf 29139004497941)) (node (lf 135801968320663) (lf 1134999473396514856) (lf 135801968320663) (lf 135801968320663)) (node (lf 121510733373595) (lf 1004411581171810364) (lf 121510733373595) (lf 121510733373595)) (node (lf 14093889000144529899614) (lf 1099008059235991588) (lf 14093889000144529899614) (lf 14093889000144529899614))) (node (node (lf 121506840682645) (lf 94561490010128) (lf 121506840682645) (lf 121506840682645)) (node (lf 139100906021037) (lf 119854284357684) (lf 139100906021037) (lf 139100906021037)) (node (lf 843877) (lf 9127100424) (lf 843877) (lf 843877)) (node (lf 3326245) (lf 9002920936257845018680) (lf 3326245) (lf 3326245))) (node (node (lf 10847144904496058220550) (lf 1008926169741606928) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 99740291233317385855918146) (lf 1135024762163740748) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 138554371817644) (lf 8707691942095406694412) (lf 138554371817644) (lf 138554371817644)) (node (lf 3391835) (lf 120959835799626) (lf 3391835) (lf 3391835)))))) (node (node (node (node (node (lf 90119) (lf 3244381) (lf 115462680232016) (lf 90119)) (node (lf 100616656707719) (lf 1135043453861691408) (lf 100616656707719) (lf 100616656707719)) (node (lf 129207314800843) (lf 1117015860944044108) (lf 129207314800843) (lf 129207314800843)) (node (lf 7584211023) (lf 103363488743436) (lf 7584211023) (lf 7584211023))) (node (node (lf 2885787659) (lf 89620667269148) (lf 2885787659) (lf 2885787659)) (node (lf 15973302414) (lf 756690506821730332) (lf 15973302414) (lf 15973302414)) (node (lf 53331750363153) (lf 801722103908155412) (lf 53331750363153) (lf 53331750363153)) (node (lf 141303956283577) (lf 8117513229723985657876) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 83418980840616371454885892) (lf 1008919579315667022) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 1107986125593821334) (lf 981879282806980652) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 8191345281055680184474) (lf 1062952873400983612) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 2056439) (lf 9002893904764476096550) (lf 2056439) (lf 2056439))) (node (node (lf 121506572181645) (lf 94563637493776) (lf 121506572181645) (lf 121506572181645)) (node (lf 138551150198940) (lf 900819988549009462) (lf 138551150198940) (lf 138551150198940)) (node (lf 106994141370981130044981282) (lf 9002758780282980319240) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3162411) (lf 9002947957855609290808) (lf 3162411) (lf 3162411)))) (node (node (node (lf 7158066364012550996100) (lf 3178869) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 12416524425) (lf 94561490010136) (lf 12416524425) (lf 12416524425)) (node (lf 51132458688525) (lf 9298140911126400680014) (lf 51132458688525) (lf 51132458688525)) (node (lf 16443662515) (lf 120955675049996) (lf 16443662515) (lf 16443662515))) (node (node (lf 42334217707533) (lf 107213927055404) (lf 42334217707533) (lf 42334217707533)) (node (lf 133602945163411) (lf 8264979100320919928860) (lf 133602945163411) (lf 133602945163411)) (node (lf 102158438020455122562727954) (lf 122608163455012) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 16846119099) (lf 828760191729549348) (lf 16846119099) (lf 16846119099))) (node (node (lf 963870385950048390) (lf 119857707090010) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 3825541145) (lf 927836088755142700) (lf 3825541145) (lf 3825541145)) (node (lf 68725987057749) (lf 13556768842) (lf 68725987057749) (lf 68725987057749)) (node (lf 1056881) (lf 7231952437086679138354) (lf 1056881) (lf 1056881))) (node (node (lf 188431) (lf 136347495333904) (lf 188431) (lf 188431)) (node (lf 97926090784102505085681668) (lf 8265069188806141919290) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 6778560549) (lf 103363220307976) (lf 6778560549) (lf 6778560549)) (node (lf 3391803) (lf 108864268189756) (lf 3391803) (lf 3391803)))) (node (node (node (lf 13221601413) (lf 3359103) (lf 13221601413) (lf 13221601413)) (node (lf 33538124898341) (lf 100061195714584) (lf 33538124898341) (lf 33538124898341)) (node (lf 100949364644899552838074382) (lf 9150566962934502342742) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 139104933028083) (lf 6789203541226405904404) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 1171595) (lf 100066497495094) (lf 1171595) (lf 1171595)) (node (lf 33538930286629) (lf 927827292662120476) (lf 33538930286629) (lf 33538930286629)) (node (lf 64327135158293) (lf 1004418176765280294) (lf 64327135158293) (lf 64327135158293)) (node (lf 139105067180221) (lf 936852081955274788) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 14698111123) (lf 117653515730960) (lf 14698111123) (lf 14698111123)) (node (lf 11585104750433446281242) (lf 102259682132020) (lf 11585104750433446281242) (lf 11585104750433446281242)) (node (lf 1135030266232520860) (lf 15838576735) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 3178765) (lf 8707773027779420438578) (lf 3178765) (lf 3178765))) (node (node (lf 270365) (lf 109958679560208) (lf 270365) (lf 270365)) (node (lf 113812943986823) (lf 109958679658568) (lf 113812943986823) (lf 113812943986823)) (node (lf 16644882600) (lf 7231790286609372577804) (lf 16644882600) (lf 16644882600)) (node (lf 3342661) (lf 8117477227315245695044) (lf 3342661) (lf 3342661)))) (node (node (node (lf 7305658333200028598407) (lf 113260637044752) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 103915460059277) (lf 963883575726948376) (lf 103915460059277) (lf 103915460059277)) (node (lf 53331750412365) (lf 1062924286098661384) (lf 53331750412365) (lf 53331750412365)) (node (lf 16577880279) (lf 7674692292762348781588) (lf 16577880279) (lf 16577880279))) (node (node (lf 10134659219) (lf 1008916280780783688) (lf 10134659219) (lf 10134659219)) (node (lf 30239992635415) (lf 900812291967615016) (lf 30239992635415) (lf 30239992635415)) (node (lf 9076798001593970114710) (lf 11946156082) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 9335178535360133824700) (lf 1062960569982205988) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 85837127663781805736280076) (lf 92362466721808) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 8389107771) (lf 113255335444532) (lf 8389107771) (lf 8389107771)) (node (lf 12987084341976450695200) (lf 6789068426640514777096) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 3522845) (lf 107764488110136) (lf 3522845) (lf 3522845))) (node (node (lf 1466531) (lf 1117005965339246608) (lf 1466531) (lf 1466531)) (node (lf 13490512069) (lf 1135020364117164108) (lf 13490512069) (lf 13490512069)) (node (lf 9224444023324234301610) (lf 93467883945996) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3490127) (lf 111063962566726) (lf 3490127) (lf 3490127))))) (node (node (node (node (lf 1204357) (lf 3440993) (lf 8707854109065387671632) (lf 1204357)) (node (lf 2751782949) (lf 900805692213133336) (lf 2751782949) (lf 2751782949)) (node (lf 981897982089117834) (lf 1135043453861691468) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 1958119) (lf 107761535320076) (lf 1958119) (lf 1958119))) (node (node (lf 9597722763) (lf 107212853379100) (lf 9597722763) (lf 9597722763)) (node (lf 368657) (lf 8264916049926136627228) (lf 368657) (lf 368657)) (node (lf 123159329751240) (lf 1004410478975811604) (lf 123159329751240) (lf 123159329751240)) (node (lf 8389615723) (lf 134150351650836) (lf 8389615723) (lf 8389615723))) (node (node (lf 10000416900) (lf 117660831105108) (lf 10000416900) (lf 10000416900)) (node (lf 66524279136309) (lf 8264961094718503436332) (lf 66524279136309) (lf 66524279136309)) (node (lf 1810525) (lf 945863680263340100) (lf 1810525) (lf 1810525)) (node (lf 2023647) (lf 7674674290458467172394) (lf 2023647) (lf 2023647))) (node (node (lf 8117288054694580748428) (lf 1116987273641295888) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 1597507) (lf 1135007169977614390) (lf 1597507) (lf 1597507)) (node (lf 1892515) (lf 97865662087176) (lf 1892515) (lf 1892515)) (node (lf 3326251) (lf 129754720993336) (lf 3326251) (lf 3326251)))) (node (node (node (lf 2483101701) (lf 3375481) (lf 2483101701) (lf 2483101701)) (node (lf 90068884532266470469812234) (lf 94565516541976) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 44535388872717) (lf 1117005965339525198) (lf 44535388872717) (lf 44535388872717)) (node (lf 16846315699) (lf 9003074034455920082956) (lf 16846315699) (lf 16846315699))) (node (node (lf 81000834017453136196747268) (lf 94568939651116) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 1089971177395601554) (lf 900805693018800156) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 133605092909203) (lf 114355585286180) (lf 133605092909203) (lf 133605092909203)) (node (lf 68727329366109) (lf 11945787428) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 10330428896601853558792) (lf 123158389456992) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 136901614297257) (lf 963864885774172204) (lf 136901614297257) (lf 136901614297257)) (node (lf 68725987057693) (lf 1062972121162809418) (lf 68725987057693) (lf 68725987057693)) (node (lf 17249018081) (lf 101167015591986) (lf 17249018081) (lf 17249018081))) (node (node (lf 1319063) (lf 100061195714576) (lf 1319063) (lf 1319063)) (node (lf 13423386818) (lf 8265105217603160948794) (lf 13423386818) (lf 13423386818)) (node (lf 1892551) (lf 108860778528776) (lf 1892551) (lf 1892551)) (node (lf 3350935) (lf 8707773033276978577468) (lf 3350935) (lf 3350935)))) (node (node (node (lf 4764803079) (lf 107213926793251) (lf 4764803079) (lf 4764803079)) (node (lf 59927477723179) (lf 927851479636181016) (lf 59927477723179) (lf 59927477723179)) (node (lf 131405666967751) (lf 9298167937122211463254) (lf 131405666967751) (lf 131405666967751)) (node (lf 16913441010) (lf 97866467393556) (lf 16913441010) (lf 16913441010))) (node (node (lf 1695887) (lf 107214598438966) (lf 1695887) (lf 1695887)) (node (lf 64325255864357) (lf 1116978477548601372) (lf 64325255864357) (lf 64325255864357)) (node (lf 64327135043605) (lf 882798991828877354) (lf 64327135043605) (lf 64327135043605)) (node (lf 141304224719037) (lf 891820483057057828) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 1286173) (lf 138546786795536) (lf 1286173) (lf 1286173)) (node (lf 138001394393267) (lf 1135009369000722484) (lf 138001394393267) (lf 138001394393267)) (node (lf 1826911) (lf 1062970465587028060) (lf 1826911) (lf 1826911)) (node (lf 3326221) (lf 129754318340146) (lf 3326221) (lf 3326221))) (node (node (lf 6509830169) (lf 5637767184) (lf 6509830169) (lf 6509830169)) (node (lf 8486466157489772093634) (lf 8265123239698251857992) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 7315742795) (lf 8707529812508821061644) (lf 7315742795) (lf 7315742795)) (node (lf 3260743) (lf 8707800059272789360708) (lf 3260743) (lf 3260743)))) (node (node (node (lf 79790579942186610048679940) (lf 119859854393360) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 103365704237196) (lf 1117005965339246616) (lf 103365704237196) (lf 103365704237196)) (node (lf 62127843434569) (lf 1004400582834143244) (lf 62127843434569) (lf 62127843434569)) (node (lf 16577650871) (lf 7748515297854340235284) (lf 16577650871) (lf 16577650871))) (node (node (lf 12013723795) (lf 10939433036) (lf 12013723795) (lf 12013723795)) (node (lf 11437512781245968695318) (lf 8265069178910537269288) (lf 11437512781245968695318) (lf 11437512781245968695318)) (node (lf 51133398212635) (lf 846777891391242296) (lf 51133398212635) (lf 51133398212635)) (node (lf 1056879) (lf 1098992666072973348) (lf 1056879) (lf 1056879))) (node (node (lf 103914386186389) (lf 927833887449874448) (lf 103914386186389) (lf 103914386186389)) (node (lf 4094074925) (lf 119852807913524) (lf 4094074925) (lf 4094074925)) (node (lf 123709890896033) (lf 765686706262540296) (lf 123709890896033) (lf 123709890896033)) (node (lf 3490079) (lf 7674737348549831868472) (lf 3490079) (lf 3490079))) (node (node (lf 88255274378863047984037892) (lf 136347495596048) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 13490495625) (lf 7516880972) (lf 13490495625) (lf 13490495625)) (node (lf 68727060930605) (lf 8707664920497642422284) (lf 68727060930605) (lf 68727060930605)) (node (lf 3277139) (lf 120959567364166) (lf 3277139) (lf 3277139))))) (node (node (node (node (lf 1204359) (lf 3539297) (lf 129756465823826) (lf 1204359)) (node (lf 2751782921) (lf 1008892084880637976) (lf 2751782921) (lf 2751782921)) (node (lf 44535388921925) (lf 113257214541902) (lf 44535388921925) (lf 44535388921925)) (node (lf 1990771) (lf 7748542315054057996300) (lf 1990771) (lf 1990771))) (node (node (lf 11476787339) (lf 107212853608476) (lf 11476787339) (lf 11476787339)) (node (lf 7583637521) (lf 85767007666204) (lf 7583637521) (lf 7583637521)) (node (lf 123159329751240) (lf 945837291984273428) (lf 123159329751240) (lf 123159329751240)) (node (lf 16980599027) (lf 11140382756) (lf 16980599027) (lf 16980599027))) (node (node (lf 3691192343) (lf 13087146068) (lf 3691192343) (lf 3691192343)) (node (lf 31339772715033) (lf 7600959372857044434988) (lf 31339772715033) (lf 31339772715033)) (node (lf 53332555816989) (lf 1062957271447494724) (lf 53332555816989) (lf 53332555816989)) (node (lf 8658067577) (lf 8707709972986590625834) (lf 8658067577) (lf 8658067577))) (node (node (lf 8117414157133615890572) (lf 109955995041808) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 680003) (lf 900822185693216826) (lf 680003) (lf 680003)) (node (lf 1990851) (lf 7453313342881852227592) (lf 1990851) (lf 1990851)) (node (lf 3391797) (lf 9003074058645175894072) (lf 3391797) (lf 3391797)))) (node (node (node (lf 4630618117) (lf 3539321) (lf 4630618117) (lf 4630618117)) (node (lf 129205167038635) (lf 5100699672) (lf 129205167038635) (lf 129205167038635)) (node (lf 59929625468997) (lf 117655261069396) (lf 59929625468997) (lf 59929625468997)) (node (lf 68727597867093) (lf 846758097832935444) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 774704907278172292) (lf 13086851124) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 31339638579221) (lf 981870486714155036) (lf 31339638579221) (lf 31339638579221)) (node (lf 1089988771729391762) (lf 1826852) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 114852675792889672658288700) (lf 882806686598234148) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 3959660571) (lf 85763786211344) (lf 3959660571) (lf 3959660571)) (node (lf 136351858475176) (lf 9298167914032467279916) (lf 136351858475176) (lf 136351858475176)) (node (lf 68725718491165) (lf 14966980688) (lf 68725718491165) (lf 68725718491165)) (node (lf 3260675) (lf 7674692309255023198258) (lf 3260675) (lf 3260675))) (node (node (lf 1269903) (lf 102260219002896) (lf 1269903) (lf 1269903)) (node (lf 1630279) (lf 1008916274136842312) (lf 1630279) (lf 1630279)) (node (lf 16577781959) (lf 9002947931467330224136) (lf 16577781959) (lf 16577781959)) (node (lf 3506497) (lf 9002947960054632546364) (lf 3506497) (lf 3506497)))) (node (node (node (lf 10134560903) (lf 107213926793232) (lf 10134560903) (lf 10134560903)) (node (lf 7315234853) (lf 113254932774936) (lf 7315234853) (lf 7315234853)) (node (lf 131405532684431) (lf 9150593986731289870426) (lf 131405532684431) (lf 131405532684431)) (node (lf 8121147495) (lf 7231952420594004721684) (lf 8121147495) (lf 8121147495))) (node (node (lf 44531361882121) (lf 963872585778118714) (lf 44531361882121) (lf 44531361882121)) (node (lf 64325524299797) (lf 774711502401011752) (lf 64325524299797) (lf 64325524299797)) (node (lf 12618104422856248573974) (lf 1004418177033715754) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 139104664527069) (lf 1062957271447273508) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 51129505521685) (lf 900805692213133328) (lf 51129505521685) (lf 51129505521685)) (node (lf 1126003273486450858) (lf 1008916274136809524) (lf 1126003273486450858) (lf 1126003273486450858)) (node (lf 778319) (lf 6789032397843495747592) (lf 778319) (lf 778319)) (node (lf 3326229) (lf 7674692312553558081592) (lf 3326229) (lf 3326229))) (node (node (lf 15100813469) (lf 7516815376) (lf 15100813469) (lf 15100813469)) (node (lf 8486466157489704943750) (lf 1117002666804641864) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16846266603) (lf 882782497342259212) (lf 16846266603) (lf 16846266603)) (node (lf 3162443) (lf 9002956971651933814852) (lf 3162443) (lf 3162443)))) (node (node (node (lf 110512261111941) (lf 13087146000) (lf 110512261111941) (lf 110512261111941)) (node (lf 1062952877763674252) (lf 1008923970718318616) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 62127843434513) (lf 1004417075508805644) (lf 62127843434513) (lf 62127843434513)) (node (lf 13872528070710259515448) (lf 9002893894868871446548) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 14161436819) (lf 119857706909772) (lf 14161436819) (lf 14161436819)) (node (lf 101717107859607) (lf 981877085260431400) (lf 101717107859607) (lf 101717107859607)) (node (lf 138003542139091) (lf 1004418177973239864) (lf 138003542139091) (lf 138003542139091)) (node (lf 1007711) (lf 15838576676) (lf 1007711) (lf 1007711))) (node (node (lf 121508719730843) (lf 92366493253648) (lf 121508719730843) (lf 121508719730843)) (node (lf 8389107741) (lf 981902372551442484) (lf 8389107741) (lf 8389107741)) (node (lf 1153045214564941984) (lf 882780298319003656) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 3227941) (lf 111063023042616) (lf 3227941) (lf 3227941))) (node (node (lf 30239321546759) (lf 117655261069328) (lf 30239321546759) (lf 30239321546759)) (node (lf 50033081294923) (lf 1008923970718318668) (lf 50033081294923) (lf 50033081294923)) (node (lf 110016824868412175078228012) (lf 7674674273965792755724) (lf 110016824868412175078228012) (lf 110016824868412175078228012)) (node (lf 3424599) (lf 8117504252211544850506) (lf 3424599) (lf 3424599))))) (node (node (node (node (lf 1335435) (lf 3244397) (lf 134155183489116) (lf 1335435)) (node (lf 31338833158153) (lf 819747494782369816) (lf 31338833158153) (lf 31338833158153)) (node (lf 51132458688581) (lf 9298122896727891165262) (lf 51132458688581) (lf 51132458688581)) (node (lf 7718199347) (lf 114358605185036) (lf 7718199347) (lf 7718199347))) (node (node (lf 13624500363) (lf 107213658914856) (lf 13624500363) (lf 13624500363)) (node (lf 32439284441139) (lf 85769423585308) (lf 32439284441139) (lf 32439284441139)) (node (lf 63228026216531) (lf 1062930883168428052) (lf 63228026216531) (lf 63228026216531)) (node (lf 16846315739) (lf 909820588183601188) (lf 16846315739) (lf 16846315739))) (node (node (lf 14429642899) (lf 1008923977362178134) (lf 14429642899) (lf 14429642899)) (node (lf 3825639449) (lf 981879282807177260) (lf 3825639449) (lf 3825639449)) (node (lf 68725718605901) (lf 1062958370959122502) (lf 68725718605901) (lf 68725718605901)) (node (lf 8658034801) (lf 114360618450986) (lf 8658034801) (lf 8658034801))) (node (node (lf 778273) (lf 117653515960336) (lf 778273) (lf 778273)) (node (lf 1728707) (lf 1008908577555447866) (lf 1728707) (lf 1728707)) (node (lf 7315693637) (lf 9002839845076273135624) (lf 7315693637) (lf 7315693637)) (node (lf 3424567) (lf 107764756545596) (lf 3424567) (lf 3424567)))) (node (node (node (lf 9463472261) (lf 3391869) (lf 9463472261) (lf 9463472261)) (node (lf 3020251173) (lf 7516618776) (lf 3020251173) (lf 3020251173)) (node (lf 44535523139655) (lf 136347495825492) (lf 44535523139655) (lf 44535523139655)) (node (lf 68727329169461) (lf 1062930883167944724) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 774704907278172292) (lf 123158389325876) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 64325524299827) (lf 1134992876326453276) (lf 64325524299827) (lf 64325524299827)) (node (lf 64327672045651) (lf 1004396186532397094) (lf 64327672045651) (lf 64327672045651)) (node (lf 139105067245805) (lf 990893079265738788) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 10537361547) (lf 100059182202896) (lf 10537361547) (lf 10537361547)) (node (lf 32439015923739) (lf 100061195714612) (lf 32439015923739) (lf 32439015923739)) (node (lf 139103053766813) (lf 1062972121699680338) (lf 139103053766813) (lf 139103053766813)) (node (lf 3350935) (lf 8707746006181656166450) (lf 3350935) (lf 3350935))) (node (node (lf 1826959) (lf 109956800512016) (lf 1826959) (lf 1826959)) (node (lf 98531217785703672605851654) (lf 8265069196502723313736) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16711999657) (lf 134149546344456) (lf 16711999657) (lf 16711999657)) (node (lf 3195205) (lf 134153036005436) (lf 3195205) (lf 3195205)))) (node (node (node (lf 13355835527) (lf 102265520603152) (lf 13355835527) (lf 13355835527)) (node (lf 33538124849165) (lf 123151745384472) (lf 33538124849165) (lf 33538124849165)) (node (lf 8781650092566125265038) (lf 666607518017028104) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 16712130803) (lf 101165002326036) (lf 16712130803) (lf 16712130803))) (node (node (lf 1204243) (lf 927851487487967304) (lf 1204243) (lf 1204243)) (node (lf 93091568025198314593337364) (lf 92364614303784) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1108007568553951430) (lf 1004406082942500914) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 9445872513900345131228) (lf 1098987168514752548) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 51131384569869) (lf 1008892084880637968) (lf 51131384569869) (lf 51131384569869)) (node (lf 1548349) (lf 119852807847988) (lf 1548349) (lf 1548349)) (node (lf 1827023) (lf 9002641686692668473352) (lf 1827023) (lf 1827023)) (node (lf 3375389) (lf 7305793459875714990136) (lf 3375389) (lf 3375389))) (node (node (lf 352291) (lf 963883575726948368) (lf 352291) (lf 352291)) (node (lf 44535120453641) (lf 981897974504865868) (lf 44535120453641) (lf 44535120453641)) (node (lf 16040943787) (lf 1062926485121433612) (lf 16040943787) (lf 16040943787)) (node (lf 3359055) (lf 8707854102468317904964) (lf 3359055) (lf 3359055)))) (node (node (node (lf 109962438189190) (lf 113260637044760) (lf 109962438189190) (lf 109962438189190)) (node (lf 16040419471) (lf 1135043453861691416) (lf 16040419471) (lf 16040419471)) (node (lf 62128917192781) (lf 990868890211549196) (lf 62128917192781) (lf 62128917192781)) (node (lf 16712130805) (lf 114359142055956) (lf 16712130805) (lf 16712130805))) (node (node (lf 46731190542357) (lf 10939662412) (lf 46731190542357) (lf 46731190542357)) (node (lf 828762948696850582) (lf 819749693805723692) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 138003407855819) (lf 1004413780195098684) (lf 138003407855819) (lf 138003407855819)) (node (lf 2105595) (lf 7674674288259443916838) (lf 2105595) (lf 2105595))) (node (node (lf 103914654638221) (lf 819749693805658128) (lf 103914654638221) (lf 103914654638221)) (node (lf 139100906021021) (lf 123152819290164) (lf 139100906021021) (lf 139100906021021)) (node (lf 876645) (lf 1062924286098178056) (lf 876645) (lf 876645)) (node (lf 3162407) (lf 7748569360841078079544) (lf 3162407) (lf 3162407))) (node (node (lf 88859811120682653817520134) (lf 119854284357648) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 99739700883462732043010058) (lf 1008926169741606988) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 15906717868) (lf 9002839847275296391180) (lf 15906717868) (lf 15906717868)) (node (lf 3440987) (lf 129755928952906) (lf 3440987) (lf 3440987)))))))
set_option maxRecDepth 524288 in
private def p28173 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x138a822c0c720890ab60f382ac8563079c15843d787360f5a1e9c39b07a50f3e1cd83ce87a30e6c1e84411873a1042209c39d082512e61cf84b889bf157426f44e18aba13822bbc5590aed14362ad850c8a13156c28445078ab6141a285c55b0a1515d62ac85748ae715642b945798ab215e288cc39b223143ce1cf90f2a1c7079487150658aba4192849c1e721251f6e02387daa0af078c82b512f80921f2a896c12d2257203c3adc8330eb544a610585b5050d449e0768110a24b00ec1d551238b8e162c32547f9902a1fe23cfc8330f3d448611883549057190c1d587c51055447e0709104a23b1d54415511b8296043288cc0650b760f5a88bc0cb018e009a1d5c391075544562a887290acd42be23f90aea227444c26384c31ce1444e74284cf1fa5444634d853f0dc512de1cf84b6a21f071c1b2813702c93f562638fd48ecf1eec3b3510d82761a5424e84f08ad715442b5510b901e20c64198830a21316c42e3501b80b2010403c4fe19d223f84262901aa20f1c0438386dea20b0e4401d8105219a0eaa25bc631096d440e2ae866b0792139225bc0f7096d44061ce85e50b3543fe02c80788f1f1ebc3c750fd81da12e287dc013003601e287cc01700f143de77884bd1da943d602c820aa1e7156c2ae84b2a1e316e42da8712a1df08c41ab42a183c20a82876c4c51b552eae5678365175543ae1cf80ed096d2e8e34e8358957b2af41b28ba2a1d30e7c25b474590121d12873c69d06b543960a08192a1c7179404f823aa1c3150424c50df8e2e18e435b50dd850a436e307860b0b350e9e1c883a6a1b3436486d8e11084238b286dd0d921b6107c70950db884a436670e8e1b086e382a86bc433085e10747e34b4381b2036c6ab4a4194962904189832b168529065258a41062a28ca86ac6230c4e0d72869c42708463f7a868c037219d08be0ef808d045d433e2cf83ac8f8b20243e2475590121d52196c32d0c8543363e387578f5e1d5a824c5bb2091432e2d880c0a1931c741c646e981661ba402e8026a18f0e44216859f075143163c38772a18703043958712a1830e6c2af855d07ad42fe341868b0e252cde119823508251e4e41c87928be32cdc2f785f118112cde59085ed166d16762ce85a50b423f8a2ceced70b3a3b6285ec59b0c8e17ea85dc0f709751efe3a187bea17300c41d450b78736017c06783d6a16b3f2c21b9008a1673f2c21d8e1ea163025420750af891611cc4e6476190821d82060c6990d2e166a05ec0bd001a0302856c095082141260f19048a14b42b47e790a51f8542b685684230842388a856cff908763852855c5e10822103400f869f0b3542a634485c6a14f04e427950a588521084706445d8abe033c22e50a3812a104a850c53f07021b9a84fd09f1f9e10e4711509f886e10f4706509d9c42403c21d8fcca13717642ff50998f6e204e40a8812a12f01140748026a12b1a5409d8346876701241d950938c6203dc15741978c42166c330864c832b06540d68196a1230b1426780e1020d0f062d480530781423e109908d83de20ee03887750e8720ec3a1508b81d642260229087830a0422842c81f0eed420e3fa88490eb14206015843501ae02aa83fc08d045941f60ed803504c607ca83dc5d104a217d283cc0b702da05e40e05077875217dc83ac7c1103f20b440f507382fe02da838c66f024a0c0a3ebc7d710721ef2837c0d51b3541b600a800d00f50ed62cb83b4a0d718bc35382b0a0d3131c0718106a0cf169416c81f2a0cb19bc09284e2a0c71de43a9c8210ea51dae0d587fd10821daa830c67f0d0a1c4a82fc0470765417608c8659026219ec82dc75d102a20d282cc1b1035e0a2438683048227045c32d82f10cf61e6c424882e821b1a6c28440818226003c086407f8102002c03f457b8ab215ea829c39d20a5415e2d8822305ee0184105505581d20422829c5e5013e1042074c0e901ce070222ec61108b9409e2af861108c11ba60b681790166070407390268dcf1b9c37f86e8a04f078c05c802702da05e4813503b83ce40ea3c2c55f08b91cfe39f87848fdf1e0c3e8c8090fa11f2641c87d68e671ccc3e447cb87320ed23c3c8390f0d1ce639c87ee8e6b1cd43e550518e761e323c0c83b0f011f6e1cc83ed07651cee39d87da8f131e0441d87888eff20e43bf478b905a1e2a3a8c8250ea1413e08f8123004d4136090811d004d412e34d81430a114126032820aa08f03ac15750458e06410e119828694970c84185831f1495410612b8255047e37a281fcef704ba377281ecf67097a3e2281dc0eb0c4e0aba81cc1af036a064a81bd0371ed2108c7bc5037884e10e47b0503588763e6a79ac1b1036e064a0f7c1db03dd3c9679a90351e4940a6814903705660b1c75650379e6e0ad47635035a06a3b3415a8f3a9e6b3cd416582b3058e3aca81ac2b9059e3aa2817c4eb11f13c967928f359e6a0afc16a8ea69e6b3b0c15d8f349e4b3ad479282c31eb940ae817902b206240ce5db848b137540c6242846f17c140be8178c0513ae121c5dc502f88ca40b65e98481138d119623c847d08ca278a815c47b08fe11a45df50299e5a3aec15d8f56a04f01840e050258e0a1bfc0a685089b87011c1da4d51808a0442016c02d1aa200ac0178dc29aa300b46b080351aa100b601680330072354a811c1d50719) (ReplayFast.packedGroup 6 0x37f412a8ec08be717c462d85f3180940fe81f825704aa38a28fdc12509cd458632c8676a007045c8b04fc7a1b220e47e3843b200547e607a80f1038147de7ff8e2908463f6a8b0c721039e45828fac00b002a02fa8f9c1cd06e61c7418f838ca3e305041ad518980da46228f7c611019e117a8dec11b237947b60bd80e8a3d7472479251e98f4e1eca8c3c37f230d479e233848108f226f28f2c141174546ce313864ca31746cc0b350258282462a404c6112156033c1448809040608141ea84608ed3032c104828881a71bfc81240d1826e0714069816101a203543b4875b0255034e3b1875f0eb61cf4069812aa3a7474c0a382aaa3c701340ff51e1892646fe30891bea3bf0a0c8eec1bb060d476e0368130a3a7424c8e982aca3b303f40e18164a2e7072423f9172a3af1a4435c514da29a05aa835c2b120d618c428451d58e0e19a433790eb0a11474e3178508a3a3010403d51cf823a0bfa8e6c29f2129472e14f8346a39303ac15551c7824a13928e2d133213a1ada8e1d117051147061cf839d0a0d46fe0678288a37b197417751bb88ba438c85547e98eda1fa28dcc1b70f0946de3808703235546d63b38166a3671d943d551b18ece1ada8d7c045016d46b60fa822b050945a6100828505061c348b451ab84020a248b4c1bb060940960a69169204946a611890ab819e42aa8d3c0ab0e9e1f1a8d2c041211e009a8d1cfbf1cd2133c7cf51a1a11e01e28cfd09d226546761d18fcaa33703ac08751998b2219323fec7fd1019465e3b287b6a32b45741d551478e5a451a8c9c1b10af54646384914ea31f1fd4405856aa31b208c30a51298e5a44a28c5c23121cd45ae09b916a827f04f409f8026a2d70db48b55189822e04c23f0c7fd0fc1461e0a090e6a30b1c0438386e4a307199c38951818c561c4a8bfc11705e145f63818288a2f71884326517984020a128bbc231229e1d460db90e68acb1d444088564a2eb09ac05e51738a5e1c6c1de517184621bfc381835b036e453a8b7c70906b545b609b916b8d260d228b4d09306b1459e0ea87290ad5459635c916390421eca8b0c56b225604c28afc2830512182c11d515d8efa1f1a8adc53b0aed456634a83f709e5455e11a85e6a2ab0e3486781309703413418249a7934e2e028a9c6a70a19454602280b8a29f08c414349a78532269a8a6c7630eb604b23b3c7671089452e09d86950691452609d84f2a28f075c2a08578a28b075c2bd51438286142a8a0c607088544fe2dd83d4a27b1a44279513b81fe059289cc70d09c944de1a4822b050d44d63db88130ad544a62a090caa21b42641de50d38d36142a868c7310f79433e3ae87b6a197075c2bb50b9893a13c2855c611050d429e39c87c2a13f108c769509d90422032848c50f0aed423e02a805703811bf60d586fca0ff005403c482b8b4620aa83cc3c509c941de0638282a0e703dc31882b0a0cf002c00b8110966f208435e46e9808a1ba2426c04520f1212e1c890769093078c8944847805e423a2b3c7210acd044e18d81129083427c84e483f8aa6443241cc42921a520ce21d90d0905b078c86548298722433a412c391217120562e9907e90130e7459b48038aa6429a3ddc03920cd15a601f9072894b0e748554405807642420f5c1db03d508b60ef822c88030e5420243bd8aa215a20ffc1dd03fd07f60ee81fc83f707740fd42a3872a10020f8c1db03e107b60ed81ec83e7076c0f941e183c20a8a1d4c39107510e961c883a4875b0e441d64397872e12921c9c39307790efe1c983be87870e4c1e144a1872e1282254c3970951128e1cb84a289e7154c27944438aae110a3b6c7bb0ed91ee63dd87b88f5b1eec3d647a38f761e8a0d5c81503551fce40a87f28ecb20543b247e7902a1f9a3d7c81510051d7640a875c80131ebc004477d8f5e1df23a7c7af0e9d1d36404874c9047209441147e5904a1f923f8c8330fe11e6641987988fef20cc3fb47d590661f52410c841107d1ff642087fc8f4f21043d3479790821e5a40cc84910311cf6424873c8ff721243fd47f590921fd23efc8490fbd1e9642487a48f3721243cd481d904220a2403c82d100d1f6641687d88f2320b43c8474b905a1d2a3b8c8390ee11cc641c87308fd720e43f546fd909a1bf240dc84b0df9206642386fc8b0f206c2c347719032161a3b7c81d0b0d06ae3b781aa8edb1dc40d547698eda06aa39ec7690355002639e80088e6f1cdc00447318e620022278c55309e113562aa84d489af155426b44418aae1102223c557088d11162ab8444a06311ec81843ff872a0ffa201c39508050ff61ca83fc894f0e5c25351338aa2159a2b1c5510ac515962a88564a237156c88d511583aa4452086c55b021943d60f190f49b870e646e1510183ca440287ec39f21f908be2e9822ea1630e7485850bb8c6242ea851c39d214541f62d0907ca0d7079c83550ad873a42b21e0c39307810ed602383b487670e641d9505f8732417a825c53f209511862af8460a2630e746e145058ab614121d8c39907610ebe1cc83ae882b0e7420a440f873a103a206c39d0819411e0f3904688b7157c22d44598abe116222fc55f08bd12ce1cf84b28417078c105423b83ca08ea155c1e705550abe0f382ae89770e7c25d44b5873e12d21eac39b07a9139e2ae84e689cb157427244e38aba)) (q (ReplayFast.packedGroup 6 0x4cfe99f83e107be3f0299fcdaf07b636aa99ec1b5035e063a917c017023e48ba99dc5dd08294ce62ea859aa66f089c03f53358b660f4a999c05f03814cc69988487090a11e44eb5331a662280423d89d4a663122423e8c04a65f4cbc06d80d91ab94cbe6d980d51c3d4cb69968e4f057638f2996c2d3057a3aba995d32b05820b647a5532b9d060b0c7265329a3020ac2993c1cd02594c960e381d1039a24da626c5510aaa3132567ca1b02022b3a991c36106ca2a72990c29f05bd40462f2809f0a7e104a775ce811dd60b64808531f8c12166a98ec7090f094c6e04e84fd08254bae01e92eaa633024c11d51378e061c2436f4135826a06dc89b5317883610fc5f153158c360a828c7c721039e463c902531385b20b14652531184d602ea987d0b11a514c362ed8286a617123c69b53098ab2157c24a53078c4e192a636c24b18d94c168668106a18b1fd441747bb83b61eec8628814a41b08c4906530388d22bba831d0c5045d04168318104892315642af8490a35f06148d7523fa47e07c2082c03902094c060c38544a4df1dfc3a04cf1807a49ba66eccdd056a0b1c66f4cdd99e20aec66e52b9897a107c95c52ff863e433e09690cf07194bf631d8c40a5f700740844847809a211a66dc2630492336a969c5590ab64b4a3c5c0eb0211161e0ef85d30b0e1e2c40a52f9887e187294bc369252d4b8e0a792e2a5ef010487c810e8a8f06242ac855b0a8d1eb62ed823a8e6f15642ad87370f591fa636d864e89df1fa422144ed89de13b437e52f584aa32da979c55d0abe332c88c8d1ca5e315642ad851d0a522ffa253c4eb094d4bbe31392d981d60ac2950c5a7254145b60a781089037156c2af90b08fff20c440d45498ab2156c36b85488f5b370c2ac81b30372156c89792d88e6f1b6c2a1461d80a616a41df44f18e721cda004c61b0eae168c1c882c5080a03843228643038604e430e81e10542148c278836d022e1ffc402879f0f5a1db4900800922d94bb6896913296bf2d8454b851716bd4b6e2ac855b25b54bae1d6915d25414ba62ad855f013e179420a45478db6151a973c62705614b962ac855b25c71aa42a452e188ce11cc5304a6d94ae11fc53652df8aba156c85d52dd807a48c41d64c79a2c61ada637c55d0ab6037c07180e118f231bc31884baa5b71b5c2a152d78aba156c96b50f38c4a43ca96cc18d0a894b5e07684b4a5ab31e463790bb873e42ea969c6dd0312151a968c55b0abe4b3e2ec840ca59b016c1e852cb8d4e05341ad52c984da02f22fac5cf0b3e17d230ec61d0d26078289fc065227d4b1e02981fca58b16c495452c38b121712944c089084e4a22960c2630f754afe3c3822c9acb359416182c51ac135966b282d91ae14af62d783d2a5771a6c28252b989d62faa95bc5db0bfd4ad62c5820aa567176420852b18bca104a042c08503554abe1c08278a55b022421480aaa557050c28652a78112173c95352a985e6082a953c42905454a9621d83a8a3f719bc8fd52a3802a1042950c03d03e5356e01a802f1ab54a7e08880bf803a02fa94ed0a707594a6e10781ee8f031e043ba529989ea43f294bc36d0c894a56391838d2527014433b5291803a02ea2fbc5a50c3607c415087930ee5129e072861f094d022e21085cf0bed01463dc883680130774045805100114a3e1f485c4a51b1dfc0fe525f807e497a83ac00f003a02e22fac3ad20ea17d2945c26303dd4a262758402a10b42142fa52878c4a43a2942c1f122ba0ea2941c03107561efc03852818b1217ea93fc189021549f6324927b8b2217ea93cd05b025949de2ec90aca4731b5c3244ad9a4722b6288fc4cf223d49d62c8864aa4e7189487552718016005c087526fa32a07c2936c1110702193a935c18b04e149a604380aaa4cf174c1515265801e1f2a931c4eb156d1f3e39c87cea3cf479c2328bbf08d62712930c5d92145497e03d925d802a02e292dc77b0e9a02ba92cc44920a5495e27a90a2a4ab016c1ea5253811a174c20146418ef22074320511d8c4a1922589c5d90bf5209e0f5874b01551e561898b128633186c070831905421e543c98755104e0cb6196810486330c5c18c8105223a190a928c62705592d3e1b28b4ea49f061c040524d803a043a3a5c74b0eed492e2e18332a493061c6a852478c4a2a8636b864e95272a4c1b38aa0a48b16bc1ea52438c3e03941cb524181da043a91fc81d0ef148f602187caa477189487e523986220c4c50e523786e6432240cc693103148d61b3811b0cba0a7c18582ef219248ce3cd87b0a46345740f7522f8b160f4c915522d83ca078c142522b895e139a8c0c62f230148a632d829f061e0bb235cc6930d71489e72d8f8705b23aea821c027222e410a912c03903d5488e05281c502cd48861438289046a08142cd521f8e02139290ec5db0bf5486e0da850ca43310ec73852178cb2046426b5215829a1a9c28451c58e364712909c72f0d19484639790caa41f1a4c1a3520d86fa439a905c72f092615ea904c1d3090e15aa903c65d02360bc2902c1190cb21352901c79f0f51462e2d383aaa13b427435e4823826e0db48c5916c8c2b203c4088831104619ec37c86148f4715ac90087a3102d425e82784e48be7024c0f290968be317cc2f88b34a0070c6c80152018636045c32d82f0a3ff097412b8dd2a3fb) (ReplayFast.packedGroup 6 0xebc8ce485792ca170c42b505ba0b64c9a42bc85727094f167c78f67087637e242bc29926f6215c4c493c52229433e0e690cea78b196408c832b039a1c9ca1b937e90af183c305885712ca1c34a1a937b278a196c08b832b039a1c9c9bf9115286f040431d9402a86b080409290650c620c1aa19c201065e08a29c4c117039e0c349c4543184020cbc9ea50cf81fa0dc486748578532215aa17c4e309be048c1e9542d873e0e6c26f542b8c1e17123cac32b0f2950a6092830720ca079c1cf86310b35509e01f807ca84b0b5c77c54238c1e171aa10c2c51d5d2a261eb8063060d28b608c918f22c2131c8964a0b9512289c516810314154866312864c8cfb3a3490c8dcc8cf319f43768678a83f1b6c328485790ae21542cd541d8cb219eaa0dc60b0bfd50661b386930c6e1ada26bc1d506e2135aa0bc31f134d4fde27293f709bd5056607863b16c94eb628681b509cd2a160808a849e473c8c9d647678d6e1d9c0b24fab87ee3eaaa09c63f134d50463498344a81f0dd419590c8a33f467c35c540d9062208474cc6391d31502e3cf82ee9e4708fc12b8f22a8130dcc84c54078e2e47cc1b98639166d41061958321144d1fc63da87f109a10976820825ca21b1ca40e6852b221a47ca0b4c0ff02d1501629f9142826301b40985403a4f219da2b2c7210ad503762b280dc960b049418344d582361352546cb05151a2a7a582c0fd01fe2dca546c10115992a265828a8d15112c1607e80ff1609400e58893ff20062ce2a00c49526554ff624593fca7ff4dcc4c653fd88e62612995d32b1dde38ec1628eac9d331ad437986769bc33a646e9823f1bc13a6612a82431d310f061e092c6a7f703f45675083851e252a1dcc11722a9096612982591bb904c608c83b9210604c29fcd1290c054fde08f84b8877304641dc53f5836a0c1a9f9c50b0a0a051c87453f1851e26c29f7c36f2269135e29684d6a7db1ca426bd10d20450ee61dc865909ad1e8e0e787a2a7d71c942b553e98a76142a9f3c04f00e10c565c3831517ad204639288110ad54f9607981c0966f2cdc3d953e39fd20f747e553e186be1b829efc5a9078520a62108828a7bb4b1c78253db829a051425c53d982624f5e82d86768f034b1c3c081f0a7ab049418253d38e3e044a9e8c03d03e14a369468772a79f005c03d53c788e22daa58bd3c7162e11dc4c053cd86fe1b929dfc03d277d4f2e2358b22a58f16a496353c9835e15ea9e3c48908de26129e2c29912fd4f0e0e3837721914f068fc84b8a77f48c49ac5269806a4ef493440ad806a02b49dec74b03dd4eee09c91b523ad4ee66de8fdb07ba3fc26b6c0fd025535966b28d6d0582364a0cdc7030aed066640883bc82d305a40cc816a807300e40f7413388c615ea097c133033604ba6f7c1a102c92b5e1618dee92cb0a344b28ad70526263288cd119216e0a0a000c00107514ed614893b527454ede3919154a76b0a3c18589b095e30c7c570446795e2119c57c53ab80c2082a12ec25d275545560e69154a7430a449d0529f81224a7a9d9c09501754ec61478a02851b0a4414653af9afa3ba41f08ed48f7f05341ae446788ce2bb2039c7bf00e54e469c88d7ca75b3bdc1228ea2a7573a941218ddea75302ec9c5c0c72715097612e82451ba1457e39181cd22bd4e9e14789e593ca280423389d6a74b073476dd3a507193b4e6bd8edb1da54e96028867aa5fb18e497e4351836e0d4414153a3851e26929d0c28f138d0a36147828d12ed4e7e3ad879f10624d3c09682c50ced4e7638b86390ced4e6e06c8ddca733003400a807ca72f0d3418353958e42073c2b5539384020cca9c8c2171d2d4a7e0b980b68fa310844124789808a4a7a3c1c78903f90f063c187d107814e3e3088492a4670a644c04edf9b020f7476f52019afa3b541ee8edc9db70f7476d515fa40248cc1c64a29862a28a21a8c3510136457a9c6c18901014e2e0498282a71303f4896d12d0ad54e1e1dc84d6a70b0a6449d513583aa44d29c1cb0b064a28ba9c0c18501014dfe14c897ca22b0a644c35099a22a426481151358e5244d4811537d8c2212529bdc299131d4a7e0c2929ea29b070c8a64991853226429bcc20106092a360808a8ca55b1d3495653778532260a058c65b0cf502b6058800301594dd61f5805b25794dce23a8b26a31b0fc403f496585320a544b247ff8ffe19ea408d18d10214dc69b88321063e29ea9b8c9a726df0cac51f536d8c72302a9b5c37316754da631c83211eb94d9e4d3831f1461380e70184211c014d962118e08a6c7024c05d5361807e02ea9afc44b21594d7602d83d2a6b7038498a46e983c61ba218cc2d10631410e9169042a443436c910484b8b3e212a9a9c66726a517de16185f68beb10842fa51898396462299cc5ab26714bae2d392eaa51700d494552c183b64b02045c59f0115456609d91588acf15442b353598b4e4d62978c53325e1356e01e8d5aa457199c915502586fa4092419c391106520560ef8814a0471ca4811504b8ab6412a9acc03d07514d5e129823f1e254d5627a8412a6a716642cb904f004e0f2c27251c78cde471a9a8c5ab0b5a1c4a9a7c65b05dd4d361bd934b84624b2a8b9c093011e0a1a84ec7250bda42748b95349803a003c0c080b8a68f050c284534583ae15d29a1c2cd05a236029a0c58d0b89))) (q (q (ReplayFast.packedGroup 6 0x84c6cc42118422360a41dc04d107551fe71e81291d7920ee017883b03e101ce412803100e551f681084c3202d20ae01d84cf1055512e318944a904f021c1248826a46716949344fb58b3e1672790c70d285a137c25590da946309742b54a298a2e2faa3cac795145228c278bc31b246538267048f1704923b2a711ce231f6a0934790547ba3f212d2a3cc70d0b6650bc1034e878e224f02739ce87098639ca9dfc5a7277d51de32d82ec86971e941a55269849249a2a3ac39b07320fcaa39c23102820dec1ad547184620df4138546f81da18ca59bc373166e4d92a36c4231ee951ae6cf80d51bfd51a672f8ebd05823cbaa33c5dd08961032a32d34f238b06841a350d9853a0d0a7e3c6370a4e471241cd0d91f8e20e421e84391f91518e29e90ca80a318e402891f2966f14dc59b405180a219e2a30c0512739517e6fb80d51b3151760f2826e83ff014c0ff513b8a6a44ea35cc5ed0d71516e0d78576a8b300fc05c416b81fa05aaa2bc46b1851458631c871703a20c8491b805122c151560c590caa8a70b4c74154518ca23a3aa27c5d50bf5135e39484d6a89b41d46a8544b81ee12e2a24c53b0dbd3fae6cf83dd1ed93f467e8831f064225327e8c9a7065624f26dbced3059e3f447f583dd1b6d4f7e02993dea88f00fc03d496392c60dcc1bb895492c7258c1b889a8a88b06b42bc544387ba3fcaa20cfcb201610847fa543f8022007c05c4067878e019a9e5cdb327963e0292ec00b24b950f683a82b0a75b1c2438693aca33f1b742bc452f8a5e467a9f2c71101de4f92a1dc727071950e6391838ca86f3d2c15d8eeea86b3b1c79b82c31f6d503e7038fad2813108c7cf42eb822e0baaa01c64d0dbd4ffe2d983d69ceb108c73a4eb19c7e0b1475853b18c4e0aba567d3b1159d39461618e509db71c8c76d53fb86f64b629f8c04f211b00bc84653a58e464e929f1c02f107607aa9f0c04f009a3c229ebcfdd05863cf299fd33f27c636ca9e5c1291cfd081e2d983ce8033006400a800b040e413403353b1a7f6040c5395097a85a425a555c36106e20dcc55545f5807a17d250bc1cd038e075450b50cf8232433a9d3c1e504e54da6391872717ad4d5e7fa8fcb200e4ae4804416b86e24d948cb816aa4070dcc9b4514d838e0dc49b2919702c12aa65548a9f06ca2d32554c37106c22aa2848c5dd08210246048808f038102de02380b69d43017c1e94e99853e46f262dd3571d8e09047504a01836e0d724fbc32b0fe9258690183428be315ac2f893d7210517c69eb856b276217c49d38a010ad625949e5938721b60a3c0e6872313da506c4eb896118b627da4b0c70d225250d44b093f101fe14cc054914c94030a3c5004677a85a248a2f8c5f127ae15ac38193b11d320a3c50281cd281e1ecc41087b510620dd44f687230c6e1fd433b89610de6075c84886b69d330c949d14c5ba746316608c8659064a50da2f8d3d7274e15ac62c8c5b0e2e0dd419581cd071a1ed43d988210be220c438b8e9916fd45360e187090e060c6c08b9233229a18d49f05279a4f219ea5adc46f08f62d6a9f7c637246547fe07f8adea3fb47fc8fe53a78ad64f5c9d893d70ad6420c2b593a3064a4e9a9ebc2910ad502c618d80b0a73f045c32d939ea74f15ac9d185610c224e9c9f748578a52215a9e5c291051e21d29c3c291051e21da8efc1e503c6079c8ef4faf8e363eba9c1c5ab0b914d960e3837107194c7e2638f7ea5db078c1145293895618ca86fc21d1b092c1e29394088acb073439192370a620dcc2b287b30de6208486f4b0396060fdc58347f581fe07341bb853521921ed43db875b0eca1fd2919c1170cb6500a8cec1af09c5442e2958b22964f1c6c07e8b269f431c2438682a51f420c1a390c52d1645159619591f30c724a4a058c1cf0aca442c39080b08ecf14d43b351158102397a801c0811cd13ebe0e781010a4e4bb27d0c1b506b937be07f9402964f14bc42b4a2d83c6079c18048b1a0e6419242bc1c32266203c406875b0ec21fd66f7812c8eb3183498f4131839604c22b5c857131a2cac2b58a2f10ae259451681d1161618445938101063e22c45978119025a1d643ad87f50f6a48dc59d91291522433c2e186ed270e2c6a458c85712ca28b438688af1162436c585831f020207443088b27018a183ca188b11022e04b43868b0b164e155c3ac875b0e7a1ed491b8b3b22522a4409c85c3166612aca174a2d90ae28bc42b8b3903960cac5168b2f023219647d04a2d90ae0cac0e58611164e031445788b121b62594106860f0c0a1c342699435162228b49e58fae945b50d4588811703962c9c062855707b228b48c4942f16761d6425591290e7a2ccc09c8a909f5f045c32d90030cee2cec8948a9101fe04b43ac879b0fbe3eba33bc7170c6e19da801c835105e1f9c3cd8faf888a0f041784fa196161c8ca1b4a2d8e2e18dc5168b110636196c9eb9188945b080409293d5060e0c2458591f306e60a7408087a38f6a1e6416f456b90ae2cd459589650ad618449ff85c31636125c8ce8b228ad72cd459588af1162436c5178611164e4ffc4c680c50c0a2ce40e987210ad6202c3ef8445101e20c438687a3165e4e0c51647a396721c849ff898d041a134ca1a8b1120061e8c03683c0962f3ebc9b28fa090af4454308885724662c5c9bb8493233b) (ReplayFast.packedGroup 6 0x29a42318c4504321c34384845311cb486c271421988c631141e6839b14d2154410c869f0022239447d83b114a7244c1d18d108433118c622821909ba153c38981bb0f0a0f341cd90650aa233ec9988a53170a2edc2e28bd321861a2c5ea8b130626309a67dc551043d08662318c45079a0e6c534855109c61c1c33384550f0a101c2cd88e508c631142718a69080e0e6c2a882192a1d11560db84550a19311627084df03761c3422f4c25a932198c8ce4c23a2ca0e32609d19707192b0e189927894d329a45614bb5988a2fd424189f2958715542a989f305323112534c9ff08c6352ca848a690aae0f144f0c55313c20a646114a698aae154c5da81af0362075c27294bb0e1a117c6098c2514d22b0c07f9516976b52642bd87010e061cb427294c91769309e2f68cfa976b155c2a98c27182527fe2a989ff2a562ed424189c2aa57154c23d848913a527fe2a98bd1180211f44ff55098aa2154ca8885510aa6155c61084632a1247baa91c47d17fd325ea918d0f099e325aa91c4c32a4554a60dd84e6aa4f06dc286552589062fdaa91c4c7191946e628285070e1246e28a9c14d22a5042e2a88557158a29ac63a80ff1a12323420e810b008a31caa22c72d28895486684842b1a55547e20b84191a2954764f58483186d546e5fd8bfd0c6e2fa2613c5570aa6309aa22c53b288a4fa2a8cc41b1a2d31d621584c3085e105c2678d2b18ea324ca408d22a75b4eb422c469f8d3e1a8c2cd5517865649e2a7fc4cf099a345293cc6fb033e06a437892788f9f013ca7f87cf0725429e2d190a6aa2b15542a88bf7179611ec625551393f618dc4fc5511979e31565ff847b18a94bee00692fa843f087c472550f8b5a199c2cd4be597ce18dc5f24c27984a18dc6134c7f886210d43e5804718fd000e2ab8553000554363978572a9f7133464d4cb98bb2166a635cc6b196232e420e94fb1955542e2198c80a9ef00dca7b87d7075110062ab8553011a174c20055098aae154c2aa855118860f1461055078b1217faa82c72d0ae5540e21a8c7a87ff14f49a240038f9a1ccc3ec87bd07fe000c1d454f78aae154ca7b55018992350a29cc5530aa214e2853c4c30756429ca7fc5530aaa186425054fd812a009a29cc6af0a7153ee2ec9354a9f3155c2a985cf07f953de04483fea9eb00ec26283a7214e53ce2a9855501c6128aa78c0ed004d0a8630f82a0a537169c94d54ef8e4a0ef29f6c1d527d953b63238758a9d7199438942f18ca61c3417881f505114ac604f92b0a9d30194a745291801e4a42725c011003e02ea71cce3905b20b0c72554e98b760f4a755c66b09c938e671c82c51d55535ea6b8284a9cf460415654e58196082aa09c6372825538e82994d90821538613380bc8c5318b43148712a9bf199c389862d09cd53765f98b5d0c722fc2a6dd2b320a653660638286a9af031c11d54d58b62082a8f4c6230c421c4a1a2d1e9068933e667c81c0a9a7198432f859aa9a317e42cd54cf893246eaa66cf891f22130c7b354cb878a41e4a64c1bb08bd476e0e591daa98f16f406054c58e561b7aa61c48d29830f148f754bf9e5e3e441618ebca97b136c03183d4a977198c27254b98b6e1c4aa5bd3510b89500e2c89402a88752bc2e54feb9fba510c6df4f739fd63dca103d13f0512184410354b58e5e15daa01c69928052bee9168027222e0164144497992f20a6457d428b83c60a2a5a9c48908ee2d4aa59d37f161552c693a85fca93b527422c54af845252b62d885c4a957162c2e254a9a67e529e2d785c4a9435284a52c299051e2caa9d0d3a113020a6458d54a394060a3c59c54a193da0a444c353a385224e8a450c8a11146009aa4fc58b1d4152761ea805f0f0931e61b9871d18f247ca206c5e1081947163da87b10f3e1e948e282eea93722c483854998e5e15eaa4bcb7305322672a4ac5af07d61722a49c5890bae42fc2e35491843a4a2aa47c1a30885521e2679194a903061ca404fb58bd23ed29f4c69b27d150c63329430a45f199c917528b8b424a2aa02c69b28094f5633793d4a6bf17749af522b823e48aa8f2c37f23c913b62a984ec89df155c27750a5889e4cd26e8d0a51ba210b421a841b1c155216a429487085a10d46f854879bee10ec7b154859f0a3dac2178dfc88db18441ce846d212140c620d8f609f933f6471384231ff938762118f669c1310e42158df680fb003c00b807c9bc7092c704492997420d9455d4261924624a424e8916849709841254dd58bba10326e8cdd1083a10bc7e44dd19c26105c70e446d803e436a130c265049e09846e8424b88da37541258de288db098ca434465a90a40c4232846d17c552367e5948b8872387aa44ce1f1fea108c7e55485a06211946024807900e1f0270ac41f1c294c0e290852d18714a162d3803d2509376e6ed84171bb1119e233948508fe4c0a5cfc365173d06663928198a90f09441328e9aa90b2bac2398ae8a90710d420d8e18a4cf023493353e3a2364aca8cad2a10b4e00f48ca515d843a4f8a72ece571cca130c72e510581c613148824f8ba54245749ac4f659eca133c2628f8a9ecb3db42638f649077084c41d5481808a449a05fc00f017d3a5630c86449b072b941b28a86843f086423c848511fd086647d847b125908466c18219042235ea10cc219043e3a526c1ceff1d76)) (q (ReplayFast.packedGroup 6 0x153c8f4463d8aaa154448e891f0aa6310c2a7869b29da53ac3898b950d020c34645460d81fe053c2aa8551123a247c2a98c430dee153c0d2819f0de21834627869b29da2de4040831f19161a043894219843e154c0cf86f10aaa118c2b991450a1e086453a8ad113e62fd45bb80a502d70c7c0b542198a1e087c08586350dee069437885550a76086431e8a5b142a251c1bb91b1244518f610f810b0c6a1bdc0d2819f0de215543068c791535183631a841b86ee106a18bc5af24a9087e2318317036206ec10f860d0af6154c2a889fd18ae18f4a918bce8c7b198c83c460d843e0c5c0dd810b0aa6154433981330c1a2f3c8bd90788c1b087c09985530aa23152099c317036204ca10fc3170362118c2bd821e88af10bc640421f862e115c10f86630a9e042c8f4864d0215116e6a1842b086634448988c7a879b1c1c26c8454843f06ec2a784630e26116c1cd83cd078a154410f869e88b7139c27f845888af0c5c0dd870d08ae13921fec3fd08b517364ba848315f1116e68a842d1a9d106e29a91b122750ff621584311a2d0c5e308831708c6117c1e289fe87970e7465c43178216153c23186110f0a117c1ce8407079a47a42cd9101051507a620d8d2d082e345a085c4631a9629a408583fd0c7a15cc2bd853b035e06c418b85cd15860f2c3c2845b0e1a1834304944f07360f1427181e919f612ac5ea88db0b35173618b810b08c618f42bd81b1035e29a41fe854f13ce173447888ef0fe9279e43588690feb12b43fa870d0eb212ac27147f58d3e1c4c3c28667080e166a2e6c31702160ff4241847d29862f1a18bc55714a6042c231863d0af606bc53485730a7645141fe8d4b0aae153c4f386632976484c1848c2509ee1c4ca2785cd03d20c5a2e6c3e7075d0c5e2ab8a5717ce1fd455941e99a9629a408584630c7a15cc2e684f5062e07a231ec63d0aae27a4529cc1717b627ee24189dc93d3155c6a5810b0e5e1cb431e89e797ca279c6188637185d279e24189e68837106c2168d0893cf27a431b89e691f723ec9ba8bd48c7b118c1fe863d13f31c0c38094ca8c7b118c53483fd0e0250b4256810b0e5e1712256c58b0b1e0f348b243fd821615541fe84ad0e5e31445fd848313f112b62ab855514a6155431e810b08c615ec0d88a691a960f2c25645cd98ea546468443cb875e0f2c1f3845a843315544fd821917f90ff60858a691a96155c2aa84630b9a1f3c31b83fd0ae615ec29d81b1183e2b0c3c243fd9a961f3c31b810b0aaa1cb41fe8bfc95870f2c0f44a53983a277c2418bdc8f9f155431ed51d17d11736339810b14d2352c2aa84630e0615cc29d951b2a3a0ff633986372a2608662418c52821729a46a5846302160ff410c84ad83d2117210cc10b043215542a8863d08c647bc08543fd8216086453485550aa2118c1fe84ad0b9a18f61e28c348b9b0e642aa8551186a12ac4899164895b0ff410c83d91a96155c2aa83ef07ce318c69c87cf1a350ff61fe8d4b14d2042c1e583990432118c1f3845908b61c3425681bb20f215542a89525189512b62aa855110e227d41e284ab22c90ff66a58317a25e0c5a1e5c7cb009253ec6a184f5062f326c2638d388217086418b806b021608641f385570aa229a42aa8c1b120a241c18b83cb07b2154c34f84ad0956166c2e68d1b18c6349c02783930f9a1f641fe8401083633642ed8d46895b14340da83e709c1102e0a3802680d715442ab85c114d62bbc4f1806b18c50f2e0859131062e155c2a889e318c6035c63d410b8aa2155c5348d4b182a042c0f4cd110986132469c84f51a85042e2ab85511a96305431e8d4b03d2155c2a88a690aaa306c60a94fb1a86102c256810a83d3155c2a88555183629a420584ad1a9607a400683cb185a501408843cb8aae15441e58c1483d3155c2a88d4b182a07a431ecc2d079718fc5b441e98aaa15442ab8c1b14d2102c2568905120e086418b846307e60f2c01380450b5e12ac2cd849b1a963054a028ac517c214cc6e885f918d62da459281e90c762bbc2e18c2a8817155c2a88d4b14d20c5c10c846307e616bc2aa8c1b182a2414483869f0a1a06d42718663177d0c5e6a58a69043248f42ab8551120e24142aa8c1b0a9e30549ba8a53062e138426f8c97036a06bc08f950f0a1a102c8d243178aaa15442ab8c1b14d212b460a8d4b043248f448283d90a9e471c5c88a53158601dc020803f13c629ac57794fb062e350c27a810b1e4230b431b863d185642fc6148cf519e631c424194f69587352c53482190aae154460a923d14a6155460d91c7172212ac483890517a606d48278a6b184e53fc285840b0b3616f45618c2a94a7155c2a88907120a1a6c34f8c2d0b7a294a613c5550aa2155c60d8c1517a6048c6a58a69043248f425684f5021630b431b8c2b0b8601e2085ca691a96155c2a8853f02162f825e9cd4b0aaa15442ab8c1b29762efe615863b16d1294e31b8c2a8433155c2a88219177e294c2d785510aae08645df83d326ba309a10cc55104322ede4e28bd309062eda8b2c75908b2117c20381bb1d56166a10cc21914a70ebc47dcd1107b6346a10cc21914d25454255839f0aa20f348b28407075e166c52988faa2cb118c22e4cfb8e064e0ca1582270d19086610c9514984f002c1d88bd59a220f846314b85836a06ec98e850c8433) (ReplayFast.packedGroup 6 0x2ba311c5a1210a4a2a307d2ad0ef518361d08841085e10ac71646019d1a3f6c26290168b0707340e889488afb15742af83e7021515c68d3882488bf169491f8e9488b71c7419090c90f6a50343d944579fe6130c7f6441b9f223e2426184c71ece44bc72f440b808e02e2116c40b0afe15f43c1822c881707bc1fe87730b064afa1fed28d03dd0f36187829f0cb61a4c1e6882f27390f363cd87a528c90c8e8f2814121ca0644022919a83d3198c26f41a98c1e1c4a099cd551abe0b0c6a9410b8b5e0f3a035c06b0216118c205813308a615d42b981ad0e5e44741e6413388c601ac20583ff08a6042c09986f70aae06940cf86f10aaa115c08581e900d6102c3e5800d0266118c191857b03521c0437f85910c4a1044472432383d2042c035840b0f96004400683af1b86118c1ff8453073204cc31a86f70aae153c0d2819f0de206b40d785712206106c1fe832288371a7c959850d0c4a48e42cd86630baa1c4a0f4c1e90817155c09989e083d3118c03583ff08b604cc08585570aaa07a42c581a9035e102c56091031559102e231806b08a604cc08586350dee155c0d2819f0de2102c8818bbb1786106c527440b88c601ac2298133021618d437b8557034a067c37885550c0107a6231806b07fe114c099810b0dee155c0d2819f0de215540f4840b08af2b0460f8c110c6a117a205c10b0c421894311859108c601ac22981330c6a1bdc2ab81a5033e1bc461284e3036a1434284853d215a49f4205832388ae2aca0f4c46300d6114c099810b0c6a1bdc2ab81a5033e1bc40d481d703d22434445887f083624020f4c4630aaa1bc40cf81a50aae1bdc085813300d60c8c1cf84530d3e07a42cd44538e5a14ec2b941e988c61554378819f034a155c37b810b026601ac19181a90c6a153c324872f0ae613d4229845703d2175438986630c03304460f845f8836299a22bcbe714ae106c5ed445380d6075c099855712b62acc2418ac6864706a40eb81ad0c6a0c8c3248c251822307c533841b15810f3628486ff0ae50c8e29d810c835315ec2ba94990d9a1922035c1330216155c2a8806b079a29ac2ab8551182a2b1407f81a90d12170c5778b6901020c8c64541a98aae154460a8c2b0aaa306c31a86fb033e06a43788def06120c4c5c891b320e1102e22984571a2d052e0a5840a843f00fca7e406b80d6162c22f406b8c0201ac2ab85510266154c610821f17c214fc616850f0286241c48285551836042c31a86f70de21a7c2cd8625255641948569053172229ac22990d50d662e9c42287b9033e1bc41898367071918062a881330aae154c610821f0a7e042c256c5910c9d117e2ab85510266042c2a98c21043e14fc327445b826623ea229c435085a31ca035c1330aae154c2a88c21043e1f2c021800d02160ebc6e18be1120e2414035869f07fa4acc92392aa87fb540c6a3421f87fa370c08583fd225e155c2a8813317c2154c610855518361bdc0d2819f0de21fd446d8143120e241410f85890cd6116a1fec10b0266155c2a985511842236c0a18907120a155460d845317c20ff410f858908be40e488191e688bf1b642fd445b832a116c36c8ba706f6180222dc5e90c6a065499e835f0db229ac61686b5107a21143d287b9068e0e3414e830906260c0c5c84453821604cc2ab85530aa2308446d81430aae15440998907120a154c6108be107fa547c10f8589215a548210fc69f0796142a10cd1b50d6d04ce099821f08c627e410c83cd8aa24cc45db421f8aaa08642a88bf71896120c4fa421982160864099872d0e5e192210cc13308a61cb439783cd0432087a22ac6b722c650e210fc5550aa6311c624810b0c6a1bec3788a75043e19d441b87b923e62dda10cc13308a61cbc08586250b161c0c380846304320f142e244538aa20f342a9846302661c04381810b0c4a15546218219078a54421e6c10b0c4a04cc38186ff08c6114c1e6845b08aa04cc37f810b0c4a0f3428481b50e0215542a884e317ed115609984630dfe042c31283cd0a1206b42ba445388b211543c243cd8266042c36687030dfe153c8308650843354a422f41338216118c10c81330c1a0f34312862108a61f3c5c284e288a7042c1e686250c1a153c23191e908a631121e6c4630c1a247425681330432153c2a88913079912b61cf839d07364eb21e6c759095a459434f859b080e1e141e68712923b04cc10c87cf8aa6154461c41338266183610c87ce843f154c2aa832b14e90866231860d0ae60864306821f0aa6155429d8bb491b7188c31293468c1b183410cc2190ce61944085460d8aaa154410f85531886118c08582190ce6236c3068bf70a7e2b4c36b8b790206020464f8435085a31a46e18c8c8c1b154c2a8855518861a6c48e891f0a9e18342038bf7128e2b4c2998d05243248545d7836916f1251e34d814320961894939859b0eb206440d894b908bd236e2a985510aaa310c34d810b08c61b6c36c860d17ee0ff489887f598fe542c6a7460da7e618948dc42198432087c2aa85510c1a29da31ecd3d098a345a306c21f043231342a985510aaa310c085860d15a62de408087f5189e412c939863c8feb155410c8551043e2de41b986a90aaa08642a8821f021631345bc81010c1a2b4c2a98c430c9e188c31287f5268e513c5fb8c4b0bda327c0c48d068feb)))) (q (q (q (ReplayFast.packedGroup 6 0xe6c1ee82e30036163410582231ee2190e185831310f9115e22b86431fe51d161cd8daf02a61e046c242e587361d141ee8f431ee20b9478447459b1e366c1728d848e830e6445a8597004a23141578f3d05860b0414f8fdd1ce223442cb80250026193c8f281108bd700c401e8d7c8ac3167c3e84153a722083c86f407180e2054c14a887684c336ac6d884211b79054e149807182a6158414c82610df601c42f6887a84c3054c1ec839b0732214c2b082910532170c13080710bd61d047e08dab009e423476a47418b2e0e6c1ce839f084236c47fd8fe7009e4a0c261864d200101c60a983d907360e6414882991b7a3fc47ed804f006201c43a187751dee19ee2d381ee84c3054c1ec839b0732214c2b082910532164c1ce85ff04c23f047e28dab009e3b5401780710e821e1c3bf8815258e3c64782826b04d2088c178838b1ecd09860a982990cf6098239ece2b08464002130c39b02a615841ec839d1dca35f476e841f009e3bd436b82611df2168c941467b82a60f641cd856105220a6401e85a703de2ff43bd874504c219dc6dd93e71fdd19de1ce839f083e12f47fd426182a615841ce839f0dae38cc3298bbf084609848004653804a49222b0c29910c90bc6a048e0684c30e641ce839f1f8a130c7fd415390a6170ca3a88770ac224bc246890b018a24cc0e881530656220a0a9c723091a194c33d8edb106a20bc3fc875d0f360bc444189231216155c08c9205264e1cf40a988971a0e0982178c39b073e47eca1684e1119e04540dd82f08ca7194c32c86768ac3158467d8494913f1c1c37f868c90a7227c14c885283ff16a40ff4e3387320e7c716d1131fba3a3c26290189c271c1c3704def8c0e0662529c53b1a2d293e5298a4e9aa706c46a94de98e1a0a126ecc39d073e23448a988e29abf10847fb4d5384760a1a68bc39d073e4aea3f0d1410fc2200a0b3c0a502cd3456118826e833b144c0ce4d078a7a24aa682c20d21f533ee308839b073a033c2304cf5836a06bc0c84cf387320e7c678d0151fb2130c80f4cd987320e7c80a8fd9098a3a2a495c1432381245e2988519125521ae4358299122d32e60679026992f0b547574c8da5ce41cc079810c969f18b4259413586ce1a4c09a494d86ee2532555c94d15562d3a645c3671f8d32067c38eef058e3eda1a2c693068931466288aec98ff31fc16a8a4e98ff31fc72082bf1c6531fe15e82d71d6531d68df93350511307e1188c1e98e71b44362871298e318a425c4c6b9f9640342678e7e9593144c2968525159131a66348dd9006e3b42634c035007a382a62bc5b70cc6495262ac5d50bae1c4a5cacb95291a10cc7074c538b4e2ff24b7c48308d225ba628c29912d90f261e48c4d8cde50a2501cc4d1405308614a8c209407280c4d24c4f9d1e38f41618e4e989b0a5414c896698970b3c1638fbe98934e6c7744a0585262812623d0db261a166a50cca8d1432040c51f494b9296288a622cec904aa381a61cc187268930c64c69373166930a68df9091185130be14a829313ad30b62108f74985718449ff4c29a0a60a12613c72f22892fa611a8270949329241898be8984b3b5477884c51c79252e149894a984324e414c8a2295a3047c5684c1f870e09e260ec6470b352ff601e8bfc982b2dfc24089a497fb48c41d54be9861628fa501c29315c125e64bc82950526280a5f2d4a305224dea5eac9ed05262bca5e9d1bf20a52f3e384828494932d0418f8a4897873a342679020977f38942618e2a976f08f405d4bb5885e00dc1d44baf811202aa556c59115592e9e0dd8288970b3e042168f8e895f0e6c1e4811f09c612bc2cd4b79970a2de25cac42b29152e4613c809304e12e1620b84231c3d2de67fa842f1c312dde3d6809705112da62d38cf0960b1b5c5894aef8dae17ea568c66309c52b1e2ed826b26312b0e3378b04955b08d486e4a9b8bc213ec2094a93889253a253dd2b12156103a53cc099089a103a53bc53d010129d627d840c94db082c02e828694cf10ec5338f3c94d311241e94a67886a3d24531c3ed075d296e3128a5789ea12e2529c2c305aa0b647244a4f949e0b041698f3a949f39ac15d8e5282cf04dc1b68166942b148c9dd49ff844e3e024fcc295053225ea4a6caab1525200627a923a8fcb15748c143bd929a0a6453d419d87ee1a5409d9159077a20040ce87e5088527d609b834293e704943379071060e27a6100833893cf013c10b85a900e249bc8f147fd808253c2279c4f314f2297c2348a6a89e74b8453643bd877a1ff427949e18de60d1a35cc7190d71256e2c5864e879b0dac1e64949819e18a49e047118e121c4438193512151251e27b84b2923f3d9472e491da9ba504ca0a49139226505c531491386420cac51b490d886610c470942a181ca0a822fbc0e50bed241e483909f1dc1241e20e842f1da123ee2ec841291cb16fc2cd48a5914a37c46fb84171be922964528f63083a3d82452c42f28d9091e6ef82471bd117be2f78c008c1b10b4306487f83ca097445248458eb24e9a41ece391e820b0473b47838f0617ea41bcf671f12131472f47f5a16610d42168e0e8f9f1f3ca418ff50852387a3e7d00b1c5210747ff47838b12171a22bc4571f811d662ca85fa8df7164c2fd428b83ca0a2a359c665060519d6391811920b65072019c03302b2) (ReplayFast.packedGroup 6 0x2bc5508070867b008400980b885cb2e147b3422f87320e74a0741ff929a2aaa038d1f700e23f142148e0e815f3f243a28fc5084e383a044c089015e07fc11788fd111222dc2cb8025002623c4088864f020614a436d8e8a845f07fc0578889116e165c012839900260e741cf88f10222193c0818a530db63a2c7388e85257239ea0ffc0af004a004c47881111c6502be453802500260e0405788f103b7043c71940af8b2e193a046cf67056a3cf2045cf2f05863e42044c03301120e647cf93590f82207c1cf8fb901163efc26188f08117165c327839f1f720e747d683991f3e1aa40458fbd0dae3eec68b902e811300cc012839900260e7404680891f8a4d643e3877d25420b4c0878e7a811b00941cc8013073e3f4c9ac87c70efa4a84169810f1d09022601988b703b6165c012838f07320e6c1ce839f058e0b4c0448e71265a397c73c85a726b20ac415787bd0f8a454c8fd82f30e6623e447a8e45093e16a430e83f90edd02260128013021d00ce17288a705ca08bc19e8ec9073e3bc41ce8ee507323b540128593002602346ee808900661d1c3a787c90f8e0ea42bf928903fe3bd2019c033015e45b471e408d85ca0234751822f067a3b241ce8ee507323b542cb826b1dee173c42586a90d623be4325868907163af219ec3991daa009400980370076377471e810902da061c8e08ef508ae23e2117c3991daa00940098403045e023475182e507363b741cf8ef1073a3b941cc8ed50042164c1c7833d04ce213c11d8cfb22a60d3445488ad1d5e0fec1fc8652867b0e747728ddd01120e6476a822f05ca0e9c3e3874f0156312446e83f100dd08be012839900260e7c87b8c250222062477a408d85ca0e6c76e839f1de20e7477283991daa165c012838f03be02342e983a50f1a08bc19d82b11d5e0cf476486430ca643dc77a8c25004a004c93f465381ca0e9c3de87c90fd61cc415183bb2485190e1cc8ed5004a004c201c037007637748438e3c874b0e7477285d3011a0e7c77883991daa00942c987c50e76100c2758ef503fe0ea41d28037184a49246ee41ff8b4607fa172c39f1de20e7477283991daa01bc01085930026107c21084231dea3bdc6ee936104da09ac05c86531d923a8c0a78e3d184a00ec07182e5045e1e343aa87c5020e0eac16b81ff83fe3be2172c39d1dca0e6476a84211dee108c6ee806f00424d841358ea304da3b242cb802506760cf41588eae83ff167c5778ef683e3131473d4071884207fa037c07126820e640f88ed50cee01c42cb802500de3d9c344832f1fba1d0415785a51e7a0b0c46082910c8501be1cc81f11daa01bc1cc81f11b5639c4166812910f901be0f8839907163e7c0378e0f004a004c843406f873207c46d5802f0cee0834172839b1f82013c1ce8fc504aa035404480ab0e921d343a1877b00de0c7c0f54677873207c46d58677043a3b5233bc89d05cb0e6c1cc82e5267e01c467d84928c8708341cd839903e236ac7e0804f04464804782858d805e16a41fe42e583e20e641cd8fc1073a3f140388cfb11be10fc7e582e511c623a42478a5311d61bec2f68fda85cb01c41cc81f1073a3f141fb875c83e307c403888dd03e201c4012801b0042004c17288a1052223a2172c1f100e2163444282e506ca190c46842e585ca00841cc8013073a19da321c58d05ca008400980b91a29163632181f100e20e74a02912911c6239c39481d50a2644cc40587fb0b1a45643aeccfb11bd190e11e82e50c8608340f8807111d61d743ba8dd911c60d9c495850f05e11dd60f8807111d61d7411e82e50c86083428f82f106e622d2178c399073a0e7c7648fad1f723eec2d382f1030e2ff42628e688ebb0b940f8807100420e64009839d110a0ddc33bcfad01720bc2172c1f100e20b9446e4457873a0e7c77284eb1de10b960f8807105ca22141cc839d08ae1d1433b8fc88e8b107c21c8e188cef07c403882e5110a23840c485970fd238ca22bc1850316238433b8cd885cb0084009839d029e1d1417280b908ad1d160a78643041a07c40388597004a0084009839f10c202e414780d51146377471285a717fa13145df926d1b99190e0f8807111360a5447445eb843a369a2c6d02511a1115e6d884231ab90b9603881f111b907fe21d8e1883e30b941cd83990b2648042f5845702a607c41ee8d8503fe1dfc3b9929b047a095c2ff93b883e3115c0a98399073648042d385eb073a3f9c2c681f104523dc43a288988b1b01c49a041f187320e6c9008457073e3fb40a985eb00e2165c012858d0d123fcc30c81f105863d0c157832f0b91115e038858d08ae088c2e4445787320e6c90085a70bd60b941ce864307ba08747f38f7108ae1d1616682cf056a0b1c73c8ff31e863e9c977834d06761d1478d464387320e6c90085a70bd60e746d88d9b0436190c16682cf056a0b1c6b58dbf1b1e369c977834d067636243a2c23f20c607ba321c3990736480410d82e508af226410088b285cb0e6c1cc801b0b1a0b8c900875d05ca082c11186431b350b961cd83990b2e0b8c01282af24021d746c785a70bd601c42c682e50e8a0b0c22b8dbe8ebb0e7c1cd83dd1fda165c1718025055e3d0c30f803100e2163410e875d05ca07c41618ff308af1a242e241f18b4e0e6c1cc8071073e07c49a087790ce61a2440e84568ebb)) (q (ReplayFast.packedGroup 6 0x2e0241fc01329d900660098018905f004c99c482d8026410a413c013244117ce00985f28ff3004c86d47e980264372374c0130dd11f86009882c8fa3004c86147a9802642f20cbc013032d030600980c08f1b004c82647818026413a013c013004d166e009859a8d770ddc9e191630d750dae1b591cc8e871ed43d8879f0f4a1d0a3bcd05314f63754a6c45f59a9234dc6898d2904ae184c2fa475384fa09cc518432d85a220743a9832c8eeb0e445da803721a114ae0e4852a822312f408840218b3e00823b7c37d22ed1dae1af8c7e8c1b118c306475d884653da3acc03d2535134e39184d28cf700f433d47558c5a251a2c1c1d50b051d260358d0a8e3701ac66946fd80d632ba32ec06b1a4116560358d328b1f01ac69a45658026007c88b40098aa60022297c71d166d14ae38d852e861f0c3c9cf44ed806a209a269c32b219d05ae0e6816a893b0cac9d2446d864a15921b1c379164d0d0638e9418867f0cac9db42e98a564272066c5332605019e066806685170c4c8af41d3a15644620cec1af060d046e29191d8803f046c145801f0929046e19f811b08da0d0423a887482370cfc08d828b03ce078c0f2922d05061c34302870910ea030c0db91df06ba1c940ce829110a906760ea885f10ba15440ce81d305d221e442c830b27da149c43442e987022164428830b27da14a443441d383ce078c0f28f371e260ba4781419d90be219c0f2835f093a0d9ca2e827110f249dc4319405033a21b208dc33f09a60a6419d8729051607941a0811b06be0d9c1b28363126a2254a2e8271245a49dc47f8605280a0674493411b818a074c0f181e5245a0a0c38686050e1206dc0dd91df119a046c189888082371ca481193ed0f6e143c3f3844508860edc1fa84e50a162484493865d023613b2269c29903ce078c0f2922d05061c2450088d886830a2c484433f803e24b414c887085d30cfc1a082e705d21bf2236c01f0516134c236887089a7007c145848b08ee241215bcead1d760adc71d449d90be0d94428446d88e6219a1b1c8af06c623621cec6930a3e0fdc8a4428b819e1844145401fa45a1c0c1ce801f219615043ac8749274e21fa00fc1e3003e30a491681e303ca0a0c0d887030aee48b40f191bf03ca0a0c06181b10e1a477c1ce81b70e1206ec381850f03ce07941ae857b11da221c4698863118e124c2ab8137038a11b447983e909c911b60f381e506ba234c47785990046134c08d90e90eda1434402883f11ed0e760f181e5245a1c0c14181b10eba15dca1f839d0a761d643aa439d80221f2c0f181e5245a1c0c14181b10b3211b43ae8577287e008c2a584b9093a09749d38dd1073a22aa24ec59503ca17fc36e826e873b154c00887cb03c646fc0f2922d0e061c2414181b70362166423681e706ba1d742bb850f287e1c348ef81bb018618142c7846309c642dc3b7839d093a1dd41fb88c910ce2354445811b038a04dc3b5883e8eeb078c0f28c691c2e3c747718f0b1fca090c043820f00a608b21cec88d10d2232c48081c502360e723b7c8d711222484481869507ee1f823aec703219607942a087590e921d5612e88450ad51d260f2926b1c951d1e138826f0bd2028450a474588fe4fb23a1c9e105dd1af63e588368d771af437586ba8e831844848473d8b62089487a43198076168c18c473b8026531a398d41d218a485a37dc187012a454233bcb7109162672329c48b08fe260a321c373157d18763cf8e988ba738147d9815b1ccd165e5ea8299052a25c22c9cc2f18a115fe610894a80274e1c0094567a29e06dc89044578cba115a289c7090dc513be332830489ab1c6c89944a9a06e37ea253c7070dc5127e34981d51915115e24e84d48807073c89643fb87b212621fcd12b0acd0e963f387af08d20fdca47913c873f502c3d4439d82720fdc277439988e637ba1c7c37723b2465c8f94165838e04e40b242f18d221c7435b422f8cca484a10ac23f04aa379a0edc1b90e25044601e85a7083e4a7425340dd8436085474b408987e21722037c5a727a100ce332830080430f6c21f8bb50fae4a9a00dc5550aa612a2009c02107b201bc00d801300f500962d392dc804301bc01280210732004c1ce8033011204440ed822f01ba0bc47ec8ffd084240749b0826d1f760b4c0878e8a85e324ac17885130a4a2442178c92b05e221cc43791290a3e21ea178c0dd12560bc448b838f21961c04397942d1232246c8b0890e871f24c428f892485e324ac89489250a3221aa06ec92b014222f442d80dd0a3e144c4619129117d03761c7806f00d2165c1cc8fd901ba465445f8cf32252193a117c1db01420444044806f00d2143c0c382f110b60e3c06e88bf225208bc45d40dd8902074c06e438f818a33ec45c42f183b604440c380890066165c1cc839d05e20b4c1cd8e711cf610845508e8c85e3076c088818b0a1e022403783991f3e3414178422f8b2e193c71941db8112164c1cc839d015e01c40ed822f0dba17ea0edc399073a022403880330b2617ec1cc839d00e202bc36b838f05aa076a1c7c399073a1cf47ee41db8dae009400981db11750cf65bc94891f8a10747074111867a022401280210026044471988bb111e02e41c7439b85aa0b4c747438f87320e7403880af073e0dc411786dd070e454c2a5433d8112165c1cc839d067a) (ReplayFast.packedGroup 6 0x1d5c3de879300de15f40de854f0c36221c0709315080a0b9c0f08645038607dc0a8916b0eea02143d541558a36168c39b803b099e0eac3e387570f7a1fac3e1806f04ba01a40de80e30c3241a4882839710560cb40aa905c8e9702ac28d85a30e6e00ec26783ab0f8620743e387570f7a1e4c2af825d26ea15f40de870b1a3a00843a5873d05c64d6c28892e9052f224466b40ab8a36168c39b803b099e0eac3e0881f0f8e1d3c037808720f6094414b80aa9137146c2be842f085a4b4440d8c82913335348798d3a907715f428d8417085a156c2af8cbb259e32b23a5ccc325d232fa037c06f196d1cde28d857d04ba15742af873680df15f428d825d0aba157c037873787b20f6c9668d1c80df06f428d806f0ef61f142d3803b0afa431c5da92850e6e320c20b881b1a5d1cde2af855b0222351496781bd0a3615f45b49285099e105c96d8d308afb09742be83f11a6d1c2e28d84cf007606f40888d450ab2156c83492e31d2915f62ac855f2615146e689923d04b912462c585c884bb1244984870b1a2634dc28d8c65196e00bc0de855b0abe22642be8c7d01ae1cdc69492e925a2103c12e8d49010602ac3a5907c8e6f035c44c81bd022235142af8737139a353421f85a510764bca2bec49126121c2c689889b0afa347244dc49126121c2c689881b1a52319469b88990abe10fc06d89cc913322646e18c7c9133156c2af8435083a35249678d288e1734dc28d8c65196e06f41d085a707e60edc979821310764a1406b870b18f9124624885590abe40ac69b470b8ab6157c20b930e8a370f6428d84910e16347244bcd0125be337a443c5a3110d22562c5864c91234b7c666451782224b946a241bd837a327428b8111271a35120dec1bd1a9a0b6465b488d84c610ec9df4517911a06f60de86890a2e46cc674488d9a9a2234681488f80b2222a446c2d5196d222e11192c491131a2419c451791120aec65b41bd837a145a444c8911a0632740888d450a8e32dc1618d4c8e1f0c2c49f41bd837a2222159c0410f1506f665b82c706121c3c0de82b3060604446a288750db6340a43ac6270c9d0ace43a83090222351481d854719ba32941598ca6911335341678cb6910f0b1488f43d78b5e0f5a43accb7059a3272385cc6507be34da382d0bb1a31042602081088ae316c42e4451b8aba157c08541078076041c86683a68a2b035c2b841b98c32186c0dc8cb28a2315742ad8ce321763492191c55d0ab633ac85d8d3e83734b7c65241b399c6339421f8ce082af073443a41118ab6157c38581570e0a143c28886e5259e1b8c0d981b9110e43cc191851503224bbc088415782ae221c1c085108a2f06fc0de81b3037233e228ac1b30372370c897818e8a2322242ac855b0a222ffc604851b17d9055e28a8156822332dc6898ce91a7604446944515a5ae34ec444855b0abe44bc68992b9097a34a458e92d125d242c412e45118a2a149c2888c028a2b2fcc28a8bea89d7046420141579112143c0d981b902ae063c2758a8b05222aea275c50f037206cc0ab818f0ab622242758517193a223c44544eb993a143c0dc81b302ae063c44485591572222c07e8a5e82af3274444815709d64b7c6a48cb7111a33a4448c2c1196d13ae275855b0abe4c3a275cd3b1112156c2758c0105222c7a447c0fd14b9223612b8b00911722242ac855b16bd055e2ad855f216222242ae8157111a222c85d8dc3111e22544488d3105b232b244acd4105b232ca448c4eb09822faa447c55b192a326495c8c8e9117222c6508c8505863222446cb6305222c02445d31319da0b0465e48879112156c4438811902214a45144811956e144455a44bb8b2217fa0abc6030bd2156c287855d036606e436c85ff032216242c885db017e47d425d90c10a1e06cc0dc81910ab6157c85888891116055c6488cfd1a32057493141578a1e06cc0dc8191102210fc0ab4811911215642ad855f17be2f8428b8ab282af327428781b3037206440ab88890ab2156c5ff8ab909d6057468041579a7622242ad855f09d6300455b8bdf0c0e055c408488b8372143c0d981911112325467f8cd102ba0904545488991162224694488b8ab2157c20c8427083e222c2478d0d20be31da445c41f1a260fb44454889a5a22222445c4191a6d22262ad855f2162352421e8c7c910f15642ad888715962ae428c8ad4910f15642ad92f1019a2fb2442c6110abe252235bc63f0a6a1ada028c32500a1220e75882d91ca12206006907e90ff00fc8d0452f864218e42f6852e90fb1c7429b80a502d521ee4ff8db2872f038c262839690cf219c08f84e090f30b6472348778cc61a3243ac11925fd046e09c811a82cf071429b816680c7018c99948738b7a166a438c13f031d21be76682c51d5121b623f84d68f0302d4059878090d7024c988486984ae10b49df460f84aa0354017860f2921219e26f91c70cce0aba1d2c51f0c0e0e92432c7190bda475a431c3810329218602492408fdf16c40f1868520c247a42f1859a811316c411280888b6716cca5c43c38b52014c1e187ef258d217e1909461246d004e0098c4690bb004c60e485b8026534242cc013238521560098aac8ffb004c3fe48538026239210fc013043d1a7e009869e90a3004ca87414b8026052a427c01315f504fe009813e9097004ca6948458026))) (q (q (ReplayFast.packedGroup 6 0x8f412c80bd1046228412980730482096c7768ea51afe3b5c049827b01b606f471f8245082e10ac7738efb0bca4d5477984c52941091614889d680e708f412c80bd1046094c7638ecb00e610b4762407384a622846ba823d04b2208c76582451d3609ec0de8e371d8e036c1ec8ec50b3e01cc75a8223051919de33b8b72904721a411e8259283645cc62d80bb047a0964a0d8287036206dc855927704a645cc41d88231142011476482411d3e35bc20b80db017a180c4eb90af032215044ea48a184b222849c588a291531df471d48a7a1561252451c03f176d228612c889d807e089487f405b80b653a463a48978bb6225a40ec9e90665094e12b8253103a3ef20dec093037a05e403081dc9137049c0704899851626c244bc8970bf9016602c9426912f09f42d8887e85530aa42cd470b8e163eda448d1ef08cd221e7d28da507ba3e7243fc5c510df212c0a8481d903a21a62ed823d0bfd215e3658296909b20eca0d91729077011c05d482b852e166a411cec504823a7240ec2531039207e01f936285a30b44766481d847e3c5240dd5070b891fbe04880ba8fd7096c77b425984b231123e8c0eb004d086609c869104311f1e3e387d1127a040c49b47d181fe04044aa47c7928a267407e895c8eeb4b9c156811d0ee9041608292248f830b341688ef88f2703bc093477d859a0b4477741eba4b607aa3bac4ef060a1dc62d685c48e9f15ac144425584aa036401a93bd0e9d1d5e07780e08e9f00d45d7474b8cc650ba39bcebd041e3c02394cee9201a0b0c7a44713a7060a22385c2d91ccd1c1616c8fbe8dd3078415745038bc210520edc50303b51ac662786ad85b21a8e1608f508c8b191416682b51c99191672d82c11e5918a616082cd1e5d05260a48145004d186e1f0821d10d101ce094822100e518662ba8573035e487a2fac48522cd17ce19791688b9f293c4378e368b67214484b4585880e1a8ca9384608afb040418f872906e2215a2afc239029245bc143455d869a41ca2adc72d22b5136626c84f709f2041c00490a48a2b00c421785148ab3168c892454f8a9e156474484c91cdd156625e84bf1ced153e7398e908a93170c95e409b813603822a3c1c7063e35b2295c2d9290d146e208840f0bc2142228bd47f1af9018ea5586488013002403145118012468221fc00910fd101600487ee877f00242d943a98012539a1d3c00918a90e5e0048c70865b002463941a9801206a2191c00928f50c6600494de85cf002499442a3801252da048c00901210a860048628852f00248f4425d8012524a0fcc00929d507de004935083c300248c041df801247b20eec0090be5070600491f8837f002484741bd801221320dcc00921e106ce00486e882ab002485f415180121f42088c00920c103a600480e8820f002438940e180120702055c1c706ca304c887408590961a32037c00902da4152010c00900c60f4a004ccb70abe0974004802126ea146c2be842f006e06f42d3806f19220f6c1d487c70efa0954950406f8a3615f4010842f037a01bc97592f5004101be0888d450a36169c2be8021085e00dc0de873707521f1c3be92a120fa097c03785471a0501be0888d4525ae146ca3e92d31a05008663e8009022235142ac855b26023272004c51b037a0084262800925d24b4440d889b196e4bac66d8c6d190500260048d4d0042038c28d84c50e6e00ec2be81bd02223514037842d082e34bc2a4883b029e4c148c5406f9a52146c01084c500761cdc1d387bd0f261ccc2af825d26ea15f423183a1037a06fc68e92f91996078c39e85b105c60a846748627002617d465b4021913200262be851b00de0084216841711360024288406f8a36168c39b803b099e0eac3e1881d0f8e1d5c38540218042146c2d187370076133c1d587bd0f921ccc2af825d26ea01bc106857d037a156c042800906463384967851102a24be414b8cc103ca176c2d8859b0c2e20ac33991088013146c2d187370076133c1d587c3103a1f1c3ab87bd0f2601bc12e8069037a15642ae855b0c36221c0708319080a07844158645252e070c38b800920ba14ac62140858e66157c12e937500de1cdc2be855d0ab60a7485d83231a324b3c28892f9198e01644458cf7043632ca010c51b0b461cdc01d84cf07561ef43e4855f04ba4dd42ae855b0042021405581df0ba2041c0a8881b25a905462be84630aba156c2889267036610fc38241078a36168c39b803b099e0eac3e1881d0f7a1e4c0378391037a186c44380e1262a20ac32287710e2e07e408940ab8042146c2d187370076133c1d587c3103a1f1c3ab87bd0f2606f408880ab0c36221c070840503c219140e188228157021428d85a30e6e00ec26783ab0f8620743de87c90e66157c12e93750afa06f414b92e90a22173c05586450b0a347421f82a3000e0efa055c0850042146c39b84cf037a04446a286b1112e145c0a7818b18de041a042c51b0b461cdc01d84cf07561f0c40e87c70eae1ef43f5806f04ba01a40de80e30c3241a474a9105065a0e5c41581c30d5a4172010c51b0b461cdc01d84cf07561f1c3be92c101561d2c04281510d5a055401041518a36168c39b803b099e0eac3e1881d037a06e432240218abe09749ba857d0a36328c9748511004232a2042c1dd0a36168c39b803b099e0eac3e1881d0f8e) (ReplayFast.packedGroup 6 0x13ba279c5890b91119e279832708cd213e8f7905280fb4e6403e884e93ab27545f084771809297659186531641139627284df023e296a529c58b0b8d293e25e901894631fe4514c88113c2213a512d21d04dd2876a8385c8943309742ff4a159f963e2c7744a018ff20a224ffcaed12da122c57549e9918621124f0c00f21f116ee2dd81d290cb205482892528e2f06bc0c64255883a095228ac3e10a291ade1bc86b68c2b1c5c30a4013803e004a42cc07322b910662318418904f147c43247e9a45a216233ac32b0ce91d6600f88268c13007c3f4429b80e60a6a2c2c6090b09157e063855e8c4701cc3ac431787d60c5a2f8c07700ea17c230ac31b27dd161e38f861487930f248e3426384c6188a1cac3950b0d09762ea825c8ad701cc2b544179ece3ddc20b8f8093633e046fc841d1eed1fd63fa8fdb1c5210bc8054237846e10b461642379ef6105c7c24145828a08da218cfdb1f9610c47ec4215842a489a4d7cfb71f3a133c73349939ec6396c2678f869223189c488494d843a36ca4a5c303145a1e323dfc4191fee38842118fcc883310643df436397da296455a836317e5239626088e51fad25266cc821d1d75251e139834d04f124fe75d8c531ec524de7be841d1bfd18c631893db20e5115638b8454908b28b4422493586420c7c539492f853e04dc3a1443384a224bc2198df092673af46298f66926310847bc4237803e08dc1ad492f84a23da2496c92d26460dc45a5492da6462a9a426c84d06ad24ae1b38924924f0aac91782ac924b1c7461140ab8e4602aa1acd32d1cd23b241608f3885532e547139009085e3f6211bc23705520d623f2cfe10fca3f542a7486983820e5a3dfc86921ae1efa491d04126cd24861ef8f5e92370caca0b466b8cd6041a48cd4051661116e1b9845a922f4f9415542139e063b1c1098da49223189407c47378d7e041a04ec09d081d037606e87368a8713dc2a1490f9b36087475e490786ee44d2460c2970c9922a638486e491430f7c76748699f9a435c708484d854a0cc2408c4b71c591e263c6802701c203cc183425f920e097c6eb4419886610642158e0a89630ca45ff8bed0a3a2ae2194cac910210c6618c8eab0b35099618e8329134d097e4838dda84a338247c1842f1bf50936258810c848f378c123824d04be3a92127c25104ca093c6f242519c0a0944789477d882237422f8c01f004d15a6701842920690a3650e83211449096ea74933e84af2a542968b56847f19bc199407380e60a3210ac8a90efa0b3c7414073847a095c03982250ad2096a039c23d042a170c2f88073114215a41438285018e088c10093b51bc246bc11f42158ad2095c11e82150446096a10ac23d0ad242ac9d0822929d242ac12b823d042a2134469456990d2095a11fcf11047e145a148c1bb20ae0a2212bc23d12ca0a4412b8689065e4e8c81f8073047a1e2435888c11e45095e81f88a1047a01cc14885c30ad21e2412b4291852240fa460c34d055a164498c4291847a17c414888a100e608f411182892746031c8d788c12941207e4618306852340fc11e85f10522207c114429183ea0804148490b81c21e3419844afa6a612bc91546a18d4a1a84439490983ee42a2482c5a30b4e3ed477e49038d860a8a46cc35d0d42236241dc2970c95095e28b82571075240613e822891ff1c34381868c91fb1a84352885291f31a841ae48f79daa0f6c76e4569807e4a7c8368569288d1efe20b8e1a8bfb0e9c2fe45698ad206fa353c6a70f7d23d615090e891e72a3450c8a70919f1b2446748f1a31e268a477c8c3020d0d3e383834f060502ee00a80ba91db3b0c75382c51c6923ae8df849491773b0445d8e6291d31cac0fc48e784f60c1a0dcc1b90415219e849886691cb132c2a747e58a9e133c7f040bb801602ea335c7e50cd6166a358cc4f0d62508477c48e3927a0c4c4c948e1899e38aa46fc9d912860a2c4d648dd93e226744f789af079a26da46cc6a50b35235e34f929291ab040431f8e8e91a7124c99f48d1838243a2148c8a1047a0a445f248cf8daa041a466ce751cf9232e6e38dcf08423722464c8c9099613347b648c99ed2133c7ca48c789923982462c3bf07a5230e33686690b35207e40f8284917f42bc45f46818e56007c34081a910b917862f081069183040474682571c7922fe24089e4917b1cbc2bc48bb85823cca45ccbc31fb51a1e3408687020d22665bb82848487176c2cd4215842a37741218ea2852301cc1af828f0522226245bca3f16f6463c5bf489b83be05ec0b7889a916b033c24a48b38d8e1b4c0834887910e22cc6d183db1b4122ce1ef83e11f3122be0d8917c907736f441d8f8e915b414c6e848a391463812455d05300e1228e06c80d51b4922861489082907704a474642fb83c20bec1d3859a90471cac3704259841604fc3c680e08177005c4274059844a0162039c0bb00e609623f5d2b704b7506c142407380e6007c11e8823112e094e8558492848306dc0d8819082eb06040ba80e080e7094c764824100e6096600f823d097617fc2ed87e88483094c3f5407380e602ee12987eb1d9101ce11e8259017a01cc00f8603283612ec4b29173040a02ec022824104f6004a122ce2d294109068558287092a06dc0d88541032101ce12c823d00e6011c05d91730be206f62e1896480e7)) (q (ReplayFast.packedGroup 6 0x2d3a54cc4b119e1293e1b9836117591f863f08ab6942b2dc454c852d16b912c625884c9142912c65278fdc819b0ca406684b086af4b2ca2583568c5b18b42928529152d18b654e853316c10d5e1ab83550c5a4f6a28cc4b10a3214cc56a41438286141a4e7cbef0532273a5e2d44b269641ca12ec25d0bf512b6256943685772f1415d82bf192d0aee7a882bb1df12f167df8f3905863b22575c60d0a22424c7168bc7137e122c5e24a15897e3f4a420d48914291c2e4208aea8c1b1c2c306484190823052385c70b1dde0b5c71d4c69a3463e74763860d23292e7e5cf8ab89473269c1958a38961305e43f740b1934e2c2457f80b1144d2b6e56d83651501143634f850c98cb3d8c2618f7e951f262c0528a8e9147005c92240c981821b82010c00901c2008406480268137228c06c80db1ab1025e04b809a914331944508d7698cb0f6c1f08d7898b703ac1734a7394e60c8451d470f8e1e238a1e7c3cf07a216249514c55a0de37e2628cf871bfe10bc7b6474f80e61d3a464cd9b11923d9a627c0731245312e6b584cf1b7d23864708dcc989336ac06a8e0e988f061c8a848c987ba3dc2463c8c91cae231c7324c459276263c4c580b112fd10c6218842b085a407221ec43d188a10e421d8f92988b37f421b8dfa881b47c4965840c9847439c965809c926331146118437126131167b58f93083e3dea617cf63250a3aea616c0b501662112611cf69084a3d82610c091017110f67b58f69087a37c260fc03306212fc62778310973b367c16c8d6681572d7455a8a5917e22e7407e80aa983b0a842594c1381b6216215ccc13059e0ae46b84c139b260ad46c04a1f9e4e3adc1618f6c8443086c1108d7a86230c4450f4c09a016387c21e9008846f08dc7b590311ec52b667b393bf1d79287e50f8ad892d725ac14c8ae697fb1b742b94bf398a63d52565cacb1e5927ee4fd89e097d716bc23049ff83ca28c22e6c5cd13fd28a64878a290442243a5a1cb4328bd2f0e0fb859a977f230c1824a6d8b6229b25dbc00f0761177e2ef85e302212ebe16a8f56974b0b1c7344a1f863e287a56bc2b5059e3d42565cf8705863aea519c56b02a10c4618e8327062228ca518c6850cfe054414b864e8b7344fc832904909be13842dc93aa9453086c6be4a118b5e17224fdcc4b1d920b2c77c49e19d7a3d6416a8f90921b03cc1584433855e424c5684251886609447b148d18e1a4772420c48308fe268a3dfc36106e62e92385c2d528a518363858ec6868314c41a044199082183420c44278906515a20cc90d1fbe10d4708433588321efc19a8426919b11a44fd488f874e17ea440d3d71da91f967f182c31e7d092e7178ad71bbd03360668aca848f092c1234717955224b423f81988c87040c0808a1088cf119c54b837716c917863ad85468b9f0d9c5d445118ed6173a233c3710c8510767cd8f9d083a380221fc6cb0d7e23ba19ac4391c2905de0da871680fb060c0bb80e080f3119c03c803f270601f20c0c5d9263501e600f92f700f20604233803f0d12280c518857f0c4a0c7c35e8596830301e4074ca530c9901e6233803f066a01e421f8467007e0cd403c89e107d603a40d794bb231a0fbc2cb8e2d21d212d4316859124ba06042f09142866b119c01f80790fca0fac0748467007e01e402b94bb0a2227841f7925d0286223a074c467007e03a403c8335087f05e492e433593c2294c1f7833521d2233219ac467007e22041f58a29212d03a62338881007e10fc19a80e90fca009a19ac467087e294c1f583ef066a2344466ce2d0b2d0cd68e38335119910fe0db843e972b4cb47ac8ec9059a39a2472c2d325411f9692e803f02da05e4288454f8fca153c26688e4957f1a740fb4a1f8616287a254d03709522afc20f8df488cf463423348cd8afe280c13285970202397a465c8cb119a10a421d8e6c9703307c1394b7981d2043a52bd3550b22295a0edc1db10d11d5e9d880f381e61d5a209c5dd08252dde29e921088cf48f423345e1910217842084aad8afe0c7c501446788ce5254556859288cf119c44085e125652da647f942295bf28ec1938ade94a329445aa80fd155d275600f88728bc352548f745dd8bba178223ac47513a92d7e1538306894b424425245038a064cec0fc412f81fa04ba213ce0d084e3f0a23ad0af13ae11d45f14b4b9696120c234899a969726942358b6a8b9b1734240847f12ed2ba65748aed08ee25b2256c2bf05aa3ab2146c4ad0bf50996132891b05192cc613e81b983f206e2593c231070d0ff600f815080a7014c01a83fc88cf48f4a4a89e100fe119c97b801f0b26374459394990b7a06bc0d894bb002616442fd87a908a6223e2cb84b51c59119e447846700fe2cc42de801f0fd62d2c42a87a896975254598846725ee1fac00f8a0310aa212c2fd872b0d1a0cc48e386b11022165a59bd2b70c11119e233888f9ba2164a233c07f0e7a2cc42de801f0b26280c233868515f61ea2233c45d20361ac444788a508ce0852598c593164f25e42bf8a0306720c944524b1d928e0ac257dc665074d2bae5b1899909162d8218cd13906312b2670f8ff5084e402255fd0371be12ade39586e282b33ecc71081591d012ab64b2827323de22b2555c72b010928a63868a28894b12940834aa78e5e1252550d0ab21c632e2545c0e104f6) (ReplayFast.packedGroup 6 0x1844118827d04be0fcc109815315d225bc6c1809b12ed097e055868300ce1cb400f873b04de041c13e815300ce006400f80ab0e761a2455b856f04de1a0c396810704fe08cc29d85f910e60b4c040804b1c5a12bc19140ab86720066055826d003241d412f86891aa226fc7168bc51915097e055826b0032088ca15828481570064111806701561b7439691e10ae502ae00c80ab0d12074a055c26f003202044df8e2d234608c45e2876b065100662e0801f10b6170c11180670e5a006436b86270c4202ac1994019803209b42e0801f0182019c39686e3047a17e483a92490a76170c111820d04be0cca0ccc8cd033227b212fc3c9096a06767168c8518ba1f1c14c8a8c833311ac60b40198b82007c42d85c30446019c39685f906120ccc46180190dae189c055d45b060d006600f872d00322ff400f801901021cb42fc85c10182230c42d85c3041a08f413781990dc62f4c28780ab079215ec408819c81570204055825f292d006639685f90b82030447788c307d2006413486dd050606c42bb40198e5a09bc371823304fe15bc040801900961e2221fc299159a0d945d443d7878e097619c8223054d095e96185fa80cf095c033825c878f1a2c15ec683111d0a9e00f81d884af007c111806703b321542fd415d82ba057c6e541d38d7e1b2c15141218d121a2c2df8bac80cf048481280668243019c090896b04460764a1581d304d60a120e9c1d904460e041378bd303a50766638849907021a2419789e504ae2baa0e9c5c50b5a12640e9833516a1074e36286d1035104860908067003e17e419c86830b7a21cc0e9826b016602d4453815483a7019c1c0801f02420ce439d86890d1644442de868304de074c1f981d907e6019c1c085f9237e109c109c01f066231341eb800b002e2d7c25a860d122d07660328b3083a7019c1c0801f02420ce439d8689156e09bc8088171892a0fa465c412180ce048405a80b30bf2007c2e0885b125a170c11183f3003e0ccc461878d060e41cc153904b004e23ec02f83c702ea109c9ab415587e612bc0e941218bf2019c00f85c110b624b42e1822307e60e041378bd3003e08f48df84270666230c6268c95216e30ac09083070c4e12b40b8860d1081019e033869d03b2084c2e5938302a9084e03381d90426007c2fc8873057a0df468a42bd8d3a0df4135884c84270ce40ecc06706fa088c11887510505066646182a527ea2e8a033c06712d6019c2fc83390d1216f40cc826b04da229c1f9925d20ea354450190ab08ea109c15e888b189a0aaa0ccc067067206641f9801f0bf221cc39d86890bd2076413486dd0b2642ac23a8335091612ac96741d987e608f455b826f0a1e07644748605142e164c308827d0e2e109c647821283b3412450191bf084e13e20ccc495003e019c19c873b0332184447441998662019e00f85f90612019c24c8c7103320cbc46181d928561714459843f0b16144a0ccc06718e2126411e84d704da066226bc06718e21264184932f09ad13e63068257a39205f20ecc32904ad066619980810d1218341948c6880cf088c033826d04d2492c040804b169d019e925819900ce513413585c10b86088c0ec88a709f246cc56181d307e513e6256828483b31b5c453860d2156109a033d24b0332007c2e0885b0446020402584f9125a0764040801f142a1834066862500cd24b611188ea89f3088c36b88eb0c1a07668df84268333088c92581d904d6513450b801f0bf2230c31681990e16229c80441998e1617a436b832d114e1814a4b89af1552066449641d984de1c2c0ec862d0102012c27c88eb142913e600f85f911861b5c2a2832d003e08cc13f878d01c213e448bce2d292d0a061d48281122d23c64cf88f1127928567408c970f8d18b63168a148acb159414142bd857a399c7db82c51e6d3266101802698e331c4816848308fe2712259c4b31c59325e71080d51b69325685b8288971329641458b8899234c94a1c4c5d94e20a644a24a0798ba0a645034c8f8102468a645c51113c932268558287092606c4a4c4c859c7a314c7384c83a0a641da4b5c96b05260a544e34b57a1564ac465c4337887e0cda5a8c9bb05322ee25a2c29916fd2a0e0b89066917f2d8c14c89988e8b0a645c34519816602d4013425796a22d645ab82570e890ca65a28365152903361948519019916ee1b08a8288eb16ec64142bfa15653a4304949f05050af615e8e4d05ae3d2a15ec2bd057e3a0a213c475117e109a641c6090b16074a319c85b018218ca63fd4db0669135e4dd89c5132e135c4ab418d836e06c40c64b4f9bd22d3a63ec2850c120a0c38687090aca03aca374c778aca0a1a04cc09925652d7e637810f0f1a03ac1834b4f8c120a0c0dd8b5f0ac927964cb829916b1278e508933e8427084c5a74427884e278c23489e498e7314c7e54c71a66240cc5dc45138c1a4b640be44ad8e06144a253c701094d122e9f192ce883b265c2458b5682fb12b4a1a417182fa05c407042d392e20a64579425f84be107462982d305aa39da637c00d249931b62d6832c8b9f173c62049b792ba0d944db441d84be314c20e41f38b4a19040f94c1583ee171a4dfcbc7053226fa5d6c01f01821b8a5b8d1c9208e18bc8f84b4f9f3a314c763414b8f1a0c1a033c69b22360434282878d0296019c9594a9d8d36))))) (q (q (q (q (ReplayFast.packedGroup 6 0x114948810e8e9f06340d9874f0a221e223a7d2910976180c3a782b08ca71eec329848113191eee4c5848316691e2603994b2831b06cc0c6878900e60aeca5947898976180c96c874fa56e461a2a0c20127a906360c68333031a06cc30181950a820b2438581b300e602c2256d31f1f0d0636256833903660634306c2010e9d12b60d9896503664adc8b44357927e31947c342a18ed208243868844836700b4150927b06ae12b40d984d7144a09ac02280b321564acc30692410285183689790fd1532525a26bc187144906ce25682a124f60d5c79292d901d6411c118826f23e206cc3838c2c895b0a8416482d785a20334a4b94131f210b4600f884c85972d941b38b4685930b5c3c482c905a238da164c2cb05923902150c02d05420d5c812801f095a280c18291c90c1a09ac0c3804518fa06cc10280ed09ad18361ab82a1003e12b4426823d07b209bc8978ebd1bf23e4445f8f67232a13242118f8d20223dda256c2a1003e0d5c8128f2523d64b641828a5285430d5c1508541095a218c13580b50c190a8600f8357109a27ec38587bb04d606540c686d114061d64a4b8f810836125430882a0909b09941828a409023204464082cb059e3b1a420d10914a61822408cc81175e3aea404cbf31d690c161829169236e1c1c38685db11dd1f8624a842704291eee11e826f215649dc24a8f751cb63aec78787bb1f0d1e2616682c7059e39aa2b3c23319310d5e2b383570f051d4618082ff0e02516a2b3c567005a0d5c2fd85db22d1159e1ab8a41005a49ec00f85fb105e176c1379075055e159c0ff8f588e23136c4ec43578e221d441ab476b8b161d6216bcf911eb20b5c72f4751805a278221fc43f136d0d5e388802d0102525c7c88e5f0e2e131c11883571f111c5e0408f591cbe2aa414c87c68e2300b42fc801f148209944618305a2d208041198229060a01dc3c6470586562832363ce5b1f0e3aec2958f628c6303cc15543c7878e0e6ca128e3c8c5b373471584c71c49107617a83a6878f39a43828ec886470c8c20e8b58805b00b40ecc3af003100b60ec802d078d033606689a88a0b276c14c8c0c819b0a645c1402d805a076400c86dd019a0fb4a8640cd819a006401682690f96003485592b2819b006438880cd0243117421340cd80321c4401686c70dba0e0413684f90f96010c50a80cd0c5a434c2828631265500b600c81210bf6176ca27802d09f209bc023860da2e60a1c12080b8824300b40ec801f0bf21cac5d6858b024221cca8687e123c1048601684f9003207642fc872b0e222eb438b85750c1a048450147178b16275222cc459084d1c461f68498805b00640ec802d0bf61c443978afb06621c5c2e1905e8e2f00b45124711803200b42fd85db0e22076427c871704dd00b6388801903b213e400f85f910961d448a38dc3075e48f4016826f07b20cb41f385c3066209f417185f48e2f1c5c82f475180320ebc00c81d90e2213e438bc3e70b86280c8f784270c191c4600c83af07da0062371c5fb250249ec42a94e50025190615286088c6718cc5a993c68c67266c23789a48ba727b423789dc84ab169412a41d9867200640ec83ae833306644e741d98446007c0ec801907da0f9c111923d09f20c246e1833305c600b41ec91ef0ba644a42fad32f0f8e39146b589e71cf1174e213932f10f63fa44f38f0c8b0f137c2708701279115d69988c7082bb05742e9456593f2281457e45139d16407c263901489f344bc00c44db8532302a26bc4a70c6512be2b988af0ae9121e804900d097e401a00cc01908eb089c03c43fd8c120a0c0db88f887f710e405643d7a3a205ec0b781be8793003c9e74257a37e095a19bd3dd1f810ca632d811727b10c8e19189a5090e2dfa191c489090a268a18cc0770be2097e119856484af320c3a0421f98e63ba20f9d26104dd07b632081ec8157007c83a821e81373cf41ee8f4280330064055809b07b209a415f933e8157026c134801907b2094a04dc09b078e097a04dc01901360c8c111801f07b208f435485f90156451c12b86730d120cbc42993af29324cfc30b8081036231d414191bf040e49741188319124e356c647851103e62aa45ad900c86470f644f1425f8032026c12bc3d9295102ae1118019266217e4354809b003e0f6411e8309237e02ac33986890d0616fc0908853275e4cfc1fe8617040e0afc95e8ea128f2136c1358a831ab618340f9900c815746fc99885f907b217a42e2942b0b5e16b43b7828505120cb4a71888704d63cd419a8929157a2e7c2c385f4813700641ec809b0ae2478204dc0ab04be026c12b431982164af449390670a22525a12bc25f00320f6412b42bd9f463ea41ee8da884bf02ac00c83d904bd081e10380cb019e0f4212fc01f0bf21cb424991bf0c22033c10287590182215c371866b0a762022055c3fb0031026e39782bc803300641eb40679b5a0b0c6c6401980ce44a400c896b0bf2006404d801f0d121c4419b409b8136497483a826d04d6019c00c801f0e5a17e4055873b156e14ec2cb85bd04be15941418045036206ec716857b096a0fa418c425fa552323c50192490ed5084e396869b03ed026e03380190e5a02ac344809b04d21b74198857703620a0c17980810d62280a04dc0ab0d06019c3968019003e1cec344826f020e2adc29d85f90b7a) (ReplayFast.packedGroup 6 0x1cac00f86bf03ee1ea24fcc9f9075d281636686c114030a5c5e149f980864abc4f3c0b50f9512ce9fb84b293c73ae42108ec090e3007c0078017252221c24f0c69d279927762aa855317e9201e36f86990d2e214a1d6c807075920ee36b883a93ab424c90a91d2916322c456149bf827242e24ddc7b7071926de27b8868933f0cbc33291aa87f304648ed412d839e0fe409640238022008c0874991945a0c04313859a92a7307c1324949803e21ba49bc5a50b4e3db2029cf871ede3bfc75d8df70b4a01cc2d48052925301e411291be92430c4c18f8b3c884b3f3c7e184251f99241621b8d5e91bb40f47c648a98e0622a2452d0b5201522862d783e914d1220e0e08a5a90cf041c17a83a890af166c55f9318909b2ee44dd84771765210605e93f90931058e0e280a502c5202689a8b34890b05c42838439110111fe0c4921088f311e458a8b1b08fe2c6223cc48508f211ec59a448596421214591479389ae1e4a3c1cd5514ce364238bc7030e121b82318c34d0c611b8e34e86c78e5a1b8227ec64f07ab1b0408843bf877e0f521edd4ab0c990ae645086c707b60b3c15c82b507c23d021edcf7309fa0b0c1ed8f288d8f36dc56546bd91063d4c77e82c11d251676482859c8cdb007c0608ab689cf21442734645840e2d5a2fad245267d13f64908d94856f191415b409d89fa02722ebc01904e515a62b48b168b9b1694846451b9b2235fc1618dc08a17401477382c31e8d141e7a6901f05863bd227cc96d12ee17b44bd44ed8de61152127c24f1c45135e8e3886684ab1b5c12a42d78c1a0cca168c2d70b86010c16884d689b708048df44d780ea0634369801f05ae1704060822300860ccc00f856b11de176c142443f8ad6041a1abc0bd008a2c22182c51b0a0d0b5e0218a1885a312ec32642558dba0632110c66d035101d6301804380ea170c014822100861b4c36e8269003e09541f685732156109c4268f8084ab0f6411e802904da01d410682210dba010c16888fb15b1088603a85c30441094645f831f027d088693e802900ea0974589820d04da08841688df91d7a3ddc12a8f9084430b5c014807504ba0944110820d04da09a47c0900d1dd20b3c18242d780520974589826d04d20d5c16882d7126d0d5e12e822105a23e02182ce1f1e3e3ba427683ef265d094612e82d104a208f41ec825d00ea083456c425184ba0884014826d04d2094416882d718a1094693d825d044201d4106802904da08f41ec82d10d8e0d5c128929911490b5e16b90ab03310b5ea0980cd0c76281a110d27d005201d411084f901f207d41f6826d06be007c6378081271a0dec0b782d7091a432c93d92b30dfe142c87e8a99060a213446e84a91712136a16bc02904d2229a110c25d24fa0b5c00f884d1f223af416c8e5e82e338ac6f682c31bb904862a885550aae306a03ac02904d2007c03a81210db217e436980851081048603c802902421e0c1348171293206c439782830bf6513c57d8a6c824300a4136807502e204843c185cd0bf6513c2eb8111265e40347748f81059e259a090c17100ea065c5898120832f08844a44171803e1e0c0b8872f0bf62bec37141558d12448a03ac0290086513c2fd85d706721a1c01640438db200b2014c01f09ae254c2fc86bf0d9600a44cf89910c9a215c03a89290f9609f4021822880eb007c01484d712a617e435f86cb133e2644426864d10ae1844312820d0dae08f41ec8075010244a424a84270bea24fa03ac01f0052135c4a985f90d7e1b2c4cf8991109a193431390ef0c4a083436b823d02aa01dc03a83d90d7a10fa0aac01f0052135c4a985f90d7e1b2c4cf8991109a19342c588570c22189c8778197045209f41378717225202cc05a849502a910fe21f8808935f44a40404991803e135c4a985f90d7e1b2c4c8899f90ba212c0d4499192a6135c4b7c6cb0d7e3052340c045021d17d624a842712dd00a64a984d7003244bc35f85f90d021b5c1ec899106660b8c1008dc30f960fb41f381950052010c2fa49918d7e17e4340833892df3e0c7b184bd1efd254e14684d69287175c08849299b8609ba09fca610532250a07cc3f1045101d603a819519ea04fc05980f90be1087e73f821f1f9613148034705a0ca2a222dec705134d153648e8f5c89af135c0c64171962605c226bc02d003e135c2fc8aaa89af153426b85c3113e16f493d912f1626090c137944d228643f454c859689af007c26b92130b86199437144d789ae15362e182c91405135e26b854c922f17e443749038dae0a3247dcf8d1bf210e47b3410da5f6449c08688fa91f30b2496c8f249143228476948f7a3d60b22055d25d01551036829840c919b414c611424d803e28020a3c1470499215600f88548fa3079c3e8424383ca090a3bac6270ee909660f18258915f1b3c48142198a460862037c1ad00dd221e47b8ee880cb019411448738b82166a0f5c9911675057661893fd131611dc5924035806a07aa0acc15d02b1218e9bb8b2290b72a4414c89528ca715ac44c441d89ba038217dc56b05090ace3298a5c8367262c14c8b34831b06cc4b2818d03661e220c6c1b3031a216c15984bb04462cda159c4bb0c063c9496c904705664adc17d90e70e0206d49bc42fba83617fca83801f05f61074114485b83661d3e1e38788831b06cc0c6874f0f77)) (q (ReplayFast.packedGroup 6 0xdcc1b889db005225620a0c13f11360504034831f13ae1c9c8aa489b8b26045c08c89ad0a8227420a0c13f063e275c39384e30282126c1b893650b521ec4a2687a504de164c1158231136a04dc1a1829f135a166610082288a9b050415cc081027e050424d80fd0571126e55d829912b10ae61288e5e8283164c014850502820ae410288bf04a215344e7863f0935153609f85498202273a24dc593003e359c747828d0ca2398c24d8e5b0b864e3c51842b98452164a0a0c593028208a212dc9130a9905062c98a85040a080410181f5005222fc637814106be0dec0c4818502f6472412d828711362de411a80490572244c46f865115110ae62c98203003e170c202885316a2166453d82b908ba52d424c42b98b86152424982b884b7033c13d827300ea44bc5a8849304b50506548827b028209c414688f695230a1c8a788f713fe1942544c91d28d52a1613e860b005217ec3a9938104e11536328854c84bf007412f4a83a6da2d8a52cc3870bf609e2244c37106c22aec8128ba088df122423789cc856f085492882b6921f01cc4878ad88c871acc5c645fd829e02042fe891d28a117f60a785fd14b2190c51b45fd81fa03fc5ae43cf88920f3a1d3c6850cfe16fc1d3885d0bf914360db844d0a19199e3338ff9083e403a540c3dd27e129ce2d783e70b9129a6a33844b0a76123a2d4c0fd0b5111de23b8c1709122eea23bc47708e22f1a411c37d0dc50d561188355036e208a530c23104e1295e344942a8b530c7c72a41fd809e16a410b81fc899b036c4c644c18a26133426090188acf13d4a338566937f0f84412447388e64e52482c59b01820e9c37248978f9600340078a5690c701bc8e8480383ca1fe228ec51d137d199e21689048b33166433344d58e5a13520e7c527039d0bd638682f48fbf0cbc03c402380462d7a0edc1ad03b51efe0f288968c670f6431946678b16199a064c01f01910b2e3df82ca8d37120c2358bc08b6f2174a6244d58d3651221fbc30b1355073e0e784d482c7031409c83f702c61d7c3ef87fb08861bd4401415f9eb201cc7c68df902be216a271c07310c5138627184e10b6e0f4a52ec7270e3a30320e0d25709ea164453c84b92692070224dc6130935296e021898c945b083403c4a19807e4eca46bc44924ed10a62ec84f526aa519c00e83970da22c4a0bac4291cf5015ea1585c518da4a0202ad44724be015402b81748ccf199c46b4a15836e06c40c741f3a56207ca502c1bb060653924fcc709268e4cea49ad42b17d61712493c1870dcd05de305817692331a2419944d7a252246225bc4d7096d05161bd814491e3143c1788af6828305045b88354883b107408348db9b3e0b0c6c548b7a5ce0b22428c851150a2a02428c0fd23fd0bd638082f50dd1208e8c890ee8f5350ac8d5478d8f1a2a8c1b08a968f1b0d941b88b4689bf214426f47858ad61fa22acc4cf0ab117de17185f68f0301cc10e908c8ed71b64a58474d87c22ed2336c22500f1185e02185c8837f1d34840406fa0ce0154005806f02f206fa2efd07323f6249a2b3c413003a0e5a24dc0db13ad05de34c9156828f29cc49a832b134d01fe271801f0f0205da029ce591e560b0475c4029828e279c03f83810052014c3738147030e44a41e3870b18d6525a03fc07f070200a402986e7028e061c05980b5065a285400f846314c643841f49097078e44a44d394971c5a126c45b829911e10cb600f872b0b7e0322029c053028f0e04014827880a70e0400f807f00a6170c01480b501660cb48c281470ace177c0a583328bbf0e04014832d230a051c616807f00a6170c1ec820d047a177c2c888db13ce428c520893115b1177e00f807f00a617042e191990b35159e0a3801f00fe014c2e0862710aa166a0a3c381003e01fc02985c1005209c40a38627046a166a0a3c07f044602cc1c08029065a461405a894b04e2007c02985c11152170c1ec820d225208d42b3827b0b36051c4f392b1142e29043c28931084e40a4617432d80fe014c2e19199070200a4138807f0a7e02cc05a80530b86007c8948a050c22285c13f842702ea1e3452083331f01014e014807f0702007c1ed805b0bbe09c2014c07f0702007c2fc80530d961afc01482a300b7191c4294053870200a41d7801900a602d41c0802900fe016c79a876b03db19b42e2405b87021b1436881f700521b442fc801f010a1712029d129070200a42ba8499076200644088823070201fc2df866d003e17e442586a9225200a41d880190f5219cc4298617065a08f41068029093215d40f6861104de09f413f822900b60e2c02941ed9f6e3b1c7ce85a303d9208e3d48381005201fc2e2942b295616b41c08759065a3cd23d4c381005209ac3d485c5285616c414247a9870200a41d880190bf2084600f8aaa80ff0e043d4807f04d600a49c18571050901fe1c089f91046007c8948a190c8e1fe400f8a2d0cfe1a2408881510d3a1cec2d885af0aea01fc3ba933f042240a456e4a2d8cfe1cac24c84950e7620fc0834a1981d2208a50ac7011c25208e411838104e1208e3d483810dce061c85089f922524ac441185cb142a285e24a83e916ad28562cb845d084e31aa411c01f10461cec24c857518d6165a503c04304f11ea61c082790f52172c1c080288f53007c95785f9109627e400c872b0d1a) (ReplayFast.packedGroup 6 0x8f4260806b04ba00642a4871b0dfa1d2440892a10ee61f2420084e30cb9152602182528a271714282c72f10ed13c626084d78c06135c271d0ab24ed135e03980bd0aa6154426b44c180e609ac2a881b304d64fe48ba44bf84d62102071d4f301c613c224dc59f254912262ab8555009e0f741c94477884253e2233c073043a07ba1e1c5570aaa083c1e141bf86221acc132415587e2126203bc1550d9e01da003d1fd07ae2d0c1ec846707ce014c0df80071b3a366421a8d56837f3aec6e984351d81001e7c7802f0b421e040f78007009e1dec7b781bf1be5119e1ec9485121d0f5e1ec83ed278a243a1deceb708763b021b1cedf1db10d5647f85d510ba513a1a3ca4f16920d9c5ba42cb85963d7210cd26b04e507160e282188677006413c40d386fa1a7406986e485ff002495e42ef852a2aa2176c2ed148e0c2c51d42ed863e0c4c59f42db9072014a167c43b00a50a2e51d89a705162cfa15ccb7325fa30fa15bc56b050d04ae102812a854b23b415286a31d1d0a96161887884ff23bc2da827d0ff20a9446c425f87b211dc2e940bb8982144c74784bf1d0901ee05d807a84bb010c82f425784fa1012126c95b0b9104fe1678e8e8257535c126407792121b0c0aa405389c601dc0298711027e073418488bf0256069c3da88310cf218ec4e741c3801a097a095c8df025505061bd8a6080ef014c1848077025604fc45f81cd23e61414894902502820d84244829913690506a1d9023180901de09f80770f6a1e640e189cf117e0dcc080863f05be04ac14e829f028209461bd835483871414014812a834f0caca1c416184565042095c49b02c21aa409588be82c3014c2c9822310aa070c45f816114b20e1c83a938b0556454448c851082c3126c11882850e1205840d341c38936014c2c9832f0402215409f88bf08ce03f40e18231179e069a0e1ca59070e41d46a88e6882c304ac1bc86a900a604fc0b080fd038609441c38e69289a09e2128c6a900a605841188273289a3a3c31f89ce83871a2402941a782561aa40d380530b26070c199823104023e8432541c382561aa4118805302c2094414180c70386454413942518b264e4c02941c383863a3c07e813e838718e4541829913b1069e02981610462164c8a78285036e031c100835d212609cc8a8907501721ba49d8804706660c243978e2d06c5058612e802d289e1a1a095c50502560df42af8d150172014c023801928e104ae0958141936a0a645d0412b825605840d38077828201dc4d641a7827e069c1998052834f0cec2c98201116203f41b481a718162fec3938156834f134c5fc829913a1058612881c706160a7c1b4813700e6070c0b089d90cb64d3ca1c9229238a069c3db87b103ea1bd434a87e70f4a46fc4e98343139a08ac4328443050a118c21382572889058609b836903860a7c03981610f6e1ec43a187e70f4a069c1a191cd068e08ac43286f30dea42ac17681f5050a0a0c12b81b7053230045f193e9084e110a0b0c36902c250e41de41c3853e1e743cd87a70f620d1c375838c82c30a7c1b481370b2608340e180fd022e0c4c3a1827f0f3a05843d380d10dee0d1a13fc2ef0dda4d92128c25100a5058614f8369026e1e843ce87650f2e1e9c0b0932105b648cc1a14251827e0c2414f82e306d204dc07e81170e860204184825103860cec5a8827f00da034462f8c8707920aaa13fd43b13ad09462e1859282570da409b812b181e05045c7830b053e299408b874314ba4d920a0c593065e014a095c6730bf9042651b830b1489014e02988be819709bc1388043288d01de14c8b8c80a701dc09584e300a60dec24d932504a20d7c09f82992876226c3da875b0a8e01a415c40778256138c029837d14ba0dec24d807704a204fc5c6854d26ca045c03485e10f69014e2c980cb044a014a065c54d09c5014e029814100ee094430887030e1a04ac2718283019606c40848493288e474413982b7111e467c21341098b2648f410680730211014e0a0825704a2184409584e30b260834039826904ce08a491e937500a604261ec8ad880a701dc12881410c2204ac5a883c909260aac02980d987ae0422029c2b71176014c237931713ae03646f9407782821c0c38684e30b2608048b4905906024de44ed823104fe240408e8077121a4b9c34694aa8283138c2c9801f0282096e1009169236e46ac42a8289046219a40dd822910e60bfc1e482e6828304ac1af813f09c609440a0825b005214142d489d7135a26d40e68549287516a6271825b005214140a0825102560d7c09f81cb05322e345d092370a930a7c3da87b10f3e1e9417591ad2821096e0a0825102560d7c09f849b01fa096c14c8b8d1742045c09b829f01a21d0c378936484b7126c992825102560d7c09f89d7113626b44da892f287505062718231050a15341128592825704fc271854d0256126c07e81410176096c233876f0f19096e734944d140e47420a0c4e30a9a164c3868141040245a4180937913b608c408e8041116d0506128813f0256126c07e814109c60a641b88b8d0b5233bc08b944d01a234545d0412b827e0c7c27180290a0a05040e592370f6a1d6c14c89590a9a04ac2a48e68825700a403480fb008204ac8cd825b022a045c32149db840245a4119884492b3138c46fc02906e614120a0c4e30282))) (q (q (ReplayFast.packedGroup 6 0xde00f80ed008a49c401340038b5e4a3a000c0310006189401b800100b7007c41780590b1216b494082470e6d016641785c51286166a000c0011a8d00de0008d470012001402184d6800b09ac95b40038002039400280091a1e34f40018c6109121f343ec803704ee348c20084c119a900de00280e51a1e000c63084890f9a1f643e9873f0b2a002401884bf19aa07f42008cc500b6348a001c0050b2a022465883c3198900060028d390b1e000400483f124be00c41f8800307924a1a001c3f120da007c004803f00620edc9b090970b6600a433192748003163c1088c63000600042cf84890e661ef44128437000a34e400dc0090b52350a001c0e51a220f7463140018aae15542cf842108ee000c3e483930f7a0002002c0091b8634440048005098a12f464d924f1a85001600287bd0e6600da002c5530aaa0164a79801b09461284002858107560f641ee80091936318c673804520da01bc3e840598fda1cd401bc48909e200242c78c6319920fc402c4009806231ec108858f021a04840048d1b006e326c26294f30fda1ce439a87c3091213c44198c631992351c1f8805a806f00c42c78121014600dc2b780a91a710026018858f0242028c01b856f015234e4018858f006e048422480a314ea15b42b7809d0012231420783d9021a084463d8c9b1a8e10eca7a40a989ea29e444140a3821a326c63d8211059e351c6a18037006204842ec82472196028c1088c7b0872056c55a40a38422028c2658d428147043464d40378aa615440cf803715aa31ec24d8bfe806f014c63d8037042210ec1b6858f0aae1544051848f14d60f640548d47160a00c2054cc7b01520844211810d192603fc07e91951955028e63d821108760db401881a518f615241084037833e15444af8c7b042215440cf8ab90876155c56288930aaa2b4c1b6810d0b1e00dc1d083910062028c24c835d081e0f1427a8c9f1a7a347c31e80e3009e0fc4633436d80e6101c0cf858f18f6154424c83ad0086137c1b68ab8880f31ec1678210875b2a3c590436d821a31ec64f815b1a9d067e1b6819f0b1e04341b68031032a1b6403a849886db00c4481810d0aa20db45f68a5f193604045b0436d842214e463d435d842231ec0188423087610e4696840f1a5504360868121842231ec2a48052821b0484086819f89be014a086c0310b1e17641238121033e1894875923b09fe140400f866b08964244a0d944f001a00a4086419f80621764123819f04ef010c84d42478d9617ea0cfc2110b1e00c409082470896067c13b85d916261afc00f866a84ef15542a885931795091e2ec848b0bf5067e2ec80310bf6007c39686bf140104862c781210896067c24680310b1e15b414b84c2833f0484018821118f6154c2aa8551033e2fdc621843b034b101c5778d46833f163c090844908960eb4018880101f6084463d8635033e1bc42a884e503d21c0441d8d470876297c5c58f17180d048607d8411006220040d2812120a60eb431a8557033e1bc427281e90c4248e4a0f824704ee2c345948f17145506962c7812114ea02741ae856f0ada069453c946708390d76018821118f6155c2a88be108762c146a341a58062163c04e905314ea0d741088c7b0c6a1bdc2ab81a5033e1bc42b7856d0a7a14ec00488c500ea351c21d8bdb15662e6c5f3836d0ecd0eb6018880109f64194090c58f042231ec2ab85530aaa30640908c1117ba14f41d183ad177913ee01888010b1e08442a98555089247ec27e859309f627741d18c328b2715542a88bf7074630d227dc3d909f6112c2b6853b03f2018a27ec58f09fa00c4400858f089247ec1088c7b0aaa15442468bf7081e14e621d8d4689fb00c440085570aaa13f48328bbc89fb00c440085530aaa154422491fb179229dc5e544df842231ec21d84391a9d1046018858f25de189c81d919b001a46cc332864f0d3a1cac47485dd08961042261c64f0c9a29a427e449b814a27f202dc5b103c617242e285d900b617ea207c6d700e90eb62ab8555091a2b045ee80a513bd084668880e594c6163a035c48d0a7a103a01ec4df03d249d201dc9030061006e30f80e5003500c61088c7b00621f6c2c740319a2200c46a59501007600c46a1403b996a01ac6a5803d1a8e168c21b83ad0a7100c6688849b0b1e352c2da8c630062130c64d803b0b26429c2ac8d390f7a13d439990b10912112468d459387b20f742e98d1a8987318c018806b1a8e352ca408d390986164c37d8d268ba71124450809d091e15bc00445b5893616d41ec8054807701ac6a58d471936349c01d84cf0b2516d624d8d4b0b6a130c2678d392902326a2dac06b1a8e163c24d8d4b249e326c01d90a70b2634e42d4c1c11a4d164e23b87d71051126e63d82118b1e126c16782108a9b154c2f78b1e8423344410883ae89e3155c2aa93de842301ac1088d46893701ac6a3421187da34441f48d1b07b200dc24d87bd0e660fc42448c6280d701ac63d82112136352c2a68d110b4613c41ec875d1a4d15362c783ed09e30ebc688806b09e231ec211805289e3349c2ec82110bfd138e02183ae8423010c1d7804309c60844029805709e23442108c54d003208442fd454d847a17642ed854d1a12333c20087dd0f1e20522a6c0530bb2138c2a4c4231a4d13c621c8d4289c731ec035c4f104da) (ReplayFast.packedGroup 6 0xf3c02192b707a20f962bb81b1056d0f4602181bd04a90f3e3968074821b125424c80430219095612a8074808f011c05e80b904ba2e421e2d13f04510f0e039861309990d2609b815d0f560d221a9c35304750efe30b8964875b10d402943ab885a014a124c0870b4e092428a43a9838630a21c9c0a500a50e462f6805286ff0e8c029436d929a3ba21aec77d00a50d5e33f85dd10550bbe177813f17390bbe6b993431ac107f60fe8d61041e358a167c2cf05de283a1a8c8ad00a50d1ea4d8a40866b401c80684c71cfd0bd619f8a3e85df03fc0818a3485af35ac8768db8859f03fc0808a948517052c19842818e0e198c1df427790aa27a2091ce3d099e3be204ec387128e0e22010c3cf1142112400580170246123c04e856f0041091e4f18eb6816b0d1c145404b816a012a122c1e1163904fe166813e8443199c2124129825201b47b3821795023dc2108cfd308423fea102ca1901562f4c10c41fd843a085c718419f86be07b4177819e83db29844b241e784621e220cfcadb06e216ea03fc6270c9a1b6c36786d90d86189c0f3807f03f204ac92882af13aa212c1a6801d14f6179a03fc56b0c4e0df4158800f0f96189c1be82b1003a1b6c64682ad0db2079c326807f033e0b6a0d9c627100506ae50d8321141906962e1864c833f01bc0cf837d0179067e313806f287901fe36786c303f220fc281407d803e1fe2037c07f00de06940cf81aa80df0694037807d0db21b5c01481bb06ae09020d2c06f00fa1b5c36c8f35034a06ae01482b6834b01bc03e86d90dae065435f86cb034a189c81d82210485069603e85db00524794637823a833f01bc03e86cb0052007c56385db23ca189c42b400180021ffa0c1c0011031034600080d082bb00040d5415b80021db2095c6cf0d86041a060c073036501f603e806f018204ac36788c0825700a4060806f233205740ad819504820adc98c91b323c903060ad807d005201bc00f872b0c8e27840c18699025603020c1c06f00fa04420aec15d00de060c0c7c68907b5060e0ae822302ba056c03e806f003e1704518864d2366466446083330c421b3c40f8023008a40e20aecc6f24e200a4037815b00fa007c0ae8073294217040c18229247a1ff4518892311b9060e037807d02ba01cc2e0820d040201bc014801f0e7a28c449187bb000d0576938801f23a208a42d88a310b89056e03e806f0d821b34058410b8b860eba071c795000d02c608888c08147466485140998fa2252a037c06f00fb00a42b5406f8052026403e806f00fe46ac1009107094e0dfc44c4099805244a404c835f06fe02c40518a41299e40ac0398c4505322022051c0b101320dfc014807d00fe007c39583a901f222cc44c8663227e2a84a6d837f113201f489487bf050e06dc0d880a301c6063a051d129093206141d980a281f31cac40340b180fe170c07c809906fe01bc014807d225229040ad81852392042c1f391fd15420acc05884951595056e520809906fe00a403e815b05560ab400e88710b22354a0adc06f00520a943c4410b887a014a07cc09906fe00a403f86d3116622641d4820501f2290489484bb0ce2042c090c495021b4adc855410b80de44a4a6094db084e50147ba8acb00e6042a07cc5c300fd0266014807d00fe1b9ca8380990b86063204cc1ed00fb026407c845d005201f40379129084e20443c4410b96062c0207cc53f202202ee8558778813314fc8948a1721c101f6037807f22520e041bf818903161b7436a8183013202ec9be807d119d02ee23180f90b860804520828123fa0a94058407d83061b2436a83810a7e44a424790ab237e2d5c32284dd00f902661bf8381237644a40c4838100de1f843c4406fa25201bc085838106fe04848dd80990daa1b2421387890ad6219c995409982160e0408680bb013201bc0ad807e82430434085838101760264037807f0242056e89b815b03624e4c144415b831e4e4c1a8412182160e0403791290a7e1b540c190e1092a22145ab83e504890436085837f0702026403f93930ca502ee037810b07020dfc0c5810d20e602eca50410d821a042c1c0806f225201cc3c480cf02ba5002086c10b0702026416b807e821701bc014874e81cb45e419940e3908215d49958788815301cc159409980fe007c01485bf0d0628ca037c09900de0e0400d827880df026400d807f225201bc38b912f0446014c14291bf092a22b2037d12f00fe088c04c8189226e0dfc00d806f0509026604c8029256e0ada04cd12f0152033c04c40a9a2520b442ba8499037600641ab80a303121b143688789087e05f407582f481470cd4029409784f6096203ec37f012e09ec3d6807d0dbd01fe014896480e301c4029406fa1c60b6a01dcdd100a500c619e80528037061449340099f2a3afc1618f30800713841e840018422163c000800300360024000858f07d216bc3a5810a8013006c0378d4300621a1405181110d8219fc01d8d470b1e002400085af0aa61124693801f08421a7c4ee8c030a9615340c3818b00fd006e0378d4300621a1405181110d8200ec6a3858f0002155c2a98543003613dc2b7842110d211445ef40a38b1e01bc6a1800107d200c4852844f00be123c08594790ade189426c8e86807701bc01d8d4280df00042c780530012107c21b8d2711ae351a000c0011a35)) (q (ReplayFast.packedGroup 6 0x269c58593d3144d016602585b1002e0074a6a873d1cbe003c00485c307623d9407b80f5054a01640d880130eb247f462a897c80b3083407080cf04f63a844f28de103ba3dca025c01d002e535472f800f0096170c32f83b11eca03dc152921309320c8c4c9404b8b22005ca6a820d0b621cf42e283f50bfe001a00ec01729aa1cf472f801d001e00240f1804b016a01642c88911027a052411d8de11415016600787cb03c6005c3fc804b29aa002441b81a50b62078c2e2841100b21a141ab811129761d5416d40b58b62078c1fa85c50762095c41b82730c4a0162025d291002e535402585b1001e00240f180b50ff2166c05f81a50b8a104441b8685022252ec34f8c1c817f0ec489885c302ee192205ac009001e24440d6813d1841012e2d881e31b86012c02180590c4a20da025c0bf074e01bca58400980c2039ca6a81af0e7a04b4025811d006a002482b81bb03ea047c00780f101e6082c0148251016a247c1d889e707e9047e030812d20ae00d40f1811f0a32082a08fc06101ce5354096804b20ae0632073c20101cd012e0049497023e047482b80351cbe01840258505024a049c00780f107623d92092d057023a012c17e92128097047c02582010ae1012e08f811d20ae00d472f800900960c8c24c84ac809704b4030873d023e047482b80351cbe0024078832311fe20b4160804b14c63e0208fc5c301cd04760048a03023a48f409690571b860fd45db803c823b04b482b80351cbe01840f1811d024a047ca6a873d007a0fd428c82c0823b415c030811d024e03c401a8009106e525a08ec11d250e415c01a88370402165a096c0090f1104866cd8ebd1ee23e040278c12806b00d4073c009140500d6897803501ce1a0201ac0350b8601cc112820d01f6415c08a83f5000e0f3c0968121168504b61e783d914b624ec4c7898b0e3e100c0968f6708562b6201ac0e720ae06ec2d880351f22171401e83fa806b0ecc0398225041a039c03081e3006a009c022863520ae16c46cd8ebd1ece077411c94bd299a0092177c8ff050d07766cd8ebd1ece31547b885a5150100d631a8061037606bc01a81dd20ae06ec2d8828711fe171201ac3b3044a08340049057006a37e41778d95084610bc6cb8d99013e094a177d057001208341d9803500e63d9c11cd0571bf216c40f18439084610bc11c83dd1f023e347bb80211ee108e682b8df9085e10ec21184390c6a3e047c789331f1a3ddc21494cc806b37e404180731d7a00d40a792fa831b08942d8815f87ea1712004c061037606bc2d8815f05f203cc84982af0556049c315818d046242aca1781af001208940dd815f01e6415c0da82f9031a0aac157862f04620d6ca3983f52112082e1608e5e831b01840d781bb02be0be482b8009036a08943ab9093041a1e4c10594cd0472170c1f4818d05de085403980db130d063607982af0c5e0aac3ab818d0c620ada0c6c18d06b60774003423982be415c0d782f900c206ec079879305561d5c15f834d13f5082e0d781bb01e60be4155875700c2415c0f183e7057e0d3411c82c90092009a0afc34900120894105905702be1014a34800901ce00f2202c009069216c40dd9057044a082c0af85c507f715ac20282b682bf08342e183f5000e1daca5886d700de057a1fac20d0086001a1a4d057297d082e105905701ce51a2160c7c7053223ca105c68120ae51a201ec5b10b8a01840dd81e304021d6409384110c8e189401e40098012415c75e40098b62018410582f9023a415c0f1807900120d2472f82c112ca362c10e83f50a322144504810314410fd603c8d8b1bd603544b8810112710d262d8806104160474040868100de194412b89650c2e09ca004c5b100f2018410582f9023a415c0dd81af1e4a0a9446d9089271a01cc5bc8081043a0024024814f143e24dc2cb84c928d60fec6ff432782de05ec07041a9987a12045f740d394e2034c1958327187e170c57940d3891a305c4f680c507ea118c1ec81d10692034c61b81a90f6a1edc3cf87e714e2110c22086f9076e0a4c8e383c122fe2e4a1a4c35f06922b34894840d0b9d034e2468c1713da031482983f508c6034c3da87b70f3e1f9c22186050b2e0a140fa8201240e2e4a069c9ed03a2123460b80c520a60fd423190c928720e346208597294230fc3778779008617cc221853b01a62dcc5c987e30c3a2ea21a4c35f06ee0d9462088cd175106a61e7801f091a4324a1c838d188230fc38a87790cc61cec0d4853b0bba16da0aec43d216224c209dc54116f6080451f81cd0232107c54f89a500e62c2c8df813b22d22dac1158231018a2d3455481370692057437589ba887f2a34801441f8f1204ec20f442580de2e0a20fca3f039a15045bd8201005245a45c189a5045608c45a6836721921ed43d8875b0f4a0fe4a088b59053a473c18c82288277269426d8b6b018a07448b48231169a15045bd822b0402070c212806f17060d9c9b7841f134e04ec332803316fa46ac839870918524aaa212c9a509b62dac06281d122d208c45a6854116f608ac1008a9f155204dc20fca3f26de04644d3815d00661eac86c441d85b2361a208c257057d000e228800282b72d745b38b75133a2dbc5a48b6d14760e740e5813b0232056c402440f80de0202203c4a900a50ac615881be88031cb436b8572879f) (ReplayFast.packedGroup 6 0xf4079818901e2047a079c06f01c60114079403d80de038c022803d01e7289413c403d801a0124022818901e20b6c614804501e2038c139817b02de00f2078c0e30082012400c826901e2510a01ec27b01c2088c071800f0016049c01a803d1482141424c40f1881e03c4a27872f01c601141378041045216c42078011001e0a1c37481b711b211fc1c340f1a156038c022826f081e012424b944f271a31fc02940e3881e52840718be50f120124022865101ba180c07a863b12ca083408280f281c7038c040806f0092011400680f70f12037490880530c064e3429e8a7b06e615a2071c04112ca08a4039820101c6170c07840e392ca0104114820100e600143ca804101c64e84024812d12ca0104a5080e301824e840398479045216c42b58011076e104489f866310ee054438a80dd0a4e158c40787d506fe0f8a071c965008208a4024800b0402047407193a1022617d499f813d88221412071c9650082083403980450b860f3c071411d92ca01040058011045216c42b5800f027a123406790ab02261cbc1fd811d0a0a021414088f50b0a191209ec965008208a4022820100e604f424985c30f2a0f5a09ec3cf0925044e4b280410452080407381f517ca1c8c08980f4825b126499f41298e0e0d3c62d8302824b16fc51841218862229208fc41900a504764ff868c821b21342378be308e2275a082c05117ca0434082811d0a1e484208ec053294218fc08083a30fe247ca086c10d07b201cc18f837308f244d2086c96500e60c7c8f987b50eb6262c1fc9189165a50c4587410580e6216c07e83790d520e2480140f780e60acc3c4807301ee0dc41b9885b00de037207bc0c1061244d2073c07301ce25fa063c9650ad60ccc306820113e619bc0638285020e178c1a940f580e64e1451740f39df24084715888d1fb903c63ca800481cf0a6458840df9482001206ec07303d502fe09b91ca804306540ac8020816b189c03f864e8157103c32840a7814a029c42d4089800a06f46274087859e2942035c9c905322f5a034ca0b22290196192800480b3248c00240399196014a010c07310b500160028d9b00420224004402180123af478080dd14c600847b3401d800a366c00e83d90012124c04491be803b014c0028d9b003a00e41d080591f1e010c0328df911f610bc2118f811eee124c2b7856d0bb22c4c2258181089a156c57786c522521b749588869299a0d6c5cb8aaf06ca3d62032c043047a00146cd826b04da218c75e8f111eb2397c472877321561e1c40a92771eed01661d080051b3617a4210843705ca4f147bb8f8d012a02ac0358054807300146cd8155001300146cd8009003b48f47b34009800a366c0048f8f003a3c0403c820d1d7a008631187730efe3c040028d9b237e4b1c9ba8f70803b08942d883be80130eac7c0400580a601a40048a2900e600e4002801d28863af47b38f8f0c363e042108f7700423dc42d78a9304521722010cebd00723d9c0028f8f0c363e0403983dd0041001602c8f81000a016c1e7810c80b7016ca55864724f50016004800500723d9c03283d907ba0afc7b840659f22002401c8f6700e63af40348a290cf61dec3e28c530ab21324a668e5f29023e3202cc0391ece01cc75e8069145219ec3bd87c50b4e002423183e1137e314c21584171f1a17645779257083500e66e18008805715ac22c40218012108421b8f771f1a02549af86fb1536397c088852b1f2100767b38f8f07b224cc56c8b85084210dc01c8f768013007402c80731d7a37e40348c5514520024788802b0086172497680651f02298c7b385a7150249a40108f7080cb00247888ebd1bf209247b3805909c60072015cdf900123c440438069145201cc75e802b0b5e16c49f0822d1e01002600e805900d2010ca21801d00b2010c03480650b7e00244b54065803a07941aa85db03ca21bc90e401d9bf23e3c00e8f8f278a3d9c75e85a100e637e4034821d01aa183c487861b15023ddc0048f811ee20194450405980e63af46fc806912ca083462a8229016a3e3c02c85a10c1e0f5c5318f771ece2a4c10b40b580a637e484d8f771362298c70e40218b5e3d9c6fc88fb084600847bb405987863e0201ccf8d03821bec41b401d94c60eb47c040099b36002400e8f8107be29cc7b8401d94c600261ec8d9b1ece0f745088f70800f3af49328009000e005ca6a820d0b621cf40f1801d0b8a095c20888c9126608f41d38f22803b01cc003801729aa08341ec8c5324ca3d9a004c00f00120ec475e80170e7a53541068007001201cc00e8e5f01be24dc01c82d9020a24cc05a80591f0102d60948d9a80b316c489f8513093100e67b68f87004a314c7b982bf15263df421184211bfe12fc7cb401d8012001c00b94d5041a1cf400783b100e6397c00e80591ae6365449b8039004a1ddc23d879108fa0a6a02cc3e11ecd012e039893e8013005ca6a820d000e00241ec801d80e624ca004c73d07ce0fb400383d91cbe317428b812105b23e42003c0071b86007400480070096397c0078f65118e03d49a488c70012038413d83d10fde0864610404b9cbe417c7b280f701ea0a9402580e1019e279431984931325012e9a488c6800f012c00e801729aa08342d8873d001e07d40f1859b00b217141fa80070bb6378405a80f70f96247a05ac2a515fe)))) (q (q (q (ReplayFast.packedGroup 6 0xfac8f740db8b9613cc2fd85c900b61cac330868c802b00545708373002a288c579811515c6045c570830d1f5e2be44bb81cb020218544bc812f06622a1c72f92110a1e062406d4115802a2bcc570863f144604044bb81cb022a1c748f9831f0f6a1e6416f829d023225e419c8c5920e22bd208cc97715e6288c00a8ae1022a04bc08c8a86825f0c7c31f810123e61ed43cc82e10f6620843db87650e3a14d435d81690d6e21f4122411984121cbc511801515c247cc3d98821022a2bcc31f921128c623c208ac01506e62b8206dc01514462bcc4bb81cb21921edc40981cf15f21ecc41087b50fee3d6c29e8af705e218d4282845715e900564b28afd04920df400a8afd00de2a1c57281370102288c57980ff15c20c7c72f833904920d7c4bb91d90ec603443ad8115023204bc57a815901b652ec1f48e7e84932bf40378a8714462b841b8843e848b1a3c131420995f208245798a2315c215f45838a8700de2bf2104caf1144500560be8aec8017002c00a8209108908ee4568272823b04741ae42398012466a116c90122d1085e2418fd0840f088402941eb87ce529a06cc3c901b1079603980c6838305f402941bda2d208cc13b4185850623441424165864e419a081c31b0651031e0c28b350026040c0b28b2f037a1cb406341bd961607040de8a2f071210fa0e0ca2f1616004c59c806f16762c8c2368b2a830f147c1784165945e0734585801316721964269885f030d040e585801316720c84002401392ca004c517832f16160c7c0024013830a2cd40f29129002628bc58581bd087d004e1af8185166a0794894885b0e5a0704184856b038e2c2c1c1869d020e004c287853b16562ccc08181650ebe1d843fd87b3071a50e43758b390a3a198c5974013830a2cd40f281c1066615ac39681070d0e198432f94c5296a06c400941e59616079459d81c1030a2cd41998a2f131a484442d887d1645079659d8185166a079429e8b330d222cac517850f161618fc63c41e5931a216c58881c1145e045c2878b3b06121c749e187b50eb62c2c0b580d50a8d07065888a2f062600120c2ca2f16160c7c0c281c10e42216a0e0c06f22162cea0c3c18710b506165859099030a4daa0c3c06f1675061684c806f037905f60b6806f02f3165c298856482db056c29982d282b72a1c067c29912a1025e0218964808b2fc413240238d12018a00dc097004608040c3801b24220cca00dc1790036011445a8b788047008c475801a81870dcc0e04023830e05e42bb8701242201140118332812f0ce400d817902da061c9088495012e007c02280cf1215025e05989648123403477482d51f61006e0bc804501860794341804502f2006c00f809102b649c41988023012e172416881dd12c9056e341919b0b620a2a061c1bb16f1006e0f28689008a06148cd8c390036030c15d8676818707940229241030e2a642e183b2803705e40228b79019e06140f28045233605f40228c6f02f249040878ad1030a2de4061919b030e05b43dd8305005a448400d815b0b860ebc54c41e5808a4904022919b187206140c3806f0ca20aeca4b870b090d078e037865083bb09c40c2827283b7247416541c186ce2d32013c02704061fa20dec37106de216a045cad7011502fe1b480be823b176c08e411b86f2046a0dcc00b0541058e2358162835b11f434d41818dfe06020d3c1b703b5069612e80bc833700bc233419580fe4c1a0c6c1cd034d058e290816283031c244db41778612254a0b7c3d90be9057e14b83ca82b3288c4bb806d15cd04b691e93ca816f024c05b4109870a01bc1c140f38b4a168480940e3923629fc1908a4281974b2406540e1859a2e92038c3f7132d01064908108806b0c7c50d401d8b8606e2008c96905322b92004c0e30092002400c800901e6038c024804504f209cc008816f031205ec16d8bd305ee09ec07040118022038c0228b808023038c022827301e600d400e804900220034395873b03f209f403840358102038c0048049008a010407985d704020cec00c81890069047e0dd88e681e30a2417b80e080830ce4004403597a60b6a004c0f10012003e13280048013002407880f30ae213bc0dd87128013038c02180e3008a09cc02480f301e200d41188279023e06245c083510daa1b2430881070cd246fc17e800f0562002201ac04501c603c4096804102b22ab401a4159808a038c096804101e60564181866901c60114139823101e2003c158800482b303c4071804504e609f4118827901e6003c96c82f9048a294c3958b8102de05ec545404181c60114139823101e203cc0208011001e0f5c4a992e7177e2da45d3412d846a09ca078c0f101e504762f2803a81e7038c020804501e6047409682290b6229040af412d823a0cca093c8ab00a5047607985c3003b007404041138b4e2a02038cc2900e103ce198803d8622001200ec01d007a00340718049008a003c078833b0bae00649c6837b02de05ec16d811f0402136c11a8415092e4754835830703360a42078c0410b3100f62cb806f01c60124022896b0aca280c31f803d0676175c00c938d05b6047c92c8041009201dc7f5403d8b2e01bc2b28a030c7e25ac071803d049a01040248f7306c612441638ad727f60af201ec0e3057e081c118949a803b038c01e83310622007201ec049008a) (ReplayFast.packedGroup 6 0x45c3a241a985322e62016c9ab005a26ca0ccc0fd02c90656199800481a303f41b480d0831f26ac4e4899713660f344e5416594aa0a644a04031806208a2091c01901e608746258daa822338b425b86b081e7048c76a40ed8046510a055c1110b8d020e1c381ff1cd1017618f886c809f051c002404981da45b2017cfcb07663f2c0af80f3005e018402e402f9dd20fbc6d9802f0092088c03b888b10c253548068f490bee401a024cee907de36cc0178049009e2594a6a9109047a010c332900b01321684041823303de3c7c3b985d1257d013e77485c3015601cc1f78db307ce3fa402783d9201a17349c0932e81e73f2c0af938d01e6070480440f381e648f411440f390c20124184802300ee48f40b2807310f63ba4806900b200e03cc017938d090e4024357845f0e521e2c845814f18124cbc0568e1e830f2e041c44165a47a01dc0118a7300e63ba47868fe91b6603cc026858c82bf28b41b6415980121f420aac21726e1054e42787ce82a30f3c1d74145864229ba097d1bf1155049e558829912ad048611886a6823b2b7c18e831f144104669d385b10ea6054208ac7cf00a5043600d8d50820f113ca3c40358b7a06ac192803481ff0ef46e940d3856a393a05bc64700fa054203bc07300ee008c05b8271031e281c6e18b9108ea041c1ec80d30d1203fc1f4848d22a241d40299053103a0ce42e0802304e2007c5f482310b364b9c3128359292e054c16b8601184a08442d0819b0ee61dec3bf87c5066e15840f840ff831e11d403b8023016e281c6e183f30b5e007c344881d237e2fa42cd86250c4e18843828332816f11d4083818f01a61a2418480f5103a04341f683a110b618d417d8be5095e02dc33c850f265e20d44c387f301fe1342086c689103a034c01182fb237e02f4093410781ee063c03b8a071b86041c4968888820f063c444820d047a0f6403b80d30d1246cc32680810c4a0d64385821e80ef041c344810d0d9e1b6c08a8577066601dc0d8860c822b041c07b410d820e034c1c441078d120ccc0ca83390446041c1338184820f008c34483390446507c139805317a620e453187ce81a71a240f140cb80de151205fc427215a088204bd50d03d6186202ac49500a9017602e8164812707e4536407b949a0d94509407597aa0794065809300ea1aa403d82b90ca202044798e8e80eb024c61f872314e227b403d8acd18822dcc4798371087e0df45d4813700e9024e03d8093188202fc538807b159a0cbc5b9808111e62e4c1b8802d1cd20df45d4409394e201ec56689ed16e621f4029407b94e22dcc04b801500f62f1c4f6806d00de310438e81d106e647cc18f87b50f6e1ec43ad88130f4a0fe49048c37187a024c61f830f08b60cfc5c994a50bd206844f9829d0282483c5d4409383ae01bc620807b122a1cbc33194312932518c5c98493187618441b5810711fa2ea203dca7100f630f48948093057231045b991f30f6620841b98053030e30ec29e946307fe1bfc069914281275284021807b187a44a46208b7323e61edc3d7872f184e518c24680531876305c1ce8141175101ee0298b73012627b40d4806f188227b4231807b184e30fc0868c3722c22dca03dc07b13d90436a6181988127443404940cb94e20c7c5b940bf810223cc72f4097852627b2049c06f188101ee5e3847d00a501d61c9914c805b04dc18f81c706e2045c14f8743071a1bac376839f017d008e0118075005a03da03cc1ad021901d603a92b700f20b44129407980ea4adc15b80750c061cb48c940758086076202dc0810f8e397a02bc82b0d0a171202ac427040d0086010805a80570c5c1e24021808615ac01085c3008652c4011806f0d96007c48185c102be02f462784068043170c02194b11206298c200912f296201bc0d281eb14c6426c3b5802b0041008e168868903a6008a00cd23d00620fc402a8097113a01e411380190b86170402b80bd20ea0c6202bd129228a4d1438086ff00ae024c05982fa80af062c328803f0be24d8442281451482081411b81da80ab00c41f88019025d00c60188055007e01ea02ac031012e1c0c02a90cb24bd00c60188019247a19b48df84930476014a018c56b003248f4336906d26c224a4249811d0509006604b83cf0032007c1138057006208943f540578b560d54a154031812e0f3c02d8019044e007c01885f90e5a21fc04282130b5a015c45985770ae607cc0d88935092500c60658097079e016c00c822700ea48f42fd928116264b0c9098c57022a06c42308493006104569098c570a0a1cbca5a94990926118400f83c90a9623d428640cb812e00641129129054d01d606580972252075c03a85fb00aa52d496140cb807e21ac0654097812e00fc08a886b0232032e92e80cb0179046608c8225022a01bc2fd88550c05046600c81158cda046404b803f02aa04549d48053247a0564a2c82190241056604a94408233046404b8093007e05549d48053247a01e4113801f185206f45208236823304642e180788233025c01f8155022a4ea491e80550752081a04bc05302aa025c08c40db84e60bea04bc01f00f2089c04b85c300b6036c0aa8053247a0cf206dc5d915562c4a04bc15500a648f404b82a900af095402b409782aa04ba00cc097247a036c00c8a1c825f014c08cd23d0fe904560aa84270aea)) (q (ReplayFast.packedGroup 6 0x2e042bf806111aa165a030c009064e05ec0308258801725942d88617140607b45c8827104ae23e41648f2511ee197c004800b0fa104b6213812c82df199450240938e5e227c47f80930509048e14c8974822323fc63b409985060a1c424870d01310426061842515510396075810c810f01dc05b912920ea02f429d872d10461c5c363839705ce1a6485180b724be417c83a8d511c5a014c0438511147626740368260810f021c5578b5506d22e5a05cc49f132902de05b806f0316006c0bf80b912ca099c8558a0301ca02fc03b80f0817f42ac55380be81e3014c45e842702f23baa072c3390173044405b80b90e061c040b9817f01ca0ccc0788201021206ec9cb82fa81cb099c07241118d1602e205fd0cb092902e605b80b904ce014c0c5817f0046088c0888579215621546e180be822302e413388a728aa02da05cc0b70316432c07b40b7816e513405e94e1022200fc05c82230b86048c0c28332824701dc106837d20e60f6411e819c81730444a70925f005a42ac15f88d2811f11f423d89a4807f023c01f8111016e538492e80b9070e048c016825302dd048e11185c3066619040c240b9816e53841c3822301720ccc3208ac28173170c2df8663215618241fe942f0956512a047c08f01710446205808f811e02dca708223050502de6e180b700ee513450181110b2d02dea268077016e0f9c05e812302d30df450185971c5a41cc358412380ee014c2b28597004622e409185ed002902dea7082be803f007c05b4057803e015a0b3c01f0d41009e00f802682cb007c12d4125803e04920abc01f04fd03e600f80f882a3007c1d3414d803e21ca0a5c01f1209052600f881e8287007c0a44139803e052a093c01f122d048600f88c28237007c4294117803e1cea077d33f07e600b2068c31f147103166e684351d1902866ae84351b79021e04080871cd1021629a8168805f00bc73f4079803e1afc365802103ee21744b7407182a215d40a88043015101ae1578433114500c61188bcf28e500b60b289e500d601e44b593a1006200b411885f300e2055c4e592370f6e1d943da879f1356021414e82510242049c08d89c2810b0afc8de82eb138207d414181bb297500b60358079138e00c44f2896b041a01cc4d98361005a42ac2f989bd135601c4303829f287602143da87b70f621e7c3f387a51d3247340b2811705d61d0c1e081a3035901e60e68164805b01ac4f2822b00f200b40b2408593ca0a7c1b0806b138e0284a1d89cb0f6201bc3d289f5024d00b64d589b3039a00b405081c680f34e8411a803112d6007c042406b806227949d0896b003e074414c806b035201e41158235018a0216100832f0cca46dc1808775010903165c3830b014204e45ec40a1853e0c2c1b08345246d01e64f2806b03520d8414c81d1006225ac1068073215617cc5e08b87018a0c2c14f80d1156201bc5ec8693246e48d43da87b70f6247143cf87e70f4a1be48e6941102ca0bac1e08447088a11ac432406b853200c44f293a112d608c403c85f307160532018d3a112d600c4077820100d608c403c8283050a0d7c0db916e80d725ac077820100620a644f2806b02ce2f640508ac322c22f32050c9e500d60c8401881d10532059c5ec863903520d8434984550a1e50e43d887a5274225ac07782010386136c14e907301424254a088ab117a208ac0a189f90509059e018896b01de080414c89e500d601bc093816509a622c45e640ef80620a640e889e500d60c844b5820d170e059c0d48361053e0f34a1c8bd90f6a1ec403781c10f3e1e9409392291d3227d407783c104560afc794416780620a644f2806b064201e40a6c15706e62f62018c06b13ca4e841908031029a055c4e589c70306008c0a08166830701ac01889e527420c840a681571396271c031920306f6059e093852f00a5055e0e08004829b01ac01889e50642063c09cc06f037900c64f2896b0402055c01840ef853a0a6418a8b8726d201ac00f89e521260dc49b280790f6a06a415682ab0f3e04dc74c858b0b22005c07781ab179a0f4c27340a1853a0d9409b920f0f561d940b3805280f34e844b5829903a208c415f8183024e02842f98b8700f22f440a68121241a2794849829d17b20c2c38e838d0f6a1e7c8de81e9179901e60c1812702720a649d0807906fa27945ec8523071e059203cc4e90306049c14c93a123522f0411881d10abe06641ad81b7050e4cec03c419984621a745ec871d0e8d060e14c93a123522f041bd9473269a157c352841517a201e6029849300f23eaa050c29916b201ac190800526d201ac19093650f6a1e640a793a10532008ca388bd9170218e405081c517a2048414e819905bd055e011830900e6271c4c0896b04020cbc393818300d605944d994710282272c4b18127192218e40ab80fd0f45071e4e5806f12ad060e4e3830900e61c9c1b0896b0402136c19789bd00d60594303818d0f6a1edc3d887b30f32204c3f387a5104211cc4e28157038e068c09b895700de272c31c86932822060c16e86b50cae19542d08613072a45020abc1cd053a2b0c4e0865902ae0b1494a41c780460d0c84a920f0456270c4e5828514ae13520e0c06f00464e84a388309037b049c068c0d102c906b6222844708d221920d5d1bf215607d4115896128ed034601681a901a2) (ReplayFast.packedGroup 6 0x3403f875114810036006800f01de037a007c00f009e03e4a56404f935e013c72f8069a2520b0202fcacf134d013e00680791481003e0078079115d003e26a800d014e124c01d400d8e5a516c396800f060601fc36f86990d2e0034909814d0076123426a83ed00a609940ae400d801e0c0c03f872d0dbe017c26a944b0076080402784930762003420985b91971013e181807f0a9e0474002400f8cca0804007404b8dbe2a742a7403b808e541401d804b1b8601a408a404b80a600ec89495050032011c025804f028e00141998087016e1f3c44b9065265e027a043d12901020f1ca4b404f809600ec89480812a0a114c00c8047009e1c5c05d80a3000a02dc04083350c5a028404380d70f8d02ee44b87cf20ea0ed425c404f80761cb4894950508a6011c0278897072e41d43e7404f807644a402380811b86021c02788f28147055419a4087818a0cd2027c081066a120c3e380c4809700ec085800a80771cb42bd81b12252011c01d80530fea012c03e80b729c20bba025d129008e541401d80530fea02040258087009e31ac0aa8004809744a439680470032114c01d80530fea41d404083f30b5e012c45c8e2d18d603cca2584b5085a20f4a618b4a80970f6402580c88077541402380690076541436086db00f21cb48948019008e02f4058807701d22404138409f933a27bc4ae894509a627aa025c075016e024c0a38483032e012a04ac3a101fe091c21b86fb1d7d00c603781d7008e033401880950196028c39794b5013e518c0c58053017603f2065c09f01ba39a41c583611cbe026408b40958062011c03780cb03120252065d2110147038c0ca409580de03749278278806301bc06680470aca037410081c30062045c04a805318520d8404f80a3188e062413c40a39cd2062c07e409f813e0a644a7810113e1027e53e810100e902560e190cb0e021c0c3b482850512047c0ac824104ce2852034c0cb00f2225436686db00de028c09286c10dae01dc05885c7012a1d04204809f084e093c13a91690f2a01a204ac0950e81032e05180ca81774ac405d40a38a7601e4051853b024a1b3436d86d7256215ec0d8827525620ada092c6cd024601e446041238896519c29d8494823301d414c89f0804f157c0134105820a00b200ec94705e6007208bc9b905322ec2082c0dd01ea04143c441118016172a087c38100f9015e2d792c300ad00f601e8f2481fb37340ba8e8c819f01e406740d181a2051451c40cf80c2033a07dc5c3001503c624c87f481df01e4067c72b022e1b7a03ec00b00f2011c1964079819e01e403e88a9024a002a03ec6470cfe01f409540cf8c8e01f41ea40bf86c20dc455240b3968a268a02fc6ff00bd000e0dd8002815f0fa42e9401b80365132055c0231639029e8248b5680bf1c24094400380be000a04cc0230281024e7e8805a808f004c1e78047079e008c03c92130cc2197c12188ff191101e603c828d0d961b5c00992b707c901e614685f900f101c63e0813f1c7901861e78013812601bc03080bd00e20264009825500a617fc2ec80ae80e3024c037809900260184038909b07da069402982551591026604c85c300250266030896481270184301401380c2180c030881b0e5600440378061004617a40a885bf0aea1264a0d909b017a014c03980131c3e21dc42d8a8f014e52740e4852d07322612030c04309320184011800b003208a4030800b0b7e008c01088ff024e2c4c22e8043003253a41d780ee80c3008c06f80430046172c3b887a880ab238c18f870e808f006407640459722056201ec2c911ee00240dc87d08023004400fc00b001d004619c800b801600440308683003d004600580770016259401e802304e600440228b2712c900460228011010205a44b24045807a0044005833b12c900f60058023033e002c03b80810022002c05b91a30b2d007e198857f140601bc2b2802312ca165c46a80090472006c0ee810f023e077c13c40118b2e007c008800b007a280c2bf87df0cca008c4b28101010207f403b88d51b8604642b2401f808a007a008c01f002201163978a6322890046008800b004625945c080b7008d004600a800b140615fc011830912ca01bca38819f264a033c0088053026e05b48ec87610f6650ea00fc06100aa29cc00f8015001600f409187250b06280c2bf8023061225948e3804509d64fac07d80fd10161ac41e380cf0f4a0a74179835f06f601bc8df80110aca0584078406180ee002a02aca7314c647bc213815e808b0a644b9403d8662002a00fc4631121007615582ad002e4ad2005c9650016215400e803d0e1a16ac00f899106220204105403d80160a240dd80450009007600e801f801623fc1428289036e06c40dd8a8b00790076037800b10ea05dc002400b92ca16c430b80610d0a19fc12b90ab04e6007400580b30432129490880bf0afe04b402a400b8ae216c433f801f04ae002c1c38167015601f405a90d5036a0b040df8e5e803b018412b85710b6219fc00f86850016259430b800903ba0e1c83381670286535400e860b02ad01864b285b10c2e01841398093001205cc04c8017022102662d8809929aa05640b7417391fe45ca049c061140642ac04987e081e32594139806f02fe086405f80f080c3002c4b2826704f609f411a8233140616c430b89490aca))) (q (q (ReplayFast.packedGroup 6 0x501c00740158532005202ac57f001a003c0378053002a1c9c0be815b02d601740528974805f01dc15d4001801e0ebc02a85c3005e000491e805b1496001202dc22d02c90156017801e80a3048409c402f80ee003c017801b009f02dc1e3402f875e0fb41f3800100c209cc030815300a5000600080a907420ebc1f6804f00ee003c774900d01220b64017404f81120eba000c3af07da25942e18be500e6031c00680dd0e320f9c8f780f500c20f6414c89850c0e00044c48587012e370c44b87cf130500060e6832b0e62196482e83bb00a2127400088590d563bda025c071000900fe002813f001d00ee01192d901ca251a01cc5ed023100de0eb920a806b123c232821480630b24007c035053200dc0188035001e00345c18a9f06ee00e43db876516c6029404280748073003c0068b8300622a7c1bb871d006e00d40e8818d071a280c4d3803b149100de01c8a3e8063003c018803505322d8c025871d006a074401b89a726de0e343d98821051e031c01f8b4d068201d201bc037006a00e414985c30029012e00780310f120d9c01a803f05322d3201fc037007e059ca39403f806a0a6400789a726de00343288075282602647c84039853200d201bc035053200e44d3803726de003c0068b83009e00fc31b8074807f003c0068b83006a0744025803f00e9013e007800d17060dd406191a9018d012e2769294807f003c0068b830a622d8a01bc02d0072269c51f803500da4dbc007800d17061c7401b801503a22dac09881e516f600fc54f80752826040c5a0813b13e6026414e85df169a030c15f869305ea063411581a106961ec201fca3f001e00345c189f700e900e6007800d17061c7401b8015005a00d451f806d00722a7c1bb803b168229241dc403b865e04ea01cc037002a012c51f802d006a01b401b8015000a0794007800d17061c7419780991682030c1dc4037852600d64d28035052a259a01ac0371332003c00689a9006a267429880470f122ddc4d08039001e269400689a9133217b449e81cd0d22209c492884300aa0e9426d899a806f003c01a8037001a0b04040805b010601540f385f2806f0c24007800d135200dc4aa93c30f6620844b18789004626944cc8537104e1ae44d08995269600fc0c3403793322674184800f127a07344d2800d135214c42f6878901322654349892a806b24f401a800f001a26a401d804f001e00d4287800d1352432c01b837506ce25f48b88994806f003c01a850f21961c0c37f81d7009e011c4d3800d135206343d887a50f1209c4a399045045626548a58135134214240c980370321013e00789a706be06343da88311fa200344d4899d282619e201dc9550a6a267201cc35f06ce09c41188994806b1e2401c89a7127a255401a800e80733f44007893d039a269c00689a9133a1944a098f9101322654349836708a9003e03d800f1339004e00c8228801f00ec039937f0072004c0a0803900de003c4d380b300f602e44d4400f8072043c03d89a9009e02cc01d800f03aa53bc406882100be0d7c1bd89950d72266202fc07b0072043c4d4804f016600ec00781d529de2034410801304e208c44ca83670d72014a01cc03b00720a644aa404f8166149402940398166072401d800f0a5253bc40b87b90026013c483902305321e2401c80cc809f0c2402f89a70076013c39580790d1a0a643328054809f00ec14c814f01020c243e380550106013c501405f8166072401d800f0a5253bc40b87b9002601a403e805f287101f63398fd100f70a6401d406980a602cc01d80cd0c6e0ddc174405f85321e2401cc03906ca265201dc70b007500e61be8038809f079c8b4403b8166269403980c700260a4c00a804b007644d2025c3090276292201dc35f021200e60f38270801f003c01c89a9001a1c2a01cc039134e00ec03084630e16309c3e38081133217b4746403b932e023c4cc4039801e1c2c00689a91332011c2f6800d135219cc4ce86512826408201ac00d135227dc4ce400f8906014a006c9af001a1cb4034804b006a01e436d86c10546003c7344035807201a40258e5f006a003401d8a63008e1cb4716868d0ace013c4658912809f0034023853b225202f483a8823068e12d201cc03500d2003401d8a63008e14ec2b7872d22521c1c38680b11c5a21a41cb8a7920ea00e2025c03500760034531853b0e5a01dc716804b0e1a1a0c11f8c1c8097003429d803b14c600d403b8e2d00d2011c2b7872d009e012c029404f94c61b8438b86970302069c25983e908a20bfa01ac03b008e01a4029803514c6013c05b867c809f00d401d800d008e01a4029804f0672088c199807722521b8c73488b100f62eac05f867516d9013e531807d0d06012e05b88cf0246232a01ac0691cbe051c1768079045d003e894800f134e017c72f83710069003e894809300761234006853b00d2397c489803501a2058c190832b14790036023800d00fa1cb437386e5230a225434b814a801b011c006804b022100360068223001d012e067800d103a003e0078079298a1a6434b80cf02360442007c00d001e1cb4a018339066615dc0d7804b0dbe1a5c0a6404ba80601fc0a4400fa3c200ea006c03b14c626bc002872d001a01e428280f900960472006c9af000a1cb4007800d0096051a006c005001a4f54520400f800a) (ReplayFast.packedGroup 5 0x175a002c0050026003c003804704e208d408d823314c209e401e82570c4e08a44318b948027003c0108025002619b400a801e804b001c0238001002619b400f82bf04ce03c40204021800e08048b484db2866267c332803301b206cc9098034803f00040134015800e04f40154009893200e2003c019001203ec0078007155a01141144007801200540008043003e00940038052802b003c00480fb006215fc11480450009002600a80fb00120ce419982230472070c42a8050802b010c010800100ee00a401f8014809304bc029404584ca0804525402185820082003c007012900fe00380f28073001c4434031800e145a017c007275d009e0039200804b001c75b4021800e38f200fc0071d8100760038efc802b001c03a805300723bda003c047003a0054030801d002a003c02980070032087400f80770036146c09980010876019a00fc077000e006410e8d64803b003c012801f003a08340078025003208a40138021270200040038019000a0ad401780310f06014a018c00100e619ec3bd87c50b4e001c6f68f4f0c1e22343a68f4507b2026c5498f48805f001c046401d804a00740074027801e001c0454025801e001c01780b70046000403b8073001e08340038019004e092c28d80d50062044c01280530846142c3fa80af1fe100960078023000201dc01380070032146c24280248063001c3f24027801e000403b800700a6009c21d8170804f001c4404025804e08340078023000201dc004859d00e6001c9eb81710a0e009406a84b1009202b2013c0b7001e008c00380770d5a1af474782c300b6371200fc00700bd0076003862901a60012003c001000e01dc003800f003a009c018803f003e259201fc019073617aa018c015004f001c00e822300ba03ac00f80090f09007e075810d0675001e00f801d008e003c00c822904060804013903b276203840034027806223dc0758045001215ac013401d847202d400e80b7007d00de025800e803b00fc011800f006e01cc034804d041a259410e801d00a901a601b803f00460f64088820d044601cc06d855d1c5a04bc01240558032083c20e81fc809b01546294037807e003c011859d00d200dc1ec804d00da088c0059108809b01cc00c8c49108d00de01f80230b3a003c034819b0ee61dfc10e8111044601b40268111044600b401180db0aba38b48df825f00e23f2ca55848f006e003404e407181b60d3415682e303f501b678382d91c8501a600c8d6905b236b2030c21b0009017e00282c7056a3ce202ec3c7001d016e533805280ab238444688b8803b008c00e40158016005402a897b0afe25e44b684f902fa)) (q (ReplayFast.packedGroup 3 0xb40008003001a001c0059337093200ba005c00f13f6001c00294ad0015000e0098003000a001ca55800f00c627ec01d82ba8027004c0018007000200b406c80268027001c00294a68017001c00180d90451000e002800707b600dc0018001000e089c017802c8007001400383db000600dc027800e800700140038019000601dca214003800a001c00c80ed04e609e4a558001001e002c11180130d62009c055855d002e000c63a400b800a001ca574005800a002a009c00700590016003802d000a0054111801b0002008c0094015800a003c19780070002089c3458077005e009c358806b2126041c0f040138092) (ReplayFast.packedGroup 2 0x44000800f03ca011c00180f700ee003406e81050b862f9431c83910039000e0008073000600040f2856b01ea01cc0078105001a01bc060847910b61c94032938917ca267c07340038b860162000c001000e00142e54001800e00b4003800b000a50ac02b800300020034004400b800e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28173 : (runProg 6 (evenMask 217) (s28173,get4 s28173 0) p28173).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H3_R1.H1 := by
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
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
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
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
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
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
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
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z746 := (m.upC 14 1 [15, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z750 := (m.upC 14 1 [12, 46] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z753 := (m.upC 14 1 [10, 46] (by decide))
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
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z925 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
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
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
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
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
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
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1938 := (m.upC 37 0 [39, 45, 53] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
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
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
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
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2496 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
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
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2550 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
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
  have Z2647 := (m.sepC 51 (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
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
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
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
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2982 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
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
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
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
  have Z3177 := (m.sepC 61 (by decide))
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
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
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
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
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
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
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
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
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3910 := (m.poolC true [21] [16, 32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4173 := (m.poolC true [13, 47] [16] 0 0 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4438 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4662 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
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
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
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
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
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
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6044 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6055 := (m.poolC false [5, 27] [46] 0 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6119 := (m.poolC false [9, 24] [46] 0 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6123 := (m.poolC false [9, 27] [46] 0 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6271 := (m.poolC false [18, 40] [46] 0 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6275 := (m.poolC false [18, 43] [46] 0 0 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6300 := (m.poolC false [20, 24] [46] 0 1 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6320 := (m.poolC false [20, 36] [46] 0 1 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6327 := (m.poolC false [20, 40] [46] 0 0 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6331 := (m.poolC false [20, 43] [46] 0 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6424 := (m.poolC false [24, 39] [46] 0 1 (by decide))
  have Z6431 := (m.poolC false [24, 43] [46] 0 0 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6451 := (m.poolC false [27, 29] [46] 0 0 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6463 := (m.poolC false [27, 36] [46] 0 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6487 := (m.poolC false [27, 53] [46] 0 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6635 := (m.poolC false [39, 43] [46] 0 0 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 24, 43] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 40, 43] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [24, 27, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [24, 27, 36] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [24, 27, 45] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [24, 34, 43] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [24, 36, 43] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [24, 39, 43] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [24, 43, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 57] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 40, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 40, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [39, 40, 43] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  intro h24 h32 h44 h72 h76 h82 h87 h88 h90 h96 h102 h106 h108 h114 h116 h120
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u23 := (R u87 Z1129 87)
  have u49 := Z2507
  have u113 := Z2508
  have u52 := (R u116 Z2647 116)
  have u63 := Z3230
  have u127 := Z3231
  have u31 := (R u63 (R u32 (R u15 Z1563 15) 32) 63)
  have u95 := (R u127 (R u87 (R u79 Z1599 79) 87) 127)
  have good : Claims4 f s28173 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3738,(R (R Z7811 u44 44) u108 108),(R u1 Z3 1)⟩,⟨(R u87 Z948 87),(R (R Z4898 u72 72) u120 120),(R u87 Z948 87),(R u87 Z948 87)⟩,⟨Z1894,(R (R Z5808 u102 102) u120 120),Z1894,Z1894⟩,⟨(R (R Z2804 u102 102) u114 114),Z6982,(R (R Z2804 u102 102) u114 114),(R (R Z2804 u102 102) u114 114)⟩⟩,⟨⟨(R (R Z193 u72 72) u76 76),(R (R Z4110 u76 76) u120 120),(R (R Z193 u72 72) u76 76),(R (R Z193 u72 72) u76 76)⟩,⟨(R u87 Z1174 87),(R Z5059 u90 90),(R u87 Z1174 87),(R u87 Z1174 87)⟩,⟨Z2045,Z6095,Z2045,Z2045⟩,⟨Z3101,Z7154,Z3101,Z3101⟩⟩,⟨⟨Z475,(R Z4622 u106 106),Z475,Z475⟩,⟨(R Z1389 u95 95),(R (R Z5331 u90 90) u102 102),(R Z1389 u95 95),(R Z1389 u95 95)⟩,⟨Z2339,Z6512,Z2339,Z2339⟩,⟨(R u127 Z3249 127),(R (R Z7338 u44 44) u108 108),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨Z712,(R Z4789 u72 72),Z712,Z712⟩,⟨Z1546,(R (R Z5584 u90 90) u120 120),Z1546,Z1546⟩,⟨(R u49 Z2511 49),(R Z6763 u82 82),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3500,(R (R Z7668 u44 44) u108 108),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3823,(R (R Z7848 u44 44) u108 108),(R u65 Z30 65)⟩,⟨(R u24 Z987 24),(R (R Z4930 u76 76) u106 106),(R u24 Z987 24),(R u24 Z987 24)⟩,⟨Z1930,Z5828,Z1930,Z1930⟩,⟨(R u113 Z2940 113),Z7018,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨Z247,Z4274,Z247,Z247⟩,⟨Z1259,(R Z5114 u90 90),Z1259,Z1259⟩,⟨Z2104,Z6168,Z2104,Z2104⟩,⟨(R u127 Z3163 127),(R Z7195 u82 82),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u79 Z555 79),(R Z4682 u120 120),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u32 Z1407 32),(R Z5386 u102 102),(R u32 Z1407 32),(R u32 Z1407 32)⟩,⟨Z2357,Z6603,Z2357,Z2357⟩,⟨(R u63 Z3270 63),Z7472,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u15 Z731 15),(R (R Z4821 u72 72) u90 90),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1712,(R (R Z5677 u102 102) u120 120),Z1712,Z1712⟩,⟨(R u49 Z2548 49),Z6829,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3578,Z7695,Z3578,Z3578⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3875,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u24 Z1078 24),(R (R Z4977 u76 76) u90 90),(R u24 Z1078 24),(R u24 Z1078 24)⟩,⟨Z1999,(R (R Z5851 u106 106) u120 120),Z1999,Z1999⟩,⟨Z2987,(R Z7052 u82 82),Z2987,Z2987⟩⟩,⟨⟨(R (R Z299 u72 72) u102 102),(R (R Z4412 u90 90) u120 120),(R (R Z299 u72 72) u102 102),(R (R Z299 u72 72) u102 102)⟩,⟨Z1296,Z5166,Z1296,Z1296⟩,⟨Z2143,Z6244,Z2143,Z2143⟩,⟨Z3209,(R Z7236 u82 82),Z3209,Z3209⟩⟩,⟨⟨(R u79 Z647 79),(R (R Z4741 u72 72) u76 76),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1465,(R (R Z5518 u90 90) u120 120),Z1465,Z1465⟩,⟨Z2390,Z6672,Z2390,Z2390⟩,⟨Z3351,Z7596,Z3351,Z3351⟩⟩,⟨⟨(R (R u79 Z757 79) u95 95),(R Z4862 u72 72),(R (R u79 Z757 79) u95 95),(R (R u79 Z757 79) u95 95)⟩,⟨Z1789,(R Z5765 u120 120),Z1789,Z1789⟩,⟨(R u116 Z2683 116),Z6883,(R u116 Z2683 116),(R u116 Z2683 116)⟩,⟨Z3635,(R (R Z7736 u44 44) u108 108),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4012 u72 72),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1094,(R (R (R Z5026 u76 76) u102 102) u120 120),Z1094,Z1094⟩,⟨Z2029,Z6007,Z2029,Z2029⟩,⟨(R u127 Z3049 127),Z7114,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u1 Z414 1),(R Z4564 u106 106),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1314,(R (R Z5232 u90 90) u120 120),Z1314,Z1314⟩,⟨(R Z2237 u108 108),Z6416,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z3225,(R Z7265 u82 82),Z3225,Z3225⟩⟩,⟨⟨Z692,(R (R Z4765 u72 72) u120 120),Z692,Z692⟩,⟨(R u32 Z1501 32),(R (R Z5555 u90 90) u102 102),(R u32 Z1501 32),(R u32 Z1501 32)⟩,⟨Z2454,(R Z6731 u82 82),Z2454,Z2454⟩,⟨Z3452,Z7644,Z3452,Z3452⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R Z4878 u72 72),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1831,(R Z5792 u102 102),Z1831,Z1831⟩,⟨(R u113 Z2743 113),Z6934,(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3682,Z7765,Z3682,Z3682⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3756,(R (R Z7823 u44 44) u108 108),(R u1 Z18 1)⟩,⟨(R u87 Z960 87),(R Z4904 u76 76),(R u87 Z960 87),(R u87 Z960 87)⟩,⟨Z1912,(R Z5813 u102 102),Z1912,Z1912⟩,⟨(R u127 Z2846 127),Z6990,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u1 Z201 1),(R Z4156 u102 102),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R (R (R u87 Z1180 87) u88 88) u95 95),(R Z5074 u90 90),(R (R (R u87 Z1180 87) u88 88) u95 95),(R (R (R u87 Z1180 87) u88 88) u95 95)⟩,⟨Z2049,Z6120,Z2049,Z2049⟩,⟨(R u116 Z3112 116),Z7162,(R u116 Z3112 116),(R u116 Z3112 116)⟩⟩,⟨⟨(R (R Z506 u76 76) u90 90),(R Z4638 u120 120),(R (R Z506 u76 76) u90 90),(R (R Z506 u76 76) u90 90)⟩,⟨Z1394,(R Z5336 u90 90),Z1394,Z1394⟩,⟨Z2344,Z6539,Z2344,Z2344⟩,⟨(R u127 Z3254 127),(R (R Z7365 u44 44) u108 108),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z716,(R Z4793 u72 72),Z716,Z716⟩,⟨(R (R Z1552 u90 90) u96 96),(R (R Z5618 u102 102) u106 106),(R (R Z1552 u90 90) u96 96),(R (R Z1552 u90 90) u96 96)⟩,⟨(R u113 Z2530 113),(R (R Z6788 u44 44) u108 108),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3519,(R (R Z7673 u44 44) u108 108),Z3519,Z3519⟩⟩⟩,⟨⟨⟨Z35,Z3847,Z35,Z35⟩,⟨(R (R Z1017 u82 82) u88 88),(R Z4939 u76 76),(R (R Z1017 u82 82) u88 88),(R (R Z1017 u82 82) u88 88)⟩,⟨Z1934,(R Z5832 u120 120),Z1934,Z1934⟩,⟨(R u113 Z2952 113),(R (R Z7029 u44 44) u108 108),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨Z267,Z4284,Z267,Z267⟩,⟨Z1280,(R Z5135 u120 120),Z1280,Z1280⟩,⟨Z2109,(R Z6200 u82 82),Z2109,Z2109⟩,⟨Z3177,(R Z7216 u82 82),Z3177,Z3177⟩⟩,⟨⟨Z579,(R Z4700 u120 120),Z579,Z579⟩,⟨(R u32 Z1412 32),Z5395,(R u32 Z1412 32),(R u32 Z1412 32)⟩,⟨Z2361,(R (R Z6612 u44 44) u108 108),Z2361,Z2361⟩,⟨(R u63 (R u32 Z3274 32) 63),Z7569,(R u63 (R u32 Z3274 32) 63),(R u63 (R u32 Z3274 32) 63)⟩⟩,⟨⟨(R u15 Z737 15),(R (R Z4825 u72 72) u90 90),(R u15 Z737 15),(R u15 Z737 15)⟩,⟨Z1735,(R (R Z5690 u106 106) u120 120),Z1735,Z1735⟩,⟨(R u49 Z2610 49),Z6838,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3593,Z7704,Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3881,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1082,(R (R Z4988 u76 76) u120 120),Z1082,Z1082⟩,⟨Z2004,Z5856,Z2004,Z2004⟩,⟨(R (R Z3012 u106 106) u114 114),Z7096,(R (R Z3012 u106 106) u114 114),(R (R Z3012 u106 106) u114 114)⟩⟩,⟨⟨(R u79 Z341 79),Z4438,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1300,(R Z5173 u106 106),Z1300,Z1300⟩,⟨Z2153,(R (R Z6275 u44 44) u108 108),Z2153,Z2153⟩,⟨Z3213,(R (R (R Z7243 u44 44) u82 82) u108 108),Z3213,Z3213⟩⟩,⟨⟨(R u79 Z658 79),(R (R Z4747 u72 72) u76 76),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R Z1471 u31 31),(R (R Z5525 u90 90) u106 106),(R Z1471 u31 31),(R Z1471 u31 31)⟩,⟨(R Z2398 u102 102),(R (R Z6684 u44 44) u108 108),(R Z2398 u102 102),(R Z2398 u102 102)⟩,⟨Z3373,(R (R Z7613 u44 44) u108 108),Z3373,Z3373⟩⟩,⟨⟨(R u15 Z762 15),(R Z4866 u72 72),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z1799,Z5774,Z1799,Z1799⟩,⟨(R (R u116 (R Z2696 u114 114) 116) u120 120),Z6893,(R (R u116 (R Z2696 u114 114) 116) u120 120),(R (R u116 (R Z2696 u114 114) 116) u120 120)⟩,⟨Z3642,Z7746,Z3642,Z3642⟩⟩⟩,⟨⟨⟨Z141,(R (R Z4022 u72 72) u106 106),Z141,Z141⟩,⟨Z1111,(R Z5031 u76 76),Z1111,Z1111⟩,⟨Z2033,Z6031,Z2033,Z2033⟩,⟨(R u127 Z3057 127),(R (R Z7123 u44 44) u108 108),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u65 Z437 65),(R Z4580 u120 120),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1356,(R Z5277 u102 102),Z1356,Z1356⟩,⟨Z2295,(R (R Z6432 u44 44) u108 108),Z2295,Z2295⟩,⟨Z3229,(R (R (R Z7273 u44 44) u82 82) u108 108),Z3229,Z3229⟩⟩,⟨⟨Z696,(R Z4772 u72 72),Z696,Z696⟩,⟨Z1506,(R Z5562 u90 90),Z1506,Z1506⟩,⟨Z2478,Z6738,Z2478,Z2478⟩,⟨Z3460,Z7648,Z3460,Z3460⟩⟩,⟨⟨Z875,(R Z4882 u72 72),Z875,Z875⟩,⟨(R u116 Z1850 116),(R (R Z5796 u102 102) u106 106),(R u116 Z1850 116),(R u116 Z1850 116)⟩,⟨Z2753,Z6944,Z2753,Z2753⟩,⟨Z3688,(R (R Z7777 u44 44) u108 108),Z3688,Z3688⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3761,Z7829,(R u65 Z22 65)⟩,⟨Z972,(R (R Z4912 u76 76) u102 102),Z972,Z972⟩,⟨(R Z1920 u102 102),(R Z5817 u106 106),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u127 (R u87 Z2852 87) 127),Z6997,(R u127 (R u87 Z2852 87) 127),(R u127 (R u87 Z2852 87) 127)⟩⟩,⟨⟨(R u65 Z225 65),Z4166,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u32 (R u24 Z1197 24) 32),(R Z5085 u120 120),(R u32 (R u24 Z1197 24) 32),(R u32 (R u24 Z1197 24) 32)⟩,⟨(R (R Z2078 u72 72) u102 102),Z6136,(R (R Z2078 u72 72) u102 102),(R (R Z2078 u72 72) u102 102)⟩,⟨(R u63 Z3127 63),Z7169,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R (R Z510 u90 90) u106 106),(R Z4656 u106 106),(R (R Z510 u90 90) u106 106),(R (R Z510 u90 90) u106 106)⟩,⟨(R u32 Z1399 32),(R Z5349 u120 120),(R u32 Z1399 32),(R u32 Z1399 32)⟩,⟨Z2349,(R (R Z6551 u44 44) u108 108),Z2349,Z2349⟩,⟨(R u127 Z3260 127),(R (R Z7429 u44 44) u108 108),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨Z720,(R Z4798 u72 72),Z720,Z720⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5628,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2534 113),Z6816,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3547,(R (R Z7681 u44 44) u108 108),Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3860,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u87 Z1051 87),(R Z4950 u76 76),(R u87 Z1051 87),(R u87 Z1051 87)⟩,⟨Z1938,(R Z5836 u120 120),Z1938,Z1938⟩,⟨(R u113 Z2958 113),(R Z7037 u82 82),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨Z273,(R Z4304 u120 120),Z273,Z273⟩,⟨(R Z1286 u90 90),(R Z5154 u120 120),(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨Z2128,(R Z6211 u82 82),Z2128,Z2128⟩,⟨Z3195,(R Z7225 u82 82),Z3195,Z3195⟩⟩,⟨⟨(R Z590 u44 44),Z4720,(R Z590 u44 44),(R Z590 u44 44)⟩,⟨(R (R (R Z1441 u76 76) u90 90) u96 96),Z5408,(R (R (R Z1441 u76 76) u90 90) u96 96),(R (R (R Z1441 u76 76) u90 90) u96 96)⟩,⟨Z2365,Z6628,Z2365,Z2365⟩,⟨Z3317,Z7574,Z3317,Z3317⟩⟩,⟨⟨(R u79 Z744 79),(R (R Z4835 u72 72) u120 120),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R (R Z1760 u102 102) u106 106),(R Z5706 u120 120),(R (R Z1760 u102 102) u106 106),(R (R Z1760 u102 102) u106 106)⟩,⟨(R u116 (R u113 Z2624 113) 116),(R (R Z6858 u44 44) u108 108),(R u116 (R u113 Z2624 113) 116),(R u116 (R u113 Z2624 113) 116)⟩,⟨Z3614,(R (R Z7713 u44 44) u108 108),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z3978 u72 72),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1086,(R (R Z5014 u76 76) u106 106),Z1086,Z1086⟩,⟨Z2010,(R Z5860 u120 120),Z2010,Z2010⟩,⟨(R (R (R Z3017 u90 90) u106 106) u114 114),Z7105,(R (R (R Z3017 u90 90) u106 106) u114 114),(R (R (R Z3017 u90 90) u106 106) u114 114)⟩⟩,⟨⟨(R u24 Z356 24),Z4476,(R u24 Z356 24),(R u24 Z356 24)⟩,⟨Z1304,Z5178,Z1304,Z1304⟩,⟨(R Z2162 u44 44),Z6320,(R Z2162 u44 44),(R Z2162 u44 44)⟩,⟨Z3217,(R Z7249 u82 82),Z3217,Z3217⟩⟩,⟨⟨Z676,(R Z4751 u72 72),Z676,Z676⟩,⟨Z1481,(R (R Z5542 u90 90) u102 102),Z1481,Z1481⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6713,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3395,(R (R Z7626 u44 44) u108 108),Z3395,Z3395⟩⟩,⟨⟨(R u32 (R u15 Z766 15) 32),(R (R Z4870 u72 72) u102 102),(R u32 (R u15 Z766 15) 32),(R u32 (R u15 Z766 15) 32)⟩,⟨Z1813,(R Z5780 u120 120),Z1813,Z1813⟩,⟨(R u49 Z2707 49),(R Z6902 u82 82),(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3649,Z7753,Z3649,Z3649⟩⟩⟩,⟨⟨⟨Z164,(R Z4034 u72 72),Z164,Z164⟩,⟨(R (R Z1124 u82 82) u88 88),(R (R (R Z5039 u76 76) u106 106) u120 120),(R (R Z1124 u82 82) u88 88),(R (R Z1124 u82 82) u88 88)⟩,⟨Z2037,Z6055,Z2037,Z2037⟩,⟨Z3068,(R (R Z7132 u44 44) u108 108),Z3068,Z3068⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z4596 u102 102) u106 106),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R Z1366 u31 31),(R Z5289 u120 120),(R Z1366 u31 31),(R Z1366 u31 31)⟩,⟨Z2318,Z6452,Z2318,Z2318⟩,⟨(R u63 Z3235 63),(R (R (R Z7278 u44 44) u82 82) u108 108),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨Z704,(R (R Z4777 u72 72) u106 106),Z704,Z704⟩,⟨(R u32 Z1512 32),(R (R Z5568 u90 90) u106 106),(R u32 Z1512 32),(R u32 Z1512 32)⟩,⟨Z2496,(R Z6751 u82 82),Z2496,Z2496⟩,⟨Z3467,(R (R Z7655 u44 44) u108 108),Z3467,Z3467⟩⟩,⟨⟨Z888,(R (R Z4888 u72 72) u106 106),Z888,Z888⟩,⟨(R u116 Z1863 116),(R (R Z5800 u102 102) u106 106),(R u116 Z1863 116),(R u116 Z1863 116)⟩,⟨Z2769,Z6972,Z2769,Z2769⟩,⟨Z3710,(R (R Z7789 u44 44) u108 108),Z3710,Z3710⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3765,(R (R Z7836 u44 44) u108 108),(R u65 Z26 65)⟩,⟨Z978,(R (R Z4918 u76 76) u120 120),Z978,Z978⟩,⟨Z1926,Z5823,Z1926,Z1926⟩,⟨(R u49 Z2920 49),(R (R Z7011 u44 44) u108 108),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u65 Z233 65),(R Z4200 u90 90),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u32 (R u24 Z1202 24) 32),(R (R Z5108 u90 90) u106 106),(R u32 (R u24 Z1202 24) 32),(R u32 (R u24 Z1202 24) 32)⟩,⟨(R (R (R Z2082 u72 72) u102 102) u120 120),Z6148,(R (R (R Z2082 u72 72) u102 102) u120 120),(R (R (R Z2082 u72 72) u102 102) u120 120)⟩,⟨(R u127 Z3152 127),(R Z7190 u82 82),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u15 Z519 15),(R Z4668 u106 106),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1403,Z5378,Z1403,Z1403⟩,⟨Z2353,Z6580,Z2353,Z2353⟩,⟨(R u63 Z3266 63),(R (R Z7448 u44 44) u108 108),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u15 Z726 15),(R (R (R Z4817 u72 72) u90 90) u102 102),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5669 u120 120),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2538 113),Z6822,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3566,Z7688,Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3866,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u87 Z1063 87),(R (R Z4971 u76 76) u90 90),(R u87 Z1063 87),(R u87 Z1063 87)⟩,⟨Z1942,(R Z5843 u106 106),Z1942,Z1942⟩,⟨Z2978,(R Z7043 u82 82),Z2978,Z2978⟩⟩,⟨⟨(R (R Z295 u72 72) u102 102),(R Z4392 u90 90),(R (R Z295 u72 72) u102 102),(R (R Z295 u72 72) u102 102)⟩,⟨Z1292,(R Z5161 u102 102),Z1292,Z1292⟩,⟨(R Z2134 u106 106),(R Z6219 u82 82),(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨Z3201,(R Z7230 u82 82),Z3201,Z3201⟩⟩,⟨⟨(R u15 Z622 15),(R (R Z4734 u72 72) u76 76),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R (R (R Z1446 u76 76) u90 90) u96 96),(R Z5415 u120 120),(R (R (R Z1446 u76 76) u90 90) u96 96),(R (R (R Z1446 u76 76) u90 90) u96 96)⟩,⟨Z2369,(R (R Z6655 u44 44) u108 108),Z2369,Z2369⟩,⟨Z3324,(R (R Z7583 u44 44) u108 108),Z3324,Z3324⟩⟩,⟨⟨(R u79 Z750 79),(R Z4848 u72 72),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1770,(R (R Z5758 u102 102) u120 120),Z1770,Z1770⟩,⟨(R u113 Z2635 113),(R (R Z6869 u44 44) u108 108),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3619,(R (R Z7718 u44 44) u108 108),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z3994 u72 72) u90 90),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u24 Z1090 24),(R (R (R Z5022 u76 76) u102 102) u106 106),(R u24 Z1090 24),(R u24 Z1090 24)⟩,⟨Z2024,(R Z5869 u120 120),Z2024,Z2024⟩,⟨(R u63 Z3024 63),Z7110,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u24 Z369 24),(R Z4502 u120 120),(R u24 Z369 24),(R u24 Z369 24)⟩,⟨Z1308,(R Z5222 u90 90),Z1308,Z1308⟩,⟨Z2229,(R (R Z6331 u44 44) u108 108),Z2229,Z2229⟩,⟨Z3221,(R Z7256 u82 82),Z3221,Z3221⟩⟩,⟨⟨Z688,(R (R Z4759 u72 72) u102 102),Z688,Z688⟩,⟨(R Z1496 u95 95),(R (R Z5548 u90 90) u120 120),(R Z1496 u95 95),(R Z1496 u95 95)⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6720,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨Z3432,(R (R Z7638 u44 44) u108 108),Z3432,Z3432⟩⟩,⟨⟨(R (R (R Z810 u72 72) u76 76) u96 96),(R (R Z4874 u72 72) u102 102),(R (R (R Z810 u72 72) u76 76) u96 96),(R (R (R Z810 u72 72) u76 76) u96 96)⟩,⟨Z1818,(R Z5787 u120 120),Z1818,Z1818⟩,⟨(R u113 Z2732 113),(R Z6909 u82 82),(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3665,(R (R Z7759 u44 44) u108 108),Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R (R Z188 u72 72) u76 76),(R Z4046 u72 72),(R (R Z188 u72 72) u76 76),(R (R Z188 u72 72) u76 76)⟩,⟨(R (R Z1128 u82 82) u88 88),(R (R Z5051 u76 76) u120 120),(R (R Z1128 u82 82) u88 88),(R (R Z1128 u82 82) u88 88)⟩,⟨Z2041,Z6080,Z2041,Z2041⟩,⟨(R (R Z3095 u44 44) u52 52),(R (R Z7140 u44 44) u108 108),(R (R Z3095 u44 44) u52 52),(R (R Z3095 u44 44) u52 52)⟩⟩,⟨⟨Z455,(R Z4604 u102 102),Z455,Z455⟩,⟨Z1381,(R Z5307 u120 120),Z1381,Z1381⟩,⟨Z2328,(R (R Z6476 u44 44) u108 108),Z2328,Z2328⟩,⟨(R u63 Z3241 63),(R (R (R Z7286 u44 44) u82 82) u108 108),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨Z708,(R Z4782 u72 72),Z708,Z708⟩,⟨Z1519,(R Z5573 u90 90),Z1519,Z1519⟩,⟨Z2504,(R Z6755 u82 82),Z2504,Z2504⟩,⟨Z3493,Z7663,Z3493,Z3493⟩⟩,⟨⟨Z926,(R Z4892 u72 72),Z926,Z926⟩,⟨Z1885,(R (R Z5804 u102 102) u120 120),Z1885,Z1885⟩,⟨Z2788,(R (R Z6977 u44 44) u108 108),Z2788,Z2788⟩,⟨Z3722,Z7801,Z3722,Z3722⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3739,Z7813,(R u1 Z4 1)⟩,⟨(R u87 Z949 87),(R (R Z4901 u72 72) u120 120),(R u87 Z949 87),(R u87 Z949 87)⟩,⟨Z1896,(R Z5810 u102 102),Z1896,Z1896⟩,⟨(R (R (R Z2805 u102 102) u114 114) u120 120),Z6984,(R (R (R Z2805 u102 102) u114 114) u120 120),(R (R (R Z2805 u102 102) u114 114) u120 120)⟩⟩,⟨⟨Z194,(R (R Z4112 u76 76) u120 120),Z194,Z194⟩,⟨(R (R (R u87 Z1176 87) u88 88) u95 95),Z5061,(R (R (R u87 Z1176 87) u88 88) u95 95),(R (R (R u87 Z1176 87) u88 88) u95 95)⟩,⟨Z2046,Z6096,Z2046,Z2046⟩,⟨(R u116 Z3106 116),Z7157,(R u116 Z3106 116),(R u116 Z3106 116)⟩⟩,⟨⟨Z478,Z4626,Z478,Z478⟩,⟨(R Z1390 u95 95),(R Z5332 u90 90),(R Z1390 u95 95),(R Z1390 u95 95)⟩,⟨Z2340,(R (R Z6516 u44 44) u108 108),Z2340,Z2340⟩,⟨(R u127 Z3250 127),Z7346,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨Z713,(R (R Z4790 u72 72) u102 102),Z713,Z713⟩,⟨(R (R Z1547 u90 90) u96 96),(R (R Z5585 u90 90) u120 120),(R (R Z1547 u90 90) u96 96),(R (R Z1547 u90 90) u96 96)⟩,⟨(R u49 Z2514 49),Z6772,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3505,Z7669,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3829,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u116 Z1005 116),(R (R Z4934 u76 76) u120 120),(R u116 Z1005 116),(R u116 Z1005 116)⟩,⟨Z1931,(R Z5829 u120 120),Z1931,Z1931⟩,⟨(R u113 Z2943 113),Z7020,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨Z251,Z4276,Z251,Z251⟩,⟨Z1260,(R Z5129 u102 102),Z1260,Z1260⟩,⟨Z2105,(R Z6176 u82 82),Z2105,Z2105⟩,⟨(R u127 Z3164 127),(R (R (R Z7197 u44 44) u82 82) u108 108),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u79 Z556 79),(R Z4684 u120 120),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1408,(R (R Z5387 u102 102) u120 120),Z1408,Z1408⟩,⟨Z2358,Z6607,Z2358,Z2358⟩,⟨(R u63 (R u32 Z3271 32) 63),(R (R Z7481 u44 44) u108 108),(R u63 (R u32 Z3271 32) 63),(R u63 (R u32 Z3271 32) 63)⟩⟩,⟨⟨(R u15 Z732 15),(R (R Z4822 u72 72) u90 90),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1723,(R Z5678 u102 102),Z1723,Z1723⟩,⟨(R u49 Z2549 49),Z6830,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3579,Z7696,Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3878,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u24 Z1079 24),(R (R Z4978 u76 76) u90 90),(R u24 Z1079 24),(R u24 Z1079 24)⟩,⟨Z2001,Z5853,Z2001,Z2001⟩,⟨Z2989,Z7058,Z2989,Z2989⟩⟩,⟨⟨Z300,(R Z4420 u90 90),Z300,Z300⟩,⟨Z1297,Z5167,Z1297,Z1297⟩,⟨Z2144,Z6264,Z2144,Z2144⟩,⟨Z3210,(R Z7237 u82 82),Z3210,Z3210⟩⟩,⟨⟨(R u79 Z648 79),(R (R (R Z4742 u72 72) u76 76) u102 102),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R Z1468 u31 31),(R Z5519 u90 90),(R Z1468 u31 31),(R Z1468 u31 31)⟩,⟨(R (R Z2395 u102 102) u106 106),(R (R Z6675 u44 44) u108 108),(R (R Z2395 u102 102) u106 106),(R (R Z2395 u102 102) u106 106)⟩,⟨Z3352,(R (R Z7600 u44 44) u108 108),Z3352,Z3352⟩⟩,⟨⟨(R u15 Z759 15),(R Z4863 u72 72),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z1791,Z5767,Z1791,Z1791⟩,⟨(R u116 Z2693 116),(R Z6884 u82 82),(R u116 Z2693 116),(R u116 Z2693 116)⟩,⟨Z3637,Z7741,Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z4014 u72 72) u102 102),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1095,(R (R Z5027 u76 76) u102 102),Z1095,Z1095⟩,⟨Z2030,(R (R Z6011 u44 44) u108 108),Z2030,Z2030⟩,⟨(R u127 Z3050 127),Z7116,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u1 Z415 1),Z4572,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1341,(R Z5244 u120 120),Z1341,Z1341⟩,⟨(R Z2238 u108 108),Z6420,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3226,(R Z7266 u82 82),Z3226,Z3226⟩⟩,⟨⟨Z693,(R Z4767 u72 72),Z693,Z693⟩,⟨(R u32 Z1502 32),(R (R (R Z5556 u90 90) u102 102) u120 120),(R u32 Z1502 32),(R u32 Z1502 32)⟩,⟨(R Z2475 u44 44),Z6732,(R Z2475 u44 44),(R Z2475 u44 44)⟩,⟨Z3454,Z7645,Z3454,Z3454⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R Z4879 u72 72),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R (R Z1839 u44 44) u52 52),(R (R Z5793 u102 102) u120 120),(R (R Z1839 u44 44) u52 52),(R (R Z1839 u44 44) u52 52)⟩,⟨(R u113 Z2744 113),Z6935,(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3683,Z7768,Z3683,Z3683⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3758,(R (R Z7825 u44 44) u108 108),(R u65 Z19 65)⟩,⟨Z967,(R Z4905 u76 76),Z967,Z967⟩,⟨Z1917,(R (R Z5814 u102 102) u120 120),Z1917,Z1917⟩,⟨(R u127 (R u87 Z2847 87) 127),Z6993,(R u127 (R u87 Z2847 87) 127),(R u127 (R u87 Z2847 87) 127)⟩⟩,⟨⟨(R u1 Z206 1),Z4158,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R (R u87 Z1181 87) u95 95),(R Z5079 u102 102),(R (R u87 Z1181 87) u95 95),(R (R u87 Z1181 87) u95 95)⟩,⟨Z2050,Z6123,Z2050,Z2050⟩,⟨(R u116 Z3115 116),(R (R Z7163 u44 44) u108 108),(R u116 Z3115 116),(R u116 Z3115 116)⟩⟩,⟨⟨(R (R Z507 u76 76) u106 106),(R Z4640 u120 120),(R (R Z507 u76 76) u106 106),(R (R Z507 u76 76) u106 106)⟩,⟨(R u32 Z1395 32),(R (R Z5337 u90 90) u120 120),(R u32 Z1395 32),(R u32 Z1395 32)⟩,⟨Z2345,Z6543,Z2345,Z2345⟩,⟨(R u127 Z3255 127),Z7371,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨Z717,(R Z4795 u72 72),Z717,Z717⟩,⟨(R u32 (R u24 Z1617 24) 32),(R Z5621 u102 102),(R u32 (R u24 Z1617 24) 32),(R u32 (R u24 Z1617 24) 32)⟩,⟨(R u113 Z2531 113),Z6806,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3521,Z7677,Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3848,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1023,(R Z4944 u76 76),Z1023,Z1023⟩,⟨Z1935,Z5833,Z1935,Z1935⟩,⟨(R u113 Z2953 113),(R (R Z7030 u44 44) u108 108),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨Z270,Z4294,Z270,Z270⟩,⟨(R Z1282 u90 90),Z5137,(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2121,(R Z6203 u82 82),Z2121,Z2121⟩,⟨Z3186,(R Z7217 u82 82),Z3186,Z3186⟩⟩,⟨⟨Z586,Z4708,Z586,Z586⟩,⟨(R u32 Z1413 32),(R (R Z5400 u106 106) u120 120),(R u32 Z1413 32),(R u32 Z1413 32)⟩,⟨Z2362,Z6615,Z2362,Z2362⟩,⟨(R u127 Z3291 127),Z7570,(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R (R u15 Z741 15) u31 31),(R Z4828 u72 72),(R (R u15 Z741 15) u31 31),(R (R u15 Z741 15) u31 31)⟩,⟨Z1736,(R Z5691 u106 106),Z1736,Z1736⟩,⟨(R u116 (R u113 Z2621 113) 116),(R (R Z6843 u44 44) u108 108),(R u116 (R u113 Z2621 113) 116),(R u116 (R u113 Z2621 113) 116)⟩,⟨Z3595,Z7705,Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R Z87 u82 82),Z3883,(R Z87 u82 82),(R Z87 u82 82)⟩,⟨Z1083,(R Z4989 u76 76),Z1083,Z1083⟩,⟨Z2006,(R Z5857 u120 120),Z2006,Z2006⟩,⟨(R (R Z3013 u90 90) u114 114),Z7097,(R (R Z3013 u90 90) u114 114),(R (R Z3013 u90 90) u114 114)⟩⟩,⟨⟨(R u87 (R u79 Z343 79) 87),(R Z4442 u106 106),(R u87 (R u79 Z343 79) 87),(R u87 (R u79 Z343 79) 87)⟩,⟨Z1301,(R Z5174 u106 106),Z1301,Z1301⟩,⟨Z2154,(R (R Z6276 u44 44) u108 108),Z2154,Z2154⟩,⟨Z3214,(R Z7246 u82 82),Z3214,Z3214⟩⟩,⟨⟨(R u79 Z659 79),(R (R (R Z4748 u72 72) u76 76) u120 120),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R Z1473 u31 31),(R Z5528 u90 90),(R Z1473 u31 31),(R Z1473 u31 31)⟩,⟨(R (R Z2399 u102 102) u106 106),(R (R Z6687 u44 44) u108 108),(R (R Z2399 u102 102) u106 106),(R (R Z2399 u102 102) u106 106)⟩,⟨Z3375,Z7617,Z3375,Z3375⟩⟩,⟨⟨(R u15 Z763 15),(R Z4867 u72 72),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z1800,Z5775,Z1800,Z1800⟩,⟨(R (R u116 (R Z2699 u114 114) 116) u120 120),Z6894,(R (R u116 (R Z2699 u114 114) 116) u120 120),(R (R u116 (R Z2699 u114 114) 116) u120 120)⟩,⟨Z3644,(R (R Z7749 u44 44) u108 108),Z3644,Z3644⟩⟩⟩,⟨⟨⟨Z158,(R (R Z4024 u72 72) u106 106),Z158,Z158⟩,⟨Z1112,(R Z5032 u76 76),Z1112,Z1112⟩,⟨Z2034,(R Z6035 u82 82),Z2034,Z2034⟩,⟨(R u127 Z3061 127),Z7127,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u65 Z440 65),Z4588,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R Z1362 u31 31),(R Z5281 u102 102),(R Z1362 u31 31),(R Z1362 u31 31)⟩,⟨Z2300,Z6444,Z2300,Z2300⟩,⟨(R u63 Z3232 63),(R Z7274 u82 82),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨Z697,(R Z4774 u72 72),Z697,Z697⟩,⟨Z1507,(R (R Z5563 u90 90) u120 120),Z1507,Z1507⟩,⟨(R Z2479 u44 44),(R (R Z6743 u44 44) u108 108),(R Z2479 u44 44),(R Z2479 u44 44)⟩,⟨Z3462,Z7650,Z3462,Z3462⟩⟩,⟨⟨Z885,(R (R Z4883 u72 72) u106 106),Z885,Z885⟩,⟨(R u116 Z1854 116),(R (R Z5797 u102 102) u106 106),(R u116 Z1854 116),(R u116 Z1854 116)⟩,⟨Z2765,Z6959,Z2765,Z2765⟩,⟨Z3697,Z7781,Z3697,Z3697⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3762,Z7832,(R u65 Z23 65)⟩,⟨Z973,(R (R Z4914 u76 76) u106 106),Z973,Z973⟩,⟨(R Z1922 u102 102),(R Z5818 u106 106),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u24 Z2875 24),Z6999,(R u24 Z2875 24),(R u24 Z2875 24)⟩⟩,⟨⟨(R u65 Z226 65),Z4173,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u32 (R u24 Z1199 24) 32),(R Z5103 u90 90),(R u32 (R u24 Z1199 24) 32),(R u32 (R u24 Z1199 24) 32)⟩,⟨(R (R (R Z2079 u72 72) u102 102) u120 120),Z6139,(R (R (R Z2079 u72 72) u102 102) u120 120),(R (R (R Z2079 u72 72) u102 102) u120 120)⟩,⟨(R u63 Z3128 63),Z7172,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R (R (R Z511 u76 76) u90 90) u106 106),(R Z4658 u106 106),(R (R (R Z511 u76 76) u90 90) u106 106),(R (R (R Z511 u76 76) u90 90) u106 106)⟩,⟨(R u32 Z1400 32),Z5350,(R u32 Z1400 32),(R u32 Z1400 32)⟩,⟨Z2350,(R (R Z6552 u44 44) u108 108),Z2350,Z2350⟩,⟨(R u127 (R Z3263 u95 95) 127),Z7437,(R u127 (R Z3263 u95 95) 127),(R u127 (R Z3263 u95 95) 127)⟩⟩,⟨⟨Z721,(R (R Z4813 u72 72) u90 90),Z721,Z721⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5635 u106 106) u120 120),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2535 113),Z6817,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3553,Z7683,Z3553,Z3553⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3861,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u87 Z1052 87),(R (R Z4966 u76 76) u90 90),(R u87 Z1052 87),(R u87 Z1052 87)⟩,⟨Z1939,(R Z5838 u106 106),Z1939,Z1939⟩,⟨Z2961,(R Z7040 u82 82),Z2961,Z2961⟩⟩,⟨⟨Z281,(R Z4372 u90 90),Z281,Z281⟩,⟨Z1289,(R Z5157 u102 102),Z1289,Z1289⟩,⟨(R Z2130 u106 106),(R Z6212 u82 82),(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨Z3198,(R Z7226 u82 82),Z3198,Z3198⟩⟩,⟨⟨(R Z591 u44 44),(R Z4724 u120 120),(R Z591 u44 44),(R Z591 u44 44)⟩,⟨(R (R (R Z1443 u76 76) u90 90) u96 96),(R Z5409 u120 120),(R (R (R Z1443 u76 76) u90 90) u96 96),(R (R (R Z1443 u76 76) u90 90) u96 96)⟩,⟨Z2366,Z6631,Z2366,Z2366⟩,⟨Z3318,Z7576,Z3318,Z3318⟩⟩,⟨⟨(R u79 Z746 79),(R Z4839 u72 72),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R (R Z1761 u102 102) u114 114),(R Z5753 u102 102),(R (R Z1761 u102 102) u114 114),(R (R Z1761 u102 102) u114 114)⟩,⟨(R u113 Z2632 113),(R (R Z6864 u44 44) u108 108),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3615,Z7714,Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z3984 u72 72),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u24 Z1087 24),(R Z5017 u76 76),(R u24 Z1087 24),(R u24 Z1087 24)⟩,⟨Z2015,(R Z5861 u120 120),Z2015,Z2015⟩,⟨Z3018,Z7106,Z3018,Z3018⟩⟩,⟨⟨(R u24 Z359 24),(R Z4478 u102 102),(R u24 Z359 24),(R u24 Z359 24)⟩,⟨Z1305,Z5179,Z1305,Z1305⟩,⟨Z2189,Z6323,Z2189,Z2189⟩,⟨Z3218,(R Z7250 u82 82),Z3218,Z3218⟩⟩,⟨⟨Z677,(R Z4752 u72 72),Z677,Z677⟩,⟨Z1491,(R Z5543 u90 90),Z1491,Z1491⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z6714 u82 82),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3417,Z7632,Z3417,Z3417⟩⟩,⟨⟨(R u15 Z767 15),(R (R Z4871 u72 72) u102 102),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z1814,(R Z5783 u120 120),Z1814,Z1814⟩,⟨(R u49 Z2719 49),(R Z6905 u82 82),(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3651,(R (R Z7754 u44 44) u108 108),Z3651,Z3651⟩⟩⟩,⟨⟨⟨Z167,(R Z4036 u72 72),Z167,Z167⟩,⟨(R (R Z1125 u82 82) u88 88),(R (R Z5040 u76 76) u106 106),(R (R Z1125 u82 82) u88 88),(R (R Z1125 u82 82) u88 88)⟩,⟨Z2038,Z6063,Z2038,Z2038⟩,⟨Z3071,Z7133,Z3071,Z3071⟩⟩,⟨⟨(R u65 Z449 65),(R Z4598 u102 102),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1369,(R (R Z5295 u106 106) u120 120),Z1369,Z1369⟩,⟨Z2319,Z6455,Z2319,Z2319⟩,⟨(R u63 Z3237 63),(R Z7281 u82 82),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨Z705,(R Z4778 u72 72),Z705,Z705⟩,⟨(R u32 Z1513 32),(R (R (R Z5569 u90 90) u106 106) u120 120),(R u32 Z1513 32),(R u32 Z1513 32)⟩,⟨(R Z2501 u108 108),(R Z6752 u82 82),(R Z2501 u108 108),(R Z2501 u108 108)⟩,⟨Z3488,Z7659,Z3488,Z3488⟩⟩,⟨⟨Z889,(R Z4889 u72 72),Z889,Z889⟩,⟨(R Z1866 u108 108),(R (R Z5801 u102 102) u106 106),(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨Z2773,Z6973,Z2773,Z2773⟩,⟨Z3713,(R (R Z7790 u44 44) u108 108),Z3713,Z3713⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3769,Z7839,(R u65 Z27 65)⟩,⟨(R u24 Z981 24),(R Z4919 u76 76),(R u24 Z981 24),(R u24 Z981 24)⟩,⟨Z1927,Z5824,Z1927,Z1927⟩,⟨(R u49 Z2921 49),Z7012,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u65 Z237 65),Z4216,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u24 (R Z1205 u23 23) 24),(R Z5109 u90 90),(R u24 (R Z1205 u23 23) 24),(R u24 (R Z1205 u23 23) 24)⟩,⟨Z2083,(R (R Z6151 u44 44) u108 108),Z2083,Z2083⟩,⟨(R u127 Z3153 127),(R Z7191 u82 82),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u15 Z531 15),(R Z4672 u106 106),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1404,(R Z5379 u120 120),Z1404,Z1404⟩,⟨Z2354,(R (R Z6583 u44 44) u108 108),Z2354,Z2354⟩,⟨(R u63 Z3267 63),(R (R Z7456 u44 44) u108 108),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u15 Z727 15),(R (R Z4818 u72 72) u90 90),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5672 u102 102),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R (R u113 Z2540 113) u114 114),(R (R Z6824 u44 44) u108 108),(R (R u113 Z2540 113) u114 114),(R (R u113 Z2540 113) u114 114)⟩,⟨Z3572,Z7689,Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3868,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1074,(R (R (R Z4972 u76 76) u90 90) u106 106),Z1074,Z1074⟩,⟨Z1943,(R (R Z5844 u106 106) u120 120),Z1943,Z1943⟩,⟨Z2981,(R Z7046 u82 82),Z2981,Z2981⟩⟩,⟨⟨(R (R Z296 u72 72) u102 102),(R (R Z4396 u90 90) u106 106),(R (R Z296 u72 72) u102 102),(R (R Z296 u72 72) u102 102)⟩,⟨Z1293,(R (R Z5162 u102 102) u120 120),Z1293,Z1293⟩,⟨Z2135,(R Z6228 u82 82),Z2135,Z2135⟩,⟨Z3202,(R Z7231 u82 82),Z3202,Z3202⟩⟩,⟨⟨(R u15 Z634 15),(R (R Z4735 u72 72) u76 76),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1447,(R Z5416 u120 120),Z1447,Z1447⟩,⟨Z2377,(R (R Z6656 u44 44) u108 108),Z2377,Z2377⟩,⟨Z3326,Z7587,Z3326,Z3326⟩⟩,⟨⟨(R u79 Z751 79),(R (R Z4859 u72 72) u102 102),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1783,(R Z5761 u106 106),Z1783,Z1783⟩,⟨(R u113 Z2636 113),(R (R Z6874 u44 44) u108 108),(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3620,(R (R Z7723 u44 44) u108 108),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z3996 u72 72) u90 90),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u24 Z1091 24),(R (R Z5023 u76 76) u102 102),(R u24 Z1091 24),(R u24 Z1091 24)⟩,⟨Z2025,(R Z5870 u120 120),Z2025,Z2025⟩,⟨(R u63 Z3025 63),Z7111,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u24 Z372 24),(R Z4554 u102 102),(R u24 Z372 24),(R u24 Z372 24)⟩,⟨Z1309,(R Z5223 u90 90),Z1309,Z1309⟩,⟨Z2230,Z6344,Z2230,Z2230⟩,⟨Z3222,(R Z7258 u82 82),Z3222,Z3222⟩⟩,⟨⟨Z689,(R Z4760 u72 72),Z689,Z689⟩,⟨(R Z1497 u95 95),(R (R Z5551 u90 90) u102 102),(R Z1497 u95 95),(R Z1497 u95 95)⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6721,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3434,Z7639,Z3434,Z3434⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R (R Z4875 u72 72) u102 102),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z1819,(R (R Z5789 u102 102) u106 106),Z1819,Z1819⟩,⟨(R u113 Z2733 113),(R Z6910 u82 82),(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3668,(R (R Z7761 u44 44) u108 108),Z3668,Z3668⟩⟩⟩,⟨⟨⟨(R (R Z189 u72 72) u76 76),(R Z4048 u72 72),(R (R Z189 u72 72) u76 76),(R (R Z189 u72 72) u76 76)⟩,⟨(R u87 Z1167 87),(R (R Z5054 u76 76) u120 120),(R u87 Z1167 87),(R u87 Z1167 87)⟩,⟨Z2042,(R (R Z6083 u44 44) u108 108),Z2042,Z2042⟩,⟨(R (R Z3096 u44 44) u52 52),(R (R Z7147 u44 44) u108 108),(R (R Z3096 u44 44) u52 52),(R (R Z3096 u44 44) u52 52)⟩⟩,⟨⟨Z459,(R Z4606 u102 102),Z459,Z459⟩,⟨Z1382,(R Z5310 u120 120),Z1382,Z1382⟩,⟨Z2329,Z6487,Z2329,Z2329⟩,⟨(R u63 Z3242 63),(R Z7288 u82 82),(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨Z709,(R Z4783 u72 72),Z709,Z709⟩,⟨Z1534,(R (R Z5574 u90 90) u120 120),Z1534,Z1534⟩,⟨(R Z2505 u108 108),(R Z6757 u82 82),(R Z2505 u108 108),(R Z2505 u108 108)⟩,⟨Z3495,Z7665,Z3495,Z3495⟩⟩,⟨⟨(R Z938 u23 23),(R Z4893 u72 72),(R Z938 u23 23),(R Z938 u23 23)⟩,⟨Z1886,(R Z5805 u102 102),Z1886,Z1886⟩,⟨(R (R (R Z2800 u102 102) u114 114) u120 120),Z6978,(R (R (R Z2800 u102 102) u114 114) u120 120),(R (R (R Z2800 u102 102) u114 114) u120 120)⟩,⟨Z3733,(R (R Z7803 u44 44) u108 108),Z3733,Z3733⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3741,Z7817,(R u1 Z5 1)⟩,⟨(R u87 Z950 87),(R (R Z4902 u72 72) u120 120),(R u87 Z950 87),(R u87 Z950 87)⟩,⟨Z1897,(R (R Z5811 u102 102) u120 120),Z1897,Z1897⟩,⟨Z2806,Z6985,Z2806,Z2806⟩⟩,⟨⟨(R u1 Z195 1),Z4152,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R (R (R u87 Z1177 87) u88 88) u95 95),(R Z5066 u106 106),(R (R (R u87 Z1177 87) u88 88) u95 95),(R (R (R u87 Z1177 87) u88 88) u95 95)⟩,⟨Z2047,(R Z6104 u82 82),Z2047,Z2047⟩,⟨(R u116 Z3108 116),(R (R Z7158 u44 44) u108 108),(R u116 Z3108 116),(R u116 Z3108 116)⟩⟩,⟨⟨Z483,Z4634,Z483,Z483⟩,⟨(R Z1392 u95 95),(R (R Z5333 u90 90) u106 106),(R Z1392 u95 95),(R Z1392 u95 95)⟩,⟨Z2342,Z6519,Z2342,Z2342⟩,⟨(R u127 Z3251 127),(R (R Z7357 u44 44) u108 108),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨Z714,(R Z4791 u72 72),Z714,Z714⟩,⟨(R (R Z1548 u90 90) u96 96),Z5613,(R (R Z1548 u90 90) u96 96),(R (R Z1548 u90 90) u96 96)⟩,⟨(R u49 Z2515 49),(R (R Z6774 u44 44) u108 108),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3506,Z7671,Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3830,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u116 Z1006 116),(R Z4935 u76 76),(R u116 Z1006 116),(R u116 Z1006 116)⟩,⟨Z1932,Z5830,Z1932,Z1932⟩,⟨(R u113 Z2946 113),(R (R Z7022 u44 44) u108 108),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨Z262,(R Z4278 u102 102),Z262,Z262⟩,⟨Z1274,(R Z5131 u106 106),Z1274,Z1274⟩,⟨Z2107,(R Z6184 u82 82),Z2107,Z2107⟩,⟨(R u127 Z3165 127),(R Z7200 u82 82),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u79 Z557 79),Z4696,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1410,Z5393,Z1410,Z1410⟩,⟨Z2359,Z6608,Z2359,Z2359⟩,⟨(R u63 Z3272 63),Z7567,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u15 Z734 15),(R (R (R Z4823 u72 72) u90 90) u120 120),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨Z1733,(R Z5679 u102 102),Z1733,Z1733⟩,⟨(R u49 Z2550 49),Z6832,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3589,Z7698,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3879,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u24 Z1080 24),(R (R Z4982 u76 76) u102 102),(R u24 Z1080 24),(R u24 Z1080 24)⟩,⟨Z2002,(R Z5854 u120 120),Z2002,Z2002⟩,⟨Z2990,(R (R Z7063 u44 44) u108 108),Z2990,Z2990⟩⟩,⟨⟨(R u15 Z309 15),Z4432,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1298,Z5168,Z1298,Z1298⟩,⟨Z2145,Z6271,Z2145,Z2145⟩,⟨Z3211,(R Z7238 u82 82),Z3211,Z3211⟩⟩,⟨⟨(R u79 Z656 79),(R (R (R Z4744 u72 72) u76 76) u106 106),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R Z1469 u31 31),(R Z5522 u90 90),(R Z1469 u31 31),(R Z1469 u31 31)⟩,⟨(R (R Z2396 u102 102) u106 106),(R (R Z6676 u44 44) u108 108),(R (R Z2396 u102 102) u106 106),(R (R Z2396 u102 102) u106 106)⟩,⟨Z3357,(R (R Z7607 u44 44) u108 108),Z3357,Z3357⟩⟩,⟨⟨(R u15 Z760 15),(R Z4864 u72 72),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1796,(R Z5770 u106 106),Z1796,Z1796⟩,⟨(R (R u116 (R Z2694 u114 114) 116) u120 120),Z6888,(R (R u116 (R Z2694 u114 114) 116) u120 120),(R (R u116 (R Z2694 u114 114) 116) u120 120)⟩,⟨Z3639,(R (R Z7743 u44 44) u108 108),Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z4016 u72 72) u102 102),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1096,(R (R Z5028 u76 76) u102 102),Z1096,Z1096⟩,⟨Z2031,(R (R Z6012 u44 44) u108 108),Z2031,Z2031⟩,⟨(R u127 Z3051 127),Z7117,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u1 Z426 1),Z4574,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1343,(R Z5255 u120 120),Z1343,Z1343⟩,⟨(R Z2240 u108 108),Z6424,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z3227,(R (R (R Z7267 u44 44) u82 82) u108 108),Z3227,Z3227⟩⟩,⟨⟨Z694,(R Z4768 u72 72),Z694,Z694⟩,⟨(R u32 Z1503 32),(R (R Z5558 u90 90) u102 102),(R u32 Z1503 32),(R u32 Z1503 32)⟩,⟨(R Z2476 u44 44),Z6735,(R Z2476 u44 44),(R Z2476 u44 44)⟩,⟨Z3456,Z7646,Z3456,Z3456⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R (R Z4880 u72 72) u120 120),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1845,(R Z5794 u102 102),Z1845,Z1845⟩,⟨(R u113 Z2745 113),Z6939,(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3684,Z7770,Z3684,Z3684⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3759,(R (R Z7826 u44 44) u108 108),(R u65 Z20 65)⟩,⟨Z970,(R (R Z4907 u76 76) u90 90),Z970,Z970⟩,⟨(R Z1918 u102 102),(R (R Z5815 u102 102) u120 120),(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R u127 Z2849 127),Z6994,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u1 Z213 1),(R Z4162 u106 106),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R u32 (R u24 Z1193 24) 32),(R Z5081 u106 106),(R u32 (R u24 Z1193 24) 32),(R u32 (R u24 Z1193 24) 32)⟩,⟨Z2061,Z6131,Z2061,Z2061⟩,⟨(R Z3120 u108 108),(R (R Z7165 u44 44) u108 108),(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨(R (R (R Z508 u76 76) u90 90) u106 106),Z4646,(R (R (R Z508 u76 76) u90 90) u106 106),(R (R (R Z508 u76 76) u90 90) u106 106)⟩,⟨Z1397,Z5344,Z1397,Z1397⟩,⟨Z2347,Z6544,Z2347,Z2347⟩,⟨(R u127 Z3257 127),(R (R Z7378 u44 44) u108 108),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z718,(R (R Z4796 u72 72) u120 120),Z718,Z718⟩,⟨(R u32 (R Z1629 u31 31) 32),(R (R Z5622 u102 102) u120 120),(R u32 (R Z1629 u31 31) 32),(R u32 (R Z1629 u31 31) 32)⟩,⟨(R u113 Z2532 113),Z6808,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3524,(R (R Z7678 u44 44) u108 108),Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3854,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z1046 u23 23),(R (R Z4945 u76 76) u106 106),(R Z1046 u23 23),(R Z1046 u23 23)⟩,⟨Z1936,Z5834,Z1936,Z1936⟩,⟨(R u113 Z2955 113),Z7032,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨Z271,Z4296,Z271,Z271⟩,⟨(R Z1283 u90 90),Z5149,(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨Z2122,(R Z6204 u82 82),Z2122,Z2122⟩,⟨Z3188,(R Z7220 u82 82),Z3188,Z3188⟩⟩,⟨⟨(R Z588 u44 44),(R Z4710 u120 120),(R Z588 u44 44),(R Z588 u44 44)⟩,⟨Z1414,Z5404,Z1414,Z1414⟩,⟨Z2363,Z6623,Z2363,Z2363⟩,⟨(R u127 Z3293 127),Z7571,(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨(R u79 Z742 79),(R (R Z4829 u72 72) u102 102),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1737,(R Z5692 u106 106),Z1737,Z1737⟩,⟨(R u116 (R u113 Z2622 113) 116),Z6847,(R u116 (R u113 Z2622 113) 116),(R u116 (R u113 Z2622 113) 116)⟩,⟨Z3596,(R (R Z7707 u44 44) u108 108),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3885,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1084,(R (R Z4995 u76 76) u106 106),Z1084,Z1084⟩,⟨Z2007,Z5858,Z2007,Z2007⟩,⟨(R (R (R Z3015 u90 90) u106 106) u114 114),Z7100,(R (R (R Z3015 u90 90) u106 106) u114 114),(R (R (R Z3015 u90 90) u106 106) u114 114)⟩⟩,⟨⟨(R u79 Z344 79),(R Z4458 u120 120),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1302,(R (R Z5175 u106 106) u120 120),Z1302,Z1302⟩,⟨Z2155,Z6300,Z2155,Z2155⟩,⟨Z3215,(R Z7247 u82 82),Z3215,Z3215⟩⟩,⟨⟨(R u79 Z660 79),(R (R Z4749 u72 72) u76 76),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1478,(R (R Z5529 u90 90) u120 120),Z1478,Z1478⟩,⟨(R (R Z2400 u102 102) u106 106),(R (R Z6688 u44 44) u108 108),(R (R Z2400 u102 102) u106 106),(R (R Z2400 u102 102) u106 106)⟩,⟨Z3378,(R (R Z7623 u44 44) u108 108),Z3378,Z3378⟩⟩,⟨⟨(R u32 (R u15 Z764 15) 32),(R (R Z4868 u72 72) u102 102),(R u32 (R u15 Z764 15) 32),(R u32 (R u15 Z764 15) 32)⟩,⟨Z1808,(R Z5776 u120 120),Z1808,Z1808⟩,⟨Z2700,(R (R Z6896 u44 44) u108 108),Z2700,Z2700⟩,⟨Z3645,Z7750,Z3645,Z3645⟩⟩⟩,⟨⟨⟨Z159,(R Z4030 u72 72),Z159,Z159⟩,⟨Z1122,(R (R Z5033 u76 76) u120 120),Z1122,Z1122⟩,⟨Z2035,Z6044,Z2035,Z2035⟩,⟨(R u127 Z3062 127),Z7129,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u65 Z441 65),(R Z4590 u102 102),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R Z1363 u31 31),(R (R Z5282 u102 102) u120 120),(R Z1363 u31 31),(R Z1363 u31 31)⟩,⟨Z2303,Z6448,Z2303,Z2303⟩,⟨(R u63 Z3233 63),(R Z7276 u82 82),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨Z702,(R (R Z4775 u72 72) u102 102),Z702,Z702⟩,⟨Z1510,(R (R Z5566 u90 90) u106 106),Z1510,Z1510⟩,⟨Z2494,Z6747,Z2494,Z2494⟩,⟨Z3463,Z7651,Z3463,Z3463⟩⟩,⟨⟨Z886,(R (R (R Z4886 u72 72) u106 106) u120 120),Z886,Z886⟩,⟨(R u116 Z1856 116),(R (R Z5798 u102 102) u106 106),(R u116 Z1856 116),(R u116 Z1856 116)⟩,⟨Z2767,(R (R Z6966 u44 44) u108 108),Z2767,Z2767⟩,⟨Z3699,(R (R Z7782 u44 44) u108 108),Z3699,Z3699⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3763,(R (R Z7833 u44 44) u108 108),(R u65 Z24 65)⟩,⟨(R u24 Z975 24),(R Z4915 u76 76),(R u24 Z975 24),(R u24 Z975 24)⟩,⟨Z1923,(R Z5819 u106 106),Z1923,Z1923⟩,⟨(R Z2880 u52 52),Z7009,(R Z2880 u52 52),(R Z2880 u52 52)⟩⟩,⟨⟨(R u65 Z227 65),(R Z4178 u120 120),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u32 (R u24 Z1200 24) 32),(R Z5105 u90 90),(R u32 (R u24 Z1200 24) 32),(R u32 (R u24 Z1200 24) 32)⟩,⟨(R (R (R Z2080 u72 72) u102 102) u120 120),Z6140,(R (R (R Z2080 u72 72) u102 102) u120 120),(R (R (R Z2080 u72 72) u102 102) u120 120)⟩,⟨(R u63 Z3140 63),(R Z7181 u82 82),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z512,(R (R Z4662 u106 106) u120 120),Z512,Z512⟩,⟨(R u32 Z1401 32),(R Z5373 u102 102),(R u32 Z1401 32),(R u32 Z1401 32)⟩,⟨Z2351,Z6555,Z2351,Z2351⟩,⟨Z3264,(R (R Z7439 u44 44) u108 108),Z3264,Z3264⟩⟩,⟨⟨Z722,(R (R Z4814 u72 72) u90 90),Z722,Z722⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5639,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2536 113),Z6819,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3560,Z7684,Z3560,Z3560⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3863,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u87 Z1053 87),(R (R Z4969 u76 76) u90 90),(R u87 Z1053 87),(R u87 Z1053 87)⟩,⟨Z1940,(R Z5839 u106 106),Z1940,Z1940⟩,⟨Z2965,(R Z7041 u82 82),Z2965,Z2965⟩⟩,⟨⟨Z290,(R Z4384 u90 90),Z290,Z290⟩,⟨Z1290,(R (R Z5158 u102 102) u106 106),Z1290,Z1290⟩,⟨(R Z2131 u106 106),(R (R (R Z6215 u44 44) u82 82) u108 108),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨Z3199,(R Z7227 u82 82),Z3199,Z3199⟩⟩,⟨⟨Z618,(R Z4726 u120 120),Z618,Z618⟩,⟨(R (R Z1444 u76 76) u90 90),(R Z5412 u120 120),(R (R Z1444 u76 76) u90 90),(R (R Z1444 u76 76) u90 90)⟩,⟨Z2367,(R (R Z6635 u44 44) u108 108),Z2367,Z2367⟩,⟨Z3320,Z7577,Z3320,Z3320⟩⟩,⟨⟨(R u79 Z747 79),(R (R Z4840 u72 72) u102 102),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R (R (R Z1763 u102 102) u106 106) u114 114),(R Z5756 u102 102),(R (R (R Z1763 u102 102) u106 106) u114 114),(R (R (R Z1763 u102 102) u106 106) u114 114)⟩,⟨(R u113 Z2633 113),Z6865,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3616,Z7716,Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z3986 u72 72),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u24 Z1088 24),(R (R Z5018 u76 76) u120 120),(R u24 Z1088 24),(R u24 Z1088 24)⟩,⟨Z2016,(R Z5863 u120 120),Z2016,Z2016⟩,⟨(R u63 Z3019 63),Z7107,(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨(R u24 Z365 24),Z4482,(R u24 Z365 24),(R u24 Z365 24)⟩,⟨Z1306,Z5183,Z1306,Z1306⟩,⟨(R Z2212 u44 44),Z6327,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3219,(R (R (R Z7252 u44 44) u82 82) u108 108),Z3219,Z3219⟩⟩,⟨⟨Z682,(R (R Z4754 u72 72) u90 90),Z682,Z682⟩,⟨(R Z1494 u95 95),(R (R Z5544 u90 90) u106 106),(R Z1494 u95 95),(R Z1494 u95 95)⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6718,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3418,Z7633,Z3418,Z3418⟩⟩,⟨⟨(R u32 (R u15 Z768 15) 32),(R (R Z4872 u72 72) u102 102),(R u32 (R u15 Z768 15) 32),(R u32 (R u15 Z768 15) 32)⟩,⟨Z1815,Z5785,Z1815,Z1815⟩,⟨(R u113 Z2727 113),(R Z6906 u82 82),(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3654,Z7755,Z3654,Z3654⟩⟩⟩,⟨⟨⟨Z177,(R (R Z4038 u72 72) u120 120),Z177,Z177⟩,⟨(R Z1126 u88 88),(R Z5042 u76 76),(R Z1126 u88 88),(R Z1126 u88 88)⟩,⟨Z2039,Z6071,Z2039,Z2039⟩,⟨(R Z3093 u52 52),Z7135,(R Z3093 u52 52),(R Z3093 u52 52)⟩⟩,⟨⟨(R u65 Z450 65),(R Z4600 u102 102),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1371,(R Z5300 u120 120),Z1371,Z1371⟩,⟨Z2326,Z6463,Z2326,Z2326⟩,⟨(R u63 Z3238 63),(R (R (R Z7283 u44 44) u82 82) u108 108),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨Z706,(R Z4780 u72 72),Z706,Z706⟩,⟨(R u32 Z1515 32),(R (R Z5571 u90 90) u106 106),(R u32 Z1515 32),(R u32 Z1515 32)⟩,⟨(R Z2502 u108 108),(R Z6753 u82 82),(R Z2502 u108 108),(R Z2502 u108 108)⟩,⟨Z3489,Z7660,Z3489,Z3489⟩⟩,⟨⟨Z917,(R Z4890 u72 72),Z917,Z917⟩,⟨Z1871,(R Z5802 u102 102),Z1871,Z1871⟩,⟨Z2776,Z6974,Z2776,Z2776⟩,⟨Z3716,(R (R Z7798 u44 44) u108 108),Z3716,Z3716⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3773,(R (R Z7844 u44 44) u108 108),(R u65 Z28 65)⟩,⟨(R u24 Z982 24),(R (R Z4923 u76 76) u90 90),(R u24 Z982 24),(R u24 Z982 24)⟩,⟨Z1928,(R Z5825 u120 120),Z1928,Z1928⟩,⟨(R u49 Z2930 49),Z7014,(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R u65 Z238 65),(R Z4220 u102 102),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1235,(R Z5111 u90 90),Z1235,Z1235⟩,⟨Z2084,(R (R Z6152 u44 44) u108 108),Z2084,Z2084⟩,⟨(R u127 Z3154 127),(R Z7192 u82 82),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u79 Z550 79),Z4678,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u32 Z1405 32),(R (R Z5383 u102 102) u106 106),(R u32 Z1405 32),(R u32 Z1405 32)⟩,⟨Z2355,(R (R Z6584 u44 44) u108 108),Z2355,Z2355⟩,⟨(R u63 (R u32 Z3268 32) 63),Z7462,(R u63 (R u32 Z3268 32) 63),(R u63 (R u32 Z3268 32) 63)⟩⟩,⟨⟨(R u15 Z728 15),(R (R (R Z4819 u72 72) u90 90) u106 106),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5673 u102 102) u106 106),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2546 49),Z6827,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3574,Z7690,Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3873,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1076,(R (R Z4974 u76 76) u90 90),Z1076,Z1076⟩,⟨Z1944,(R (R Z5847 u106 106) u120 120),Z1944,Z1944⟩,⟨Z2982,(R (R (R Z7048 u44 44) u82 82) u108 108),Z2982,Z2982⟩⟩,⟨⟨(R (R Z297 u72 72) u102 102),(R Z4404 u90 90),(R (R Z297 u72 72) u102 102),(R (R Z297 u72 72) u102 102)⟩,⟨Z1294,(R Z5163 u102 102),Z1294,Z1294⟩,⟨Z2141,(R Z6232 u82 82),Z2141,Z2141⟩,⟨Z3203,(R (R (R Z7233 u44 44) u82 82) u108 108),Z3203,Z3203⟩⟩,⟨⟨(R u79 Z645 79),(R (R (R Z4737 u72 72) u76 76) u90 90),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1452,(R (R Z5512 u90 90) u102 102),Z1452,Z1452⟩,⟨Z2378,Z6667,Z2378,Z2378⟩,⟨Z3327,(R (R Z7592 u44 44) u108 108),Z3327,Z3327⟩⟩,⟨⟨(R u79 Z753 79),(R Z4860 u72 72),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1787,Z5762,Z1787,Z1787⟩,⟨(R u116 Z2681 116),(R (R Z6876 u44 44) u108 108),(R u116 Z2681 116),(R u116 Z2681 116)⟩,⟨Z3632,(R (R Z7725 u44 44) u108 108),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z3998 u72 72),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u24 Z1092 24),(R (R Z5024 u76 76) u102 102),(R u24 Z1092 24),(R u24 Z1092 24)⟩,⟨Z2027,(R Z5872 u120 120),Z2027,Z2027⟩,⟨(R u63 Z3037 63),Z7112,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨Z375,(R Z4556 u102 102),Z375,Z375⟩,⟨Z1310,(R Z5225 u90 90),Z1310,Z1310⟩,⟨Z2235,Z6404,Z2235,Z2235⟩,⟨Z3223,(R (R (R Z7260 u44 44) u82 82) u108 108),Z3223,Z3223⟩⟩,⟨⟨Z690,(R (R Z4761 u72 72) u106 106),Z690,Z690⟩,⟨(R Z1499 u95 95),(R (R (R Z5552 u90 90) u102 102) u106 106),(R Z1499 u95 95),(R Z1499 u95 95)⟩,⟨(R u127 (R u79 Z2446 79) 127),(R (R Z6726 u44 44) u108 108),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3437,Z7642,Z3437,Z3437⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R (R Z4876 u72 72) u106 106),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1822,(R Z5790 u102 102),Z1822,Z1822⟩,⟨(R u113 Z2738 113),(R (R (R Z6912 u44 44) u82 82) u108 108),(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3670,(R (R Z7762 u44 44) u108 108),Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R Z191 u76 76),(R (R Z4068 u76 76) u90 90),(R Z191 u76 76),(R Z191 u76 76)⟩,⟨(R u87 Z1168 87),(R (R Z5055 u76 76) u120 120),(R u87 Z1168 87),(R u87 Z1168 87)⟩,⟨Z2043,(R (R Z6084 u44 44) u108 108),Z2043,Z2043⟩,⟨(R (R Z3097 u44 44) u52 52),Z7150,(R (R Z3097 u44 44) u52 52),(R (R Z3097 u44 44) u52 52)⟩⟩,⟨⟨Z471,(R Z4608 u102 102),Z471,Z471⟩,⟨Z1387,(R Z5311 u120 120),Z1387,Z1387⟩,⟨Z2330,Z6500,Z2330,Z2330⟩,⟨(R u63 (R Z3247 u31 31) 63),(R Z7292 u82 82),(R u63 (R Z3247 u31 31) 63),(R u63 (R Z3247 u31 31) 63)⟩⟩,⟨⟨Z710,(R (R Z4785 u72 72) u90 90),Z710,Z710⟩,⟨Z1535,(R (R Z5578 u90 90) u120 120),Z1535,Z1535⟩,⟨(R u49 Z2509 49),(R (R (R Z6759 u44 44) u82 82) u108 108),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3496,Z7666,Z3496,Z3496⟩⟩,⟨⟨(R Z940 u23 23),(R Z4894 u72 72),(R Z940 u23 23),(R Z940 u23 23)⟩,⟨Z1892,(R Z5806 u102 102),Z1892,Z1892⟩,⟨(R (R Z2801 u114 114) u120 120),Z6980,(R (R Z2801 u114 114) u120 120),(R (R Z2801 u114 114) u120 120)⟩,⟨Z3735,(R (R Z7808 u44 44) u108 108),Z3735,Z3735⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3745,(R (R Z7818 u44 44) u108 108),(R u1 Z8 1)⟩,⟨Z951,(R Z4903 u72 72),Z951,Z951⟩,⟨Z1911,(R Z5812 u102 102),Z1911,Z1911⟩,⟨(R u63 Z2814 63),(R (R Z6987 u44 44) u108 108),(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u1 Z200 1),(R Z4154 u102 102),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R (R (R u87 Z1179 87) u88 88) u95 95),(R Z5070 u120 120),(R (R (R u87 Z1179 87) u88 88) u95 95),(R (R (R u87 Z1179 87) u88 88) u95 95)⟩,⟨Z2048,Z6119,Z2048,Z2048⟩,⟨Z3110,Z7159,Z3110,Z3110⟩⟩,⟨⟨Z484,Z4636,Z484,Z484⟩,⟨(R Z1393 u95 95),(R Z5335 u90 90),(R Z1393 u95 95),(R Z1393 u95 95)⟩,⟨Z2343,Z6527,Z2343,Z2343⟩,⟨(R u127 Z3253 127),Z7361,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨Z715,(R (R Z4792 u72 72) u106 106),Z715,Z715⟩,⟨(R (R Z1549 u90 90) u96 96),(R Z5614 u120 120),(R (R Z1549 u90 90) u96 96),(R (R Z1549 u90 90) u96 96)⟩,⟨(R u49 Z2524 49),Z6778,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3517,Z7672,Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3842,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u116 Z1016 116),(R (R Z4938 u76 76) u90 90),(R u116 Z1016 116),(R u116 Z1016 116)⟩,⟨Z1933,Z5831,Z1933,Z1933⟩,⟨(R u113 Z2947 113),(R (R Z7027 u44 44) u108 108),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨Z263,(R Z4280 u102 102),Z263,Z263⟩,⟨Z1277,Z5134,Z1277,Z1277⟩,⟨Z2108,(R Z6192 u82 82),Z2108,Z2108⟩,⟨(R u127 Z3166 127),(R Z7215 u82 82),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R Z562 u76 76),(R Z4698 u120 120),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u32 Z1411 32),(R Z5394 u120 120),(R u32 Z1411 32),(R u32 Z1411 32)⟩,⟨Z2360,(R (R Z6611 u44 44) u108 108),Z2360,Z2360⟩,⟨(R u63 (R u32 Z3273 32) 63),Z7568,(R u63 (R u32 Z3273 32) 63),(R u63 (R u32 Z3273 32) 63)⟩⟩,⟨⟨(R u15 Z735 15),(R (R Z4824 u72 72) u90 90),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1734,Z5683,Z1734,Z1734⟩,⟨(R u49 Z2551 49),(R (R Z6834 u44 44) u108 108),(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3591,(R (R Z7700 u44 44) u108 108),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3880,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1081,(R (R Z4984 u76 76) u106 106),Z1081,Z1081⟩,⟨Z2003,Z5855,Z2003,Z2003⟩,⟨Z2992,Z7095,Z2992,Z2992⟩⟩,⟨⟨(R u87 (R u79 Z340 79) 87),(R Z4434 u102 102),(R u87 (R u79 Z340 79) 87),(R u87 (R u79 Z340 79) 87)⟩,⟨Z1299,(R Z5169 u120 120),Z1299,Z1299⟩,⟨Z2146,Z6272,Z2146,Z2146⟩,⟨Z3212,(R Z7241 u82 82),Z3212,Z3212⟩⟩,⟨⟨(R u79 Z657 79),(R (R Z4745 u72 72) u76 76),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R Z1470 u31 31),(R (R Z5523 u90 90) u102 102),(R Z1470 u31 31),(R Z1470 u31 31)⟩,⟨(R Z2397 u106 106),(R (R Z6683 u44 44) u108 108),(R Z2397 u106 106),(R Z2397 u106 106)⟩,⟨Z3372,Z7610,Z3372,Z3372⟩⟩,⟨⟨(R u32 (R u15 Z761 15) 32),(R (R Z4865 u72 72) u120 120),(R u32 (R u15 Z761 15) 32),(R u32 (R u15 Z761 15) 32)⟩,⟨Z1798,(R (R Z5771 u106 106) u120 120),Z1798,Z1798⟩,⟨(R (R u116 (R Z2695 u114 114) 116) u120 120),Z6891,(R (R u116 (R Z2695 u114 114) 116) u120 120),(R (R u116 (R Z2695 u114 114) 116) u120 120)⟩,⟨Z3641,Z7744,Z3641,Z3641⟩⟩⟩,⟨⟨⟨Z139,(R Z4018 u72 72),Z139,Z139⟩,⟨Z1110,(R Z5030 u76 76),Z1110,Z1110⟩,⟨Z2032,Z6023,Z2032,Z2032⟩,⟨(R u127 Z3056 127),Z7121,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u65 Z434 65),Z4576,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1355,(R Z5274 u120 120),Z1355,Z1355⟩,⟨Z2241,(R (R Z6431 u44 44) u108 108),Z2241,Z2241⟩,⟨Z3228,(R Z7270 u82 82),Z3228,Z3228⟩⟩,⟨⟨Z695,(R (R Z4770 u72 72) u90 90),Z695,Z695⟩,⟨(R u32 Z1504 32),(R (R Z5559 u90 90) u106 106),(R u32 Z1504 32),(R u32 Z1504 32)⟩,⟨(R Z2477 u44 44),Z6736,(R Z2477 u44 44),(R Z2477 u44 44)⟩,⟨Z3458,(R (R Z7647 u44 44) u108 108),Z3458,Z3458⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R Z4881 u72 72),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u116 Z1847 116),(R Z5795 u102 102),(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨Z2750,(R (R Z6941 u44 44) u108 108),Z2750,Z2750⟩,⟨Z3686,(R (R Z7771 u44 44) u108 108),Z3686,Z3686⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3760,Z7828,(R u65 Z21 65)⟩,⟨(R u24 Z971 24),(R Z4911 u76 76),(R u24 Z971 24),(R u24 Z971 24)⟩,⟨(R Z1919 u102 102),(R Z5816 u102 102),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u127 (R u87 Z2850 87) 127),(R (R Z6996 u44 44) u108 108),(R u127 (R u87 Z2850 87) 127),(R u127 (R u87 Z2850 87) 127)⟩⟩,⟨⟨(R u65 Z221 65),(R Z4164 u106 106),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u32 (R u24 Z1196 24) 32),Z5084,(R u32 (R u24 Z1196 24) 32),(R u32 (R u24 Z1196 24) 32)⟩,⟨(R (R Z2077 u102 102) u120 120),Z6132,(R (R Z2077 u102 102) u120 120),(R (R Z2077 u102 102) u120 120)⟩,⟨(R u63 Z3126 63),(R (R Z7166 u44 44) u108 108),(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨(R (R (R Z509 u76 76) u90 90) u106 106),(R Z4652 u106 106),(R (R (R Z509 u76 76) u90 90) u106 106),(R (R (R Z509 u76 76) u90 90) u106 106)⟩,⟨Z1398,Z5348,Z1398,Z1398⟩,⟨Z2348,Z6547,Z2348,Z2348⟩,⟨(R u127 Z3258 127),Z7427,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨Z719,(R Z4797 u72 72),Z719,Z719⟩,⟨Z1659,(R Z5624 u102 102),Z1659,Z1659⟩,⟨(R u113 Z2533 113),(R (R Z6813 u44 44) u108 108),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3525,(R (R Z7680 u44 44) u108 108),Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3858,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1048,(R (R Z4949 u76 76) u120 120),Z1048,Z1048⟩,⟨Z1937,(R Z5835 u120 120),Z1937,Z1937⟩,⟨(R u113 Z2956 113),Z7036,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨Z272,(R Z4302 u120 120),Z272,Z272⟩,⟨(R Z1285 u90 90),(R Z5150 u106 106),(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨Z2125,(R Z6207 u82 82),Z2125,Z2125⟩,⟨Z3194,(R (R (R Z7222 u44 44) u82 82) u108 108),Z3194,Z3194⟩⟩,⟨⟨(R Z589 u44 44),(R Z4712 u120 120),(R Z589 u44 44),(R Z589 u44 44)⟩,⟨Z1429,(R Z5405 u120 120),Z1429,Z1429⟩,⟨Z2364,Z6624,Z2364,Z2364⟩,⟨(R u127 Z3296 127),(R (R Z7573 u44 44) u108 108),(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨(R u79 Z743 79),(R (R Z4831 u72 72) u106 106),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R (R (R Z1759 u102 102) u106 106) u114 114),Z5694,(R (R (R Z1759 u102 102) u106 106) u114 114),(R (R (R Z1759 u102 102) u106 106) u114 114)⟩,⟨(R u116 (R u113 Z2623 113) 116),(R (R Z6851 u44 44) u108 108),(R u116 (R u113 Z2623 113) 116),(R u116 (R u113 Z2623 113) 116)⟩,⟨Z3613,Z7710,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3910,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1085,(R Z5013 u76 76),Z1085,Z1085⟩,⟨Z2009,Z5859,Z2009,Z2009⟩,⟨(R (R (R Z3016 u90 90) u106 106) u114 114),(R (R Z7102 u44 44) u108 108),(R (R (R Z3016 u90 90) u106 106) u114 114),(R (R (R Z3016 u90 90) u106 106) u114 114)⟩⟩,⟨⟨(R u87 (R u79 Z346 79) 87),(R Z4460 u120 120),(R u87 (R u79 Z346 79) 87),(R u87 (R u79 Z346 79) 87)⟩,⟨Z1303,(R Z5176 u106 106),Z1303,Z1303⟩,⟨Z2156,Z6311,Z2156,Z2156⟩,⟨Z3216,(R Z7248 u82 82),Z3216,Z3216⟩⟩,⟨⟨Z671,(R (R Z4750 u72 72) u76 76),Z671,Z671⟩,⟨Z1480,(R Z5531 u90 90),Z1480,Z1480⟩,⟨Z2401,Z6695,Z2401,Z2401⟩,⟨Z3380,(R (R Z7625 u44 44) u108 108),Z3380,Z3380⟩⟩,⟨⟨(R u15 Z765 15),(R (R (R Z4869 u72 72) u102 102) u106 106),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z1812,Z5779,Z1812,Z1812⟩,⟨(R u49 Z2706 49),Z6899,(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3647,Z7752,Z3647,Z3647⟩⟩⟩,⟨⟨⟨Z162,(R Z4032 u72 72),Z162,Z162⟩,⟨(R (R Z1123 u82 82) u88 88),(R Z5034 u76 76),(R (R Z1123 u82 82) u88 88),(R (R Z1123 u82 82) u88 88)⟩,⟨Z2036,Z6052,Z2036,Z2036⟩,⟨(R u127 Z3063 127),Z7131,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z4594 u102 102) u106 106),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R Z1364 u31 31),Z5288,(R Z1364 u31 31),(R Z1364 u31 31)⟩,⟨Z2304,Z6451,Z2304,Z2304⟩,⟨(R u63 Z3234 63),(R Z7277 u82 82),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨Z703,(R Z4776 u72 72),Z703,Z703⟩,⟨(R u32 Z1511 32),(R (R Z5567 u90 90) u106 106),(R u32 Z1511 32),(R u32 Z1511 32)⟩,⟨Z2495,(R Z6749 u82 82),Z2495,Z2495⟩,⟨Z3465,Z7653,Z3465,Z3465⟩⟩,⟨⟨Z887,(R (R Z4887 u72 72) u106 106),Z887,Z887⟩,⟨(R u116 Z1860 116),(R (R (R Z5799 u102 102) u106 106) u120 120),(R u116 Z1860 116),(R u116 Z1860 116)⟩,⟨Z2768,Z6969,Z2768,Z2768⟩,⟨Z3703,(R (R Z7787 u44 44) u108 108),Z3703,Z3703⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3764,(R (R Z7835 u44 44) u108 108),(R u65 Z25 65)⟩,⟨(R u24 Z976 24),(R Z4917 u76 76),(R u24 Z976 24),(R u24 Z976 24)⟩,⟨Z1925,(R (R Z5820 u106 106) u120 120),Z1925,Z1925⟩,⟨Z2912,Z7010,Z2912,Z2912⟩⟩,⟨⟨(R u65 Z232 65),(R Z4180 u120 120),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u24 Z1201 24),(R (R Z5106 u90 90) u102 102),(R u24 Z1201 24),(R u24 Z1201 24)⟩,⟨(R (R Z2081 u72 72) u120 120),Z6147,(R (R Z2081 u72 72) u120 120),(R (R Z2081 u72 72) u120 120)⟩,⟨(R u127 Z3151 127),(R (R (R Z7183 u44 44) u82 82) u108 108),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u15 Z518 15),(R (R Z4664 u106 106) u120 120),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1402,Z5374,Z1402,Z1402⟩,⟨Z2352,Z6563,Z2352,Z2352⟩,⟨(R u63 Z3265 63),Z7442,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨Z723,(R (R Z4816 u72 72) u90 90),Z723,Z723⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5665 u106 106),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2537 113),Z6821,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3564,Z7687,Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3864,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1058,(R (R (R Z4970 u76 76) u90 90) u102 102),Z1058,Z1058⟩,⟨Z1941,(R (R Z5840 u106 106) u120 120),Z1941,Z1941⟩,⟨Z2977,(R Z7042 u82 82),Z2977,Z2977⟩⟩,⟨⟨(R Z294 u72 72),(R (R Z4388 u90 90) u102 102),(R Z294 u72 72),(R Z294 u72 72)⟩,⟨Z1291,(R Z5160 u102 102),Z1291,Z1291⟩,⟨(R Z2133 u106 106),(R (R (R Z6216 u44 44) u82 82) u108 108),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨Z3200,(R Z7228 u82 82),Z3200,Z3200⟩⟩,⟨⟨(R u15 Z621 15),(R (R Z4733 u72 72) u76 76),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R (R Z1445 u76 76) u96 96),Z5414,(R (R Z1445 u76 76) u96 96),(R (R Z1445 u76 76) u96 96)⟩,⟨Z2368,(R (R Z6636 u44 44) u108 108),Z2368,Z2368⟩,⟨Z3323,Z7581,Z3323,Z3323⟩⟩,⟨⟨(R u79 Z748 79),(R (R Z4842 u72 72) u106 106),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1765,(R Z5757 u102 102),Z1765,Z1765⟩,⟨(R u113 Z2634 113),Z6868,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3618,Z7717,Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z3988 u72 72),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u24 Z1089 24),(R (R Z5021 u76 76) u102 102),(R u24 Z1089 24),(R u24 Z1089 24)⟩,⟨Z2022,Z5864,Z2022,Z2022⟩,⟨(R u63 Z3023 63),Z7108,(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨Z366,Z4490,Z366,Z366⟩,⟨Z1307,(R Z5205 u120 120),Z1307,Z1307⟩,⟨(R Z2214 u44 44),Z6328,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨Z3220,(R Z7255 u82 82),Z3220,Z3220⟩⟩,⟨⟨Z684,(R Z4758 u72 72),Z684,Z684⟩,⟨(R Z1495 u95 95),(R Z5547 u90 90),(R Z1495 u95 95),(R Z1495 u95 95)⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6719,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3420,Z7636,Z3420,Z3420⟩⟩,⟨⟨(R u79 Z788 79),(R (R (R Z4873 u72 72) u102 102) u120 120),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z1817,(R Z5786 u120 120),Z1817,Z1817⟩,⟨(R u113 Z2731 113),(R Z6907 u82 82),(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3661,Z7758,Z3661,Z3661⟩⟩⟩,⟨⟨⟨Z183,(R (R Z4040 u72 72) u120 120),Z183,Z183⟩,⟨(R Z1127 u82 82),(R Z5043 u76 76),(R Z1127 u82 82),(R Z1127 u82 82)⟩,⟨Z2040,Z6076,Z2040,Z2040⟩,⟨(R Z3094 u44 44),Z7136,(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨(R u65 Z452 65),(R Z4602 u102 102),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1375,(R Z5304 u120 120),Z1375,Z1375⟩,⟨Z2327,Z6472,Z2327,Z2327⟩,⟨(R u63 Z3239 63),(R (R (R Z7285 u44 44) u82 82) u108 108),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨Z707,(R (R Z4781 u72 72) u120 120),Z707,Z707⟩,⟨(R u32 Z1516 32),(R Z5572 u90 90),(R u32 Z1516 32),(R u32 Z1516 32)⟩,⟨(R Z2503 u108 108),(R Z6754 u82 82),(R Z2503 u108 108),(R Z2503 u108 108)⟩,⟨Z3491,(R (R Z7662 u44 44) u108 108),Z3491,Z3491⟩⟩,⟨⟨Z925,(R (R Z4891 u72 72) u120 120),Z925,Z925⟩,⟨Z1873,(R Z5803 u102 102),Z1873,Z1873⟩,⟨Z2778,Z6975,Z2778,Z2778⟩,⟨Z3719,Z7799,Z3719,Z3719⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3813,(R (R Z7845 u44 44) u108 108),(R u65 Z29 65)⟩,⟨Z984,(R Z4924 u76 76),Z984,Z984⟩,⟨Z1929,Z5827,Z1929,Z1929⟩,⟨(R u49 Z2932 49),(R (R Z7017 u44 44) u108 108),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u65 Z239 65),(R Z4244 u120 120),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1236,(R (R Z5112 u90 90) u120 120),Z1236,Z1236⟩,⟨Z2095,Z6163,Z2095,Z2095⟩,⟨(R u127 Z3162 127),(R Z7194 u82 82),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u79 Z551 79),Z4680,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R u32 Z1406 32),(R Z5385 u102 102),(R u32 Z1406 32),(R u32 Z1406 32)⟩,⟨Z2356,Z6595,Z2356,Z2356⟩,⟨(R u63 Z3269 63),(R (R Z7469 u44 44) u108 108),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u15 Z730 15),(R (R Z4820 u72 72) u90 90),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5676 u102 102),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2547 49),Z6828,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3575,(R (R Z7692 u44 44) u108 108),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3874,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u24 Z1077 24),(R (R (R Z4976 u76 76) u90 90) u120 120),(R u24 Z1077 24),(R u24 Z1077 24)⟩,⟨Z1978,(R (R Z5850 u106 106) u120 120),Z1978,Z1978⟩,⟨Z2984,(R Z7051 u82 82),Z2984,Z2984⟩⟩,⟨⟨(R Z298 u102 102),(R Z4408 u90 90),(R Z298 u102 102),(R Z298 u102 102)⟩,⟨Z1295,(R Z5164 u102 102),Z1295,Z1295⟩,⟨Z2142,Z6236,Z2142,Z2142⟩,⟨Z3208,(R Z7234 u82 82),Z3208,Z3208⟩⟩,⟨⟨(R u79 Z646 79),(R (R Z4738 u72 72) u76 76),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1464,(R (R Z5514 u90 90) u106 106),Z1464,Z1464⟩,⟨Z2384,Z6668,Z2384,Z2384⟩,⟨Z3328,Z7595,Z3328,Z3328⟩⟩,⟨⟨(R u79 Z755 79),(R (R Z4861 u72 72) u106 106),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z1788,Z5764,Z1788,Z1788⟩,⟨(R u116 Z2682 116),(R (R Z6877 u44 44) u108 108),(R u116 Z2682 116),(R u116 Z2682 116)⟩,⟨Z3633,(R (R Z7726 u44 44) u108 108),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4002 u72 72),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1093,(R (R Z5025 u76 76) u102 102),Z1093,Z1093⟩,⟨Z2028,Z5959,Z2028,Z2028⟩,⟨(R u127 Z3045 127),(R (R Z7113 u44 44) u108 108),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨Z406,Z4560,Z406,Z406⟩,⟨Z1311,(R (R Z5228 u90 90) u106 106),Z1311,Z1311⟩,⟨(R Z2236 u108 108),Z6408,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z3224,(R Z7264 u82 82),Z3224,Z3224⟩⟩,⟨⟨Z691,(R Z4764 u72 72),Z691,Z691⟩,⟨Z1500,(R (R Z5554 u90 90) u102 102),Z1500,Z1500⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6730,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3451,Z7643,Z3451,Z3451⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R Z4877 u72 72),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1825,(R Z5791 u102 102),Z1825,Z1825⟩,⟨(R u113 Z2739 113),(R Z6915 u82 82),(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3680,Z7764,Z3680,Z3680⟩⟩⟩,⟨⟨⟨(R (R Z192 u72 72) u76 76),(R Z4090 u76 76),(R (R Z192 u72 72) u76 76),(R (R Z192 u72 72) u76 76)⟩,⟨(R u87 Z1171 87),(R Z5056 u76 76),(R u87 Z1171 87),(R u87 Z1171 87)⟩,⟨Z2044,Z6087,Z2044,Z2044⟩,⟨(R u116 Z3099 116),(R (R Z7153 u44 44) u108 108),(R u116 Z3099 116),(R u116 Z3099 116)⟩⟩,⟨⟨Z472,(R (R Z4610 u102 102) u120 120),Z472,Z472⟩,⟨(R Z1388 u95 95),(R Z5327 u90 90),(R Z1388 u95 95),(R Z1388 u95 95)⟩,⟨Z2338,Z6504,Z2338,Z2338⟩,⟨(R u127 Z3248 127),Z7336,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨Z711,(R Z4786 u72 72),Z711,Z711⟩,⟨Z1536,(R (R Z5581 u90 90) u120 120),Z1536,Z1536⟩,⟨(R u49 Z2510 49),(R Z6762 u82 82),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3498,Z7667,Z3498,Z3498⟩⟩,⟨⟨Z941,(R (R Z4895 u72 72) u120 120),Z941,Z941⟩,⟨Z1893,(R Z5807 u102 102),Z1893,Z1893⟩,⟨(R (R (R Z2802 u102 102) u114 114) u120 120),Z6981,(R (R (R Z2802 u102 102) u114 114) u120 120),(R (R (R Z2802 u102 102) u114 114) u120 120)⟩,⟨Z3737,(R (R Z7810 u44 44) u108 108),Z3737,Z3737⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28173 ok28173)
