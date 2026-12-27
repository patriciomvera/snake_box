import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
private def s33497 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3195211) (lf 990895284060651570) (lf 57349)) (node (lf 188431) (lf 8265105198911463276568) (lf 188431) (lf 188431)) (node (lf 7896134315035445444742) (lf 1117024662405972080) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 7584210991) (lf 7231889363602151653384) (lf 7584210991) (lf 7584210991))) (node (node (lf 84122371432581) (lf 3457393) (lf 107764756938820) (lf 84122371432581)) (node (lf 1333122667058085896) (lf 98959536521256) (lf 1333122667058085896) (lf 1333122667058085896)) (node (lf 1513271052884099088) (lf 882782499154460684) (lf 1513271052884099088) (lf 1513271052884099088)) (node (lf 66528440393833) (lf 846770197829599244) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 13892706439) (lf 9150269686876188377104) (lf 13892706439) (lf 13892706439)) (node (lf 103916265447603) (lf 109963242799148) (lf 103916265447603) (lf 103916265447603)) (node (lf 138003407855819) (lf 122607492726834) (lf 138003407855819) (lf 138003407855819)) (node (lf 2023647) (lf 945857082320945172) (lf 2023647) (lf 2023647))) (node (node (lf 48929945346069) (lf 83567179005976) (lf 48929945346069) (lf 48929945346069)) (node (lf 9224227824150620029098) (lf 1080973873946427446) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1892581) (lf 122609103208522) (lf 1892581) (lf 1892581)) (node (lf 3375389) (lf 91266445082662) (lf 3375389) (lf 3375389)))) (node (node (node (lf 1204363) (lf 3293523) (lf 97864320352306) (lf 1204363)) (node (lf 1318945) (lf 112160655343644) (lf 1318945) (lf 1318945)) (node (lf 99740291233317385788735498) (lf 1080987069562355808) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 62129722695761) (lf 828737103596027912) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 5033385995) (lf 3187075) (lf 115461338234962) (lf 5033385995)) (node (lf 1053944579064422538) (lf 109963242799144) (lf 1053944579064422538) (lf 1053944579064422538)) (node (lf 8929206034056095482002) (lf 14966816788) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 8389615731) (lf 828739304498331660) (lf 8389615731) (lf 8389615731))) (node (node (lf 10805715081) (lf 927820693310373904) (lf 10805715081) (lf 10805715081)) (node (lf 135801968418983) (lf 117661166649388) (lf 135801968418983) (lf 135801968418983)) (node (lf 123709890977997) (lf 122607895248952) (lf 123709890977997) (lf 123709890977997)) (node (lf 17249050873) (lf 107759387836436) (lf 17249050873) (lf 17249050873))) (node (node (lf 101165338640520) (lf 1080947480969183256) (lf 101165338640520) (lf 101165338640520)) (node (lf 1564859) (lf 1008918479200059450) (lf 1564859) (lf 1564859)) (node (lf 1876165) (lf 14966161488) (lf 1876165) (lf 1876165)) (node (lf 3424553) (lf 7453313361573549899818) (lf 3424553) (lf 3424553)))) (node (node (node (lf 1105927) (lf 3178845) (lf 882806689014251576) (lf 1105927)) (node (lf 15100813457) (lf 1134992876326191132) (lf 15100813457) (lf 15100813457)) (node (lf 121509793849485) (lf 9298140915524447191126) (lf 121509793849485) (lf 121509793849485)) (node (lf 16846315731) (lf 882780300735184904) (lf 16846315731) (lf 16846315731))) (node (node (lf 24740957921293) (lf 1116999920173121560) (lf 107758045757508) (lf 24740957921293)) (node (lf 131403384971407) (lf 123151745286184) (lf 131403384971407) (lf 131403384971407)) (node (lf 103367511432038939215052822) (lf 1004396186532397094) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 2072701) (lf 891789699281633292) (lf 2072701) (lf 2072701))) (node (node (lf 945853788618670227) (lf 981894679593959440) (lf 945853788618670227) (lf 945853788618670227)) (node (lf 66524279136297) (lf 1117010363385823276) (lf 66524279136297) (lf 66524279136297)) (node (lf 16980353181) (lf 12617351263) (lf 16980353181) (lf 16980353181)) (node (lf 3326211) (lf 7453250308979743342630) (lf 3326211) (lf 3326211))) (node (node (lf 14698111115) (lf 8264961083723387158552) (lf 14698111115) (lf 14698111115)) (node (lf 178127595151426) (lf 1117010363385823296) (lf 178127595151426) (lf 178127595151426)) (node (lf 62129454227497) (lf 120953259155548) (lf 62129454227497) (lf 62129454227497)) (node (lf 3277107) (lf 882798990822244394) (lf 3277107) (lf 3277107)))) (node (node (node (lf 13356032135) (lf 3342691) (lf 945857082723811384) (lf 13356032135)) (node (lf 88859811120685952419553314) (lf 963880281889751068) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 100949364644900102929465358) (lf 122608164077576) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 8121147479) (lf 103363488415756) (lf 8121147479) (lf 8121147479))) (node (node (lf 918820095354028164) (lf 131954818023459) (lf 7248609360) (lf 918820095354028164)) (node (lf 133602945179827) (lf 1080977167783411752) (lf 133602945179827) (lf 133602945179827)) (node (lf 12691900407449987498008) (lf 860288695306485802) (lf 12691900407449987498008) (lf 12691900407449987498008)) (node (lf 1056879) (lf 91266713174036) (lf 1056879) (lf 1056879))) (node (node (lf 3691175955) (lf 9150593946049359642640) (lf 3691175955) (lf 3691175955)) (node (lf 101717040857240) (lf 1008905279020466228) (lf 101717040857240) (lf 101717040857240)) (node (lf 53332555735073) (lf 107759387836479) (lf 53332555735073) (lf 53332555735073)) (node (lf 3408145) (lf 828753598149492774) (lf 3408145) (lf 3408145))) (node (node (lf 121508719730843) (lf 927851484602286104) (lf 121508719730843) (lf 121508719730843)) (node (lf 56630687948871) (lf 1008919579651211342) (lf 56630687948871) (lf 56630687948871)) (node (lf 16040943819) (lf 630578720528236552) (lf 16040943819) (lf 16040943819)) (node (lf 3440961) (lf 93465736970282) (lf 3440961) (lf 3440961))))) (node (node (node (node (lf 548869) (lf 3457359) (lf 882803388868755506) (lf 548869)) (node (lf 1319055) (lf 8265123213309972791320) (lf 1319055) (lf 1319055)) (node (lf 110514274869385) (lf 981897982155374670) (lf 110514274869385) (lf 110514274869385)) (node (lf 16175194347) (lf 765686709349597192) (lf 16175194347) (lf 16175194347))) (node (node (lf 684626317392527492) (lf 3178869) (lf 108864268468294) (lf 684626317392527492)) (node (lf 32438747504683) (lf 13422133288) (lf 32438747504683) (lf 32438747504683)) (node (lf 50033618214931) (lf 122604942458892) (lf 50033618214931) (lf 50033618214931)) (node (lf 66528305946681) (lf 6789203536828359393292) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 44531361898509) (lf 900805697044971536) (lf 44531361898509) (lf 44531361898509)) (node (lf 103366442524850) (lf 112162400288812) (lf 103366442524850) (lf 103366442524850)) (node (lf 9224371956933029675162) (lf 122608164470840) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 9445859000902036996286) (lf 101162317971476) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 48932092846101) (lf 963853888912687128) (lf 48932092846101) (lf 48932092846101)) (node (lf 103916399665309) (lf 1117004869988712502) (lf 103916399665309) (lf 103916399665309)) (node (lf 1925351) (lf 122609103372362) (lf 1925351) (lf 1925351)) (node (lf 3522845) (lf 91266713714726) (lf 3522845) (lf 3522845)))) (node (node (node (lf 872488965) (lf 3490135) (lf 909830491170488376) (lf 872488965)) (node (lf 6509830173) (lf 783712100156801052) (lf 6509830173) (lf 6509830173)) (node (lf 120410282221707) (lf 1135039061183922288) (lf 120410282221707) (lf 120410282221707)) (node (lf 17181843694) (lf 828737106011947016) (lf 17181843694) (lf 17181843694))) (node (node (lf 11476770955) (lf 3416479) (lf 12617416792) (lf 11476770955)) (node (lf 1351139264859291660) (lf 109963377033256) (lf 1351139264859291660) (lf 1351139264859291660)) (node (lf 1802450) (lf 6375997460) (lf 1802450) (lf 1802450)) (node (lf 8255332443) (lf 909830488217698316) (lf 8255332443) (lf 8255332443))) (node (node (lf 1812111379) (lf 810727102059282448) (lf 1812111379) (lf 1812111379)) (node (lf 9076653869361651925142) (lf 136352864600108) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 16980353243) (lf 122607895412792) (lf 16980353243) (lf 16980353243)) (node (lf 17249018081) (lf 6979977236) (lf 17249018081) (lf 17249018081))) (node (node (lf 1946378259) (lf 9150368770466037219352) (lf 1946378259) (lf 1946378259)) (node (lf 1441222253865320504) (lf 123158724870208) (lf 1441222253865320504) (lf 1441222253865320504)) (node (lf 7047274567) (lf 1004423677276291154) (lf 7047274567) (lf 7047274567)) (node (lf 3244331) (lf 828755797172748330) (lf 3244331) (lf 3244331)))) (node (node (node (lf 2617368583) (lf 3318163) (lf 891813887195267128) (lf 2617368583)) (node (lf 417827) (lf 918833290499489820) (lf 417827) (lf 417827)) (node (lf 112713499443340) (lf 9298239996915272777818) (lf 112713499443340) (lf 112713499443340)) (node (lf 68727329415221) (lf 909801898499457032) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 9887652997285959254020) (lf 98960543219752) (lf 945863681135755332) (lf 9887652997285959254020)) (node (lf 1966254) (lf 13691846696) (lf 1966254) (lf 1966254)) (node (lf 1108007568553951430) (lf 1004410480183771174) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 68727329366109) (lf 909804098328018956) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 29139004497941) (lf 1135017066924834832) (lf 29139004497941) (lf 29139004497941)) (node (lf 66524816023605) (lf 1117015860944044076) (lf 66524816023605) (lf 66524816023605)) (node (lf 778331) (lf 1004411581708681284) (lf 778331) (lf 778331)) (node (lf 3178761) (lf 765703203903062054) (lf 3178761) (lf 3178761))) (node (node (lf 15944730714125) (lf 918836588765986840) (lf 15944730714125) (lf 15944730714125)) (node (lf 1459221259480481796) (lf 1135030259721961536) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 108807751488355205487820840) (lf 14966161512) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (node (lf 3424567) (lf 7453376411968333201450) (lf 3424567) (lf 3424567)))) (node (node (node (lf 22541129293831) (lf 3309929) (lf 101162318233656) (lf 22541129293831)) (node (lf 100617059360903) (lf 1117002669220626460) (lf 100617059360903) (lf 100617059360903)) (node (lf 113813078204559) (lf 122604674023432) (lf 113813078204559) (lf 113813078204559)) (node (lf 7986667575) (lf 76972793430028) (lf 7986667575) (lf 7986667575))) (node (node (lf 3154255887) (lf 131955086458947) (lf 7785513048) (lf 3154255887)) (node (lf 133603213631667) (lf 1117010363385823272) (lf 133603213631667) (lf 133603213631667)) (node (lf 67626206978131) (lf 122606955724842) (lf 67626206978131) (lf 67626206978131)) (node (lf 909407) (lf 909820588183601172) (lf 909407) (lf 909407))) (node (node (lf 10268893331) (lf 702645107706527768) (lf 10268893331) (lf 10268893331)) (node (lf 136351858458776) (lf 1008916279774150708) (lf 136351858458776) (lf 136351858458776)) (node (lf 140752589668572) (lf 122608700784708) (lf 140752589668572) (lf 140752589668572)) (node (lf 3522833) (lf 909830489962528806) (lf 3522833) (lf 3522833))) (node (node (lf 846764701413228684) (lf 1117002668952191000) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 12027736546106338197510) (lf 981902379933450326) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 15772246187) (lf 103363219980296) (lf 15772246187) (lf 15772246187)) (node (lf 3547567) (lf 828760193340211250) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 548875) (lf 3211601) (lf 97863514849330) (lf 548875)) (node (lf 1269903) (lf 9150593950447406153752) (lf 1269903) (lf 1269903)) (node (lf 110514207752328) (lf 981902380201885782) (lf 110514207752328) (lf 110514207752328)) (node (lf 16040943823) (lf 846774595607740424) (lf 16040943823) (lf 16040943823))) (node (node (lf 900803498022609028) (lf 3309941) (lf 111063291723850) (lf 900803498022609028)) (node (lf 90068884532266470469812234) (lf 123151745122344) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 12470512451469747699730) (lf 122604942688268) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 113643749955258445145505848) (lf 801717707270930444) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 10035172900632860393480) (lf 819734300642836496) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 93696104730989123407855638) (lf 13422297132) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 68725987057755) (lf 909832140437930040) (lf 68725987057755) (lf 68725987057755)) (node (lf 8658067553) (lf 111063291478036) (lf 8658067553) (lf 8658067553))) (node (node (lf 84628054252196339615170568) (lf 1116976278524985368) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 103916332548252) (lf 9150593966940080570422) (lf 103916332548252) (lf 103916332548252)) (node (lf 1089999768121016514) (lf 6376063056) (lf 1089999768121016514) (lf 1089999768121016514)) (node (lf 3473695) (lf 7231925411090868355114) (lf 3473695) (lf 3473695)))) (node (node (node (lf 4630618117) (lf 3227993) (lf 103366441893944) (lf 4630618117)) (node (lf 4362346513) (lf 109961632120860) (lf 4362346513) (lf 4362346513)) (node (lf 129207314768011) (lf 9150548944137946316878) (lf 129207314768011) (lf 129207314768011)) (node (lf 7852679251) (lf 103363220471816) (lf 7852679251) (lf 7852679251))) (node (node (lf 11476885643) (lf 3383707) (lf 12617351272) (lf 11476885643)) (node (lf 11142328850567594852366) (lf 102258876825640) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 1761367) (lf 122610311200788) (lf 1761367) (lf 1761367)) (node (lf 16980599027) (lf 103363489103884) (lf 16980599027) (lf 16980599027))) (node (node (lf 3422773267) (lf 9150404794865009737744) (lf 3422773267) (lf 3422773267)) (node (lf 35737953558581) (lf 123158993305644) (lf 35737953558581) (lf 35737953558581)) (node (lf 139103053766813) (lf 12617121855) (lf 139103053766813) (lf 139103053766813)) (node (lf 3187075) (lf 7785349140) (lf 3187075) (lf 3187075))) (node (node (lf 85232590957988797898440714) (lf 918833290231054360) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 581699) (lf 117661435084864) (lf 581699) (lf 581699)) (node (lf 16040911015) (lf 122609640308818) (lf 16040911015) (lf 16040911015)) (node (lf 3457325) (lf 909830490230964266) (lf 3457325) (lf 3457325)))) (node (node (node (lf 9597689991) (lf 3473761) (lf 909828285167910968) (lf 9597689991)) (node (lf 1867908) (lf 900822190524940316) (lf 1867908) (lf 1867908)) (node (lf 1695823) (lf 9298276029010826690656) (lf 1695823) (lf 1695823)) (node (lf 13724936103172250681444) (lf 74774575972360) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 112710479093899) (lf 13422133283) (lf 107759388131396) (lf 112710479093899)) (node (lf 1466419) (lf 131954818023464) (lf 1466419) (lf 1466419)) (node (lf 9076798001593970114710) (lf 1004418176765280294) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 14020102025498824900700) (lf 76972793987084) (lf 14020102025498824900700) (lf 14020102025498824900700))) (node (node (lf 10182836929063844724740) (lf 1080976070419546128) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 35737953443865) (lf 112163609231406) (lf 35737953443865) (lf 35737953443865)) (node (lf 1827035) (lf 945863680263340100) (lf 1827035) (lf 1827035)) (node (lf 3326217) (lf 801732000922091558) (lf 3326217) (lf 3326217))) (node (node (lf 10477894764999764770828) (lf 927825091357048856) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 15369576645) (lf 117661436018774) (lf 15369576645) (lf 15369576645)) (node (lf 13282196226605860028456) (lf 6124949611188743929864) (lf 13282196226605860028456) (lf 13282196226605860028456)) (node (lf 3359035) (lf 909820589123387434) (lf 3359035) (lf 3359035)))) (node (node (node (lf 9739988966106397196292) (lf 3244397) (lf 101162855268408) (lf 9739988966106397196292)) (node (lf 126456052433063) (lf 981896879422521372) (lf 126456052433063) (lf 126456052433063)) (node (lf 1071978770998018190) (lf 74774039224328) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 16712130743) (lf 846767998806310924) (lf 16712130743) (lf 16712130743))) (node (node (lf 5301985295) (lf 1008919579315667022) (lf 5301985295) (lf 5301985295)) (node (lf 1089971177462849682) (lf 1117015860944044072) (lf 1089971177462849682) (lf 1089971177462849682)) (node (lf 104576584825608357357961242) (lf 122606955954218) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 2105583) (lf 828760191729549332) (lf 2105583) (lf 2105583))) (node (node (lf 12282159251) (lf 8043483061248158040088) (lf 12282159251) (lf 12282159251)) (node (lf 11585104751532957843482) (lf 112162400370742) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 140752589668512) (lf 1004423676470984774) (lf 140752589668512) (lf 140752589668512)) (node (lf 3277077) (lf 103365233934374) (lf 3277077) (lf 3277077))) (node (node (lf 990895282651873420) (lf 981896879154085912) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 113812943986823) (lf 1135024767264325718) (lf 113812943986823) (lf 113812943986823)) (node (lf 62129722662957) (lf 6272640657369000624136) (lf 62129722662957) (lf 62129722662957)) (node (lf 3260741) (lf 828760195219259442) (lf 3260741) (lf 3260741))))) (node (node (node (node (lf 1204357) (lf 3162451) (lf 97863514914866) (lf 1204357)) (node (lf 1826967) (lf 85764860084252) (lf 1826967) (lf 1826967)) (node (lf 12175328519692063694914) (lf 1008926176989413466) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 1974385) (lf 846777894142672904) (lf 1974385) (lf 1974385))) (node (node (lf 2885787659) (lf 3449251) (lf 12617318480) (lf 2885787659)) (node (lf 102266259726474) (lf 109962840096808) (lf 102266259726474) (lf 102266259726474)) (node (lf 14430134419) (lf 122607894986772) (lf 14430134419) (lf 14430134419)) (node (lf 16712122552) (lf 7453313345080875483148) (lf 16712122552) (lf 16712122552))) (node (node (lf 9731956873) (lf 1008885487810969616) (lf 9731956873) (lf 9731956873)) (node (lf 135802102669491) (lf 136347495432236) (lf 135802102669491) (lf 135802102669491)) (node (lf 1567320846489067610) (lf 1004418177973239864) (lf 1567320846489067610) (lf 1567320846489067610)) (node (lf 8658034753) (lf 12617318420) (lf 8658034753) (lf 8658034753))) (node (node (lf 101715631349897) (lf 109961363685400) (lf 101715631349897) (lf 101715631349897)) (node (lf 532543) (lf 981894682412531770) (lf 532543) (lf 532543)) (node (lf 7047258181) (lf 6980100176) (lf 7047258181) (lf 7047258181)) (node (lf 3211559) (lf 801734199945347114) (lf 3211559) (lf 3211559)))) (node (node (node (lf 13221568645) (lf 3391835) (lf 7453367412465659838520) (lf 13221568645)) (node (lf 10805813393) (lf 981870486713892892) (lf 10805813393) (lf 10805813393)) (node (lf 8634058123378647646346) (lf 9298276019115222040654) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 8255332403) (lf 103363220668424) (lf 8255332403) (lf 8255332403))) (node (node (lf 1155085) (lf 109960826740752) (lf 891820485607211076) (lf 1155085)) (node (lf 16040452267) (lf 13690732584) (lf 16040452267) (lf 16040452267)) (node (lf 48934106488855) (lf 14966161428) (lf 48934106488855) (lf 48934106488855)) (node (lf 16846315739) (lf 882782498147827724) (lf 16846315739) (lf 16846315739))) (node (node (lf 14161207443) (lf 1008885487811166224) (lf 14161207443) (lf 14161207443)) (node (lf 35737953558569) (lf 1080977167783411756) (lf 35737953558569) (lf 35737953558569)) (node (lf 139103322218701) (lf 14966816856) (lf 139103322218701) (lf 139103322218701)) (node (lf 3252619) (lf 6789167522324991524902) (lf 3252619) (lf 3252619))) (node (node (lf 14698127515) (lf 819738699360550936) (lf 14698127515) (lf 14698127515)) (node (lf 1630403) (lf 136353133035584) (lf 1630403) (lf 1630403)) (node (lf 66528037642343) (lf 7248535640) (lf 66528037642343) (lf 66528037642343)) (node (lf 3457327) (lf 103365502402602) (lf 3457327) (lf 3457327)))) (node (node (node (lf 11208351879) (lf 3162467) (lf 101160975990840) (lf 11208351879)) (node (lf 30239724216359) (lf 1008892084880932892) (lf 30239724216359) (lf 30239724216359)) (node (lf 44535523106831) (lf 1004393985495842824) (lf 44535523106831) (lf 44535523106831)) (node (lf 13724936101522781798452) (lf 74774039298056) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 112710479093893) (lf 113263120072739) (lf 108858899759174) (lf 112710479093893)) (node (lf 92487031301390908245950482) (lf 123158993305640) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 66526963769369) (lf 122606687420454) (lf 66526963769369) (lf 66526963769369)) (node (lf 140754468946108) (lf 76973599424524) (lf 140754468946108) (lf 140754468946108))) (node (node (lf 1677910035) (lf 9150512881256066826256) (lf 1677910035) (lf 1677910035)) (node (lf 101717107974297) (lf 819754092523339828) (lf 101717107974297) (lf 101717107974297)) (node (lf 53332555800657) (lf 990899676537126980) (lf 53332555800657) (lf 53332555800657)) (node (lf 3260685) (lf 7453313359374526644262) (lf 3260685) (lf 3260685))) (node (node (lf 10478164980977407000588) (lf 1080947480969347096) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 125907840311429) (lf 136353133691000) (lf 125907840311429) (lf 125907840311429)) (node (lf 7315742795) (lf 7231754255613330292744) (lf 7315742795) (lf 7315742795)) (node (lf 3522875) (lf 93465468338218) (lf 3522875) (lf 3522875)))) (node (node (node (lf 9740061028098951421956) (lf 3211631) (lf 107764756709444) (lf 9740061028098951421956)) (node (lf 57728185999399) (lf 1135019266753396764) (lf 57728185999399) (lf 57728185999399)) (node (lf 62127843434513) (lf 1004393985764278284) (lf 62127843434513) (lf 62127843434513)) (node (lf 16577781943) (lf 747674509326467084) (lf 16577781943) (lf 16577781943))) (node (node (lf 13892722831) (lf 900803498021683216) (lf 13892722831) (lf 13892722831)) (node (lf 31339638579221) (lf 109962840096812) (lf 31339638579221) (lf 31339638579221)) (node (lf 138003542139091) (lf 1004411580500721714) (lf 138003542139091) (lf 138003542139091)) (node (lf 2056431) (lf 882806686598234132) (lf 2056431) (lf 2056431))) (node (node (lf 14429905047) (lf 83565836828696) (lf 14429905047) (lf 14429905047)) (node (lf 103916399583387) (lf 1116992771199598646) (lf 103916399583387) (lf 103916399583387)) (node (lf 942183) (lf 122608834936902) (lf 942183) (lf 942183)) (node (lf 3408153) (lf 882796793409601574) (lf 3408153) (lf 3408153))) (node (node (lf 270351) (lf 1135019266484961304) (lf 270351) (lf 270351)) (node (lf 127008023109831) (lf 1135026966287581274) (lf 127008023109831) (lf 127008023109831)) (node (lf 13429788191944845590572) (lf 747672310840082440) (lf 13429788191944845590572) (lf 13429788191944845590572)) (node (lf 3211591) (lf 909830490767835186) (lf 3211591) (lf 3211591)))))) (node (node (node (node (node (lf 90117) (lf 3244363) (lf 103366039240754) (lf 90117)) (node (lf 86441664369572614215221262) (lf 8855401009271242670104) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 8486430125394151096454) (lf 1135039060915486832) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 7449960527) (lf 7305676339897124077576) (lf 7449960527) (lf 7449960527))) (node (node (lf 110510650499205) (lf 3482023) (lf 909835988997062726) (lf 110510650499205)) (node (lf 10920940896786378440712) (lf 100059182366760) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 1513271053890756624) (lf 1004411577950584844) (lf 1513271053890756624) (lf 1513271053890756624)) (node (lf 70926621122665) (lf 7231889365801174908940) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 13892968591) (lf 9297843639466133225488) (lf 13892968591) (lf 13892968591)) (node (lf 12416622771) (lf 1008905279020367916) (lf 12416622771) (lf 12416622771)) (node (lf 120410684874907) (lf 97863783407666) (lf 120410684874907) (lf 120410684874907)) (node (lf 2023615) (lf 101160975794196) (lf 2023615) (lf 2023615))) (node (node (lf 18143619751945) (lf 109961363652632) (lf 18143619751945) (lf 18143619751945)) (node (lf 9224227824150620029082) (lf 1117002670965456950) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1925349) (lf 1004423676739420234) (lf 1925349) (lf 1925349)) (node (lf 3391773) (lf 91266713518118) (lf 3391773) (lf 3391773)))) (node (node (node (lf 1597579) (lf 3342675) (lf 97864320385074) (lf 1597579)) (node (lf 2214830105) (lf 1008892084880736284) (lf 2214830105) (lf 2214830105)) (node (lf 120410416455883) (lf 1117015866581385312) (lf 120410416455883) (lf 120410416455883)) (node (lf 13577380161132323242088) (lf 828737104132898824) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 5033517067) (lf 3219847) (lf 120958896275544) (lf 5033517067)) (node (lf 59926403964941) (lf 112162266054696) (lf 59926403964941) (lf 59926403964941)) (node (lf 14832787653) (lf 122608700391444) (lf 14832787653) (lf 14832787653)) (node (lf 8389615723) (lf 828739305035202572) (lf 8389615723) (lf 8389615723))) (node (node (lf 720655664502898824) (lf 1008885487811002384) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 135801968320663) (lf 119860189937708) (lf 135801968320663) (lf 135801968320663)) (node (lf 139103322218715) (lf 1004423675531460664) (lf 139103322218715) (lf 139103322218715)) (node (lf 17249050865) (lf 107759924707348) (lf 17249050865) (lf 17249050865))) (node (node (lf 828750302635278472) (lf 1116976278525018136) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 1564855) (lf 9150566947541339553850) (lf 1564855) (lf 1564855)) (node (lf 1892455) (lf 7785406544) (lf 1892455) (lf 1892455)) (node (lf 3457321) (lf 828755795293700138) (lf 3457321) (lf 3457321)))) (node (node (node (lf 1006706695) (lf 3244381) (lf 882806689282687032) (lf 1006706695)) (node (lf 1008894837687255184) (lf 900815593455075356) (lf 1008894837687255184) (lf 1008894837687255184)) (node (lf 121509793800333) (lf 8855446079352376918102) (lf 121509793800333) (lf 121509793800333)) (node (lf 16846315699) (lf 882780301003620360) (lf 16846315699) (lf 16846315699))) (node (node (lf 9887580933094851559428) (lf 112160655302684) (lf 107759119499332) (lf 9887580933094851559428)) (node (lf 8781505959233624260750) (lf 131948912050216) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 103367511432038389123694614) (lf 1004400584578973734) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 68727732084845) (lf 891789699818504204) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 15944596496403) (lf 1008916277358231568) (lf 15944596496403) (lf 15944596496403)) (node (lf 66524279136281) (lf 1080983764853276716) (lf 66524279136281) (lf 66524279136281)) (node (lf 9298167940976811278492) (lf 14966816876) (lf 9298167940976811278492) (lf 9298167940976811278492)) (node (lf 3350935) (lf 765703201487142950) (lf 3350935) (lf 3350935))) (node (node (lf 14698373275) (lf 8855256894083166552088) (lf 14698373275) (lf 14698373275)) (node (lf 178125514752004) (lf 1117012562409111616) (lf 178125514752004) (lf 178125514752004)) (node (lf 66527500738601) (lf 122610311299164) (lf 66527500738601) (lf 66527500738601)) (node (lf 3309875) (lf 882798992432857130) (lf 3309875) (lf 3309875)))) (node (node (node (lf 7305658333200028598407) (lf 3178857) (lf 945857084602859576) (lf 7305658333200028598407)) (node (lf 88859811084653856798556166) (lf 981894680399265820) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 100949364644900102929432590) (lf 882780300131205128) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 8121147447) (lf 882782497342128140) (lf 8121147447) (lf 8121147447))) (node (node (lf 918820095555379332) (lf 131954818023491) (lf 7785480272) (lf 918820095555379332)) (node (lf 102816485367955) (lf 1117005965339246632) (lf 102816485367955) (lf 102816485367955)) (node (lf 1549304248956297240) (lf 1004403883382341674) (lf 1549304248956297240) (lf 1549304248956297240)) (node (lf 1007735) (lf 91267250044948) (lf 1007735) (lf 1007735))) (node (node (lf 5838659603) (lf 9150666003643397701648) (lf 5838659603) (lf 5838659603)) (node (lf 136351858475188) (lf 1080962874132135988) (lf 136351858475188) (lf 136351858475188)) (node (lf 106390194929471084095537184) (lf 107759388057668) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 3440913) (lf 828753598686363686) (lf 3440913) (lf 3440913))) (node (node (lf 103914654638221) (lf 963880281621315608) (lf 103914654638221) (lf 103914654638221)) (node (lf 47834057990151) (lf 1080977173689270350) (lf 47834057990151) (lf 47834057990151)) (node (lf 16040943787) (lf 630578721601978376) (lf 16040943787) (lf 16040943787)) (node (lf 3473729) (lf 93466273841194) (lf 3473729) (lf 3473729))))) (node (node (node (node (lf 90119) (lf 3490127) (lf 882803390747803698) (lf 90119)) (node (lf 1564833) (lf 9150566928849641881624) (lf 1564833) (lf 1564833)) (node (lf 13490503876) (lf 1008919579919646798) (lf 13490503876) (lf 13490503876)) (node (lf 16175194343) (lf 765686710423339016) (lf 16175194343) (lf 16175194343))) (node (node (lf 900799099506311300) (lf 3195253) (lf 108864268501062) (lf 900799099506311300)) (node (lf 32438613270539) (lf 13690568744) (lf 32438613270539) (lf 32438613270539)) (node (lf 63228026183699) (lf 1004423672578670604) (lf 63228026183699) (lf 63228026183699)) (node (lf 70926621024345) (lf 846774595876175884) (lf 70926621024345) (lf 70926621024345))) (node (node (lf 44531361898505) (lf 918820095554453520) (lf 44531361898505) (lf 44531361898505)) (node (lf 1499191) (lf 1080963973643681836) (lf 1499191) (lf 1499191)) (node (lf 9224371956933029609626) (lf 882806686598291512) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 2105473) (lf 101162854842388) (lf 2105473) (lf 2105473))) (node (node (lf 48932092846089) (lf 981868287690604568) (lf 48932092846089) (lf 48932092846089)) (node (lf 139100906021045) (lf 9150512902146787754038) (lf 139100906021045) (lf 139100906021045)) (node (lf 1990887) (lf 122609103437898) (lf 1990887) (lf 1990887)) (node (lf 3359007) (lf 91267250618406) (lf 3359007) (lf 3359007)))) (node (node (node (lf 1409359877) (lf 3539287) (lf 103366441697336) (lf 1409359877)) (node (lf 2214797329) (lf 810733698323677212) (lf 2214797329) (lf 2214797329)) (node (lf 129206375243915) (lf 1135043459230433400) (lf 129206375243915) (lf 129206375243915)) (node (lf 1990771) (lf 882808890184990728) (lf 1990771) (lf 1990771))) (node (node (lf 13624254603) (lf 3506557) (lf 120958896373852) (lf 13624254603)) (node (lf 164933992292364) (lf 112162400288808) (lf 164933992292364) (lf 164933992292364)) (node (lf 1720516) (lf 14965932052) (lf 1720516) (lf 1720516)) (node (lf 8255266907) (lf 103363488907276) (lf 8255266907) (lf 8255266907))) (node (node (lf 3422724115) (lf 900818891184701456) (lf 3422724115) (lf 3422724115)) (node (lf 9076653869361651826838) (lf 138551887888428) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 14832853149) (lf 122607895478328) (lf 14832853149) (lf 14832853149)) (node (lf 17248952545) (lf 7248412692) (lf 17248952545) (lf 17248952545))) (node (node (lf 3959660571) (lf 6715425574329711493144) (lf 3959660571) (lf 3959660571)) (node (lf 11806492703664705568800) (lf 131954818023488) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 7047274535) (lf 115455701016658) (lf 7047274535) (lf 7047274535)) (node (lf 3375405) (lf 828755797709619242) (lf 3375405) (lf 3375405)))) (node (node (node (lf 4764852231) (lf 3375457) (lf 891813888269008952) (lf 4764852231)) (node (lf 15369412741) (lf 819740898383806492) (lf 15369412741) (lf 15369412741)) (node (lf 120960038027404) (lf 9298276025712291807322) (lf 120960038027404) (lf 120960038027404)) (node (lf 68727597867109) (lf 909801898767892488) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 9887652997286160605188) (lf 4295295011) (lf 107759119564868) (lf 9887652997286160605188)) (node (lf 16107552912) (lf 113263120072744) (lf 16107552912) (lf 16107552912)) (node (lf 999917328870719638) (lf 1004411579695415334) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 14020102025499227619436) (lf 76971720179724) (lf 14020102025499227619436) (lf 14020102025499227619436))) (node (node (lf 29138736029701) (lf 963882480107700240) (lf 29138736029701) (lf 29138736029701)) (node (lf 31339638497305) (lf 1117024657037197356) (lf 31339638497305) (lf 31339638497305)) (node (lf 778327) (lf 909834883244310596) (lf 778327) (lf 778327)) (node (lf 3211529) (lf 6789203551122010554406) (lf 3211529) (lf 3211529))) (node (node (lf 51129237069845) (lf 9150422813661565763608) (lf 51129237069845) (lf 51129237069845)) (node (lf 13758963909) (lf 1117024657037197376) (lf 13758963909) (lf 13758963909)) (node (lf 13282160193960349040680) (lf 14966227048) (lf 13282160193960349040680) (lf 13282160193960349040680)) (node (lf 3473719) (lf 891806191687614506) (lf 3473719) (lf 3473719)))) (node (node (node (lf 22541129293829) (lf 3342697) (lf 101162855104568) (lf 22541129293829)) (node (lf 127005875364007) (lf 1135017067730141212) (lf 127005875364007) (lf 127005875364007)) (node (lf 1071978770998051014) (lf 1004423672310235144) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 16712130803) (lf 76973598736396) (lf 16712130803) (lf 16712130803))) (node (node (lf 5301739535) (lf 136353133035555) (lf 7785513064) (lf 5301739535)) (node (lf 133602945163411) (lf 1080983764853276712) (lf 133602945163411) (lf 133602945163411)) (node (lf 67626206978123) (lf 1004423674591936554) (lf 67626206978123) (lf 67626206978123)) (node (lf 115457138689183988937637950) (lf 93464394285076) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 10268893319) (lf 702645109048705048) (lf 10268893319) (lf 10268893319)) (node (lf 1531963) (lf 1080973873812209716) (lf 1531963) (lf 1531963)) (node (lf 123709958095008) (lf 122608834707526) (lf 123709958095008) (lf 123709958095008)) (node (lf 3178773) (lf 103365233737766) (lf 3178773) (lf 3178773))) (node (node (lf 990879889489084556) (lf 1135017067461705752) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 12027736550504384708614) (lf 1008923977697722454) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 68727060930667) (lf 74772159561736) (lf 68727060930667) (lf 68727060930667)) (node (lf 3178821) (lf 7748461271151486107698) (lf 3178821) (lf 3178821))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3244369) (lf 97863783284786) (lf 77978150488493595035746308)) (node (lf 1564827) (lf 9298167903037351002136) (lf 1564827) (lf 1564827)) (node (lf 13490503816) (lf 1008923977966157910) (lf 13490503816) (lf 13490503816)) (node (lf 16040911055) (lf 801715505831755784) (lf 16040911055) (lf 16040911055))) (node (node (lf 1138699) (lf 3252619) (lf 111063291756618) (lf 1138699)) (node (lf 90068884532267569981440010) (lf 131948911886376) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 12470512453668770955282) (lf 122606686879764) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 17181909238) (lf 846777894411108364) (lf 17181909238) (lf 17181909238))) (node (node (lf 10035389081661512728588) (lf 79169132494864) (lf 10035389081661512728588) (lf 10035389081661512728588)) (node (lf 93696104730989123407757334) (lf 13690732588) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 53332555816989) (lf 101160438980664) (lf 53332555816989) (lf 53332555816989)) (node (lf 8658067521) (lf 12617121812) (lf 8658067521) (lf 8658067521))) (node (node (lf 84628054252200188107210760) (lf 1134990677302902808) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 138551150198964) (lf 1116994970222854202) (lf 138551150198964) (lf 138551150198964)) (node (lf 1876069) (lf 14965997648) (lf 1876069) (lf 1876069)) (node (lf 3490079) (lf 7453286339975785627690) (lf 3490079) (lf 3490079)))) (node (node (node (lf 4630683653) (lf 3277145) (lf 103366441926712) (lf 4630683653)) (node (lf 6509830161) (lf 112160655376412) (lf 6509830161) (lf 6509830161)) (node (lf 8634058124478226456770) (lf 8265123242996786741326) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 7852679219) (lf 945859284968292360) (lf 7852679219) (lf 7852679219))) (node (node (lf 13624369291) (lf 3408255) (lf 12617416808) (lf 13624369291)) (node (lf 11142328850567594819598) (lf 109963645501480) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 48934106587207) (lf 6980100116) (lf 48934106587207) (lf 48934106587207)) (node (lf 16980599019) (lf 103363489136652) (lf 16980599019) (lf 16980599019))) (node (node (lf 5570256915) (lf 900822189719633936) (lf 5570256915) (lf 5570256915)) (node (lf 31339772813353) (lf 131955086458924) (lf 31339772813353) (lf 31339772813353)) (node (lf 15101305037) (lf 12617244752) (lf 15101305037) (lf 15101305037)) (node (lf 3195139) (lf 7248609300) (lf 3195139) (lf 3195139))) (node (node (lf 10537361555) (lf 8043591147639215128600) (lf 10537361555) (lf 10537361555)) (node (lf 614467) (lf 119860458373184) (lf 614467) (lf 614467)) (node (lf 16577781959) (lf 120952655151192) (lf 16577781959) (lf 16577781959)) (node (lf 3506477) (lf 103365502173226) (lf 3506477) (lf 3506477)))) (node (node (node (lf 10134560903) (lf 3490145) (lf 909828285704781880) (lf 10134560903)) (node (lf 15302295684) (lf 918836589034422300) (lf 15302295684) (lf 15302295684)) (node (lf 44535523139655) (lf 122606687084582) (lf 44535523139655) (lf 44535523139655)) (node (lf 112434676557187077582389300) (lf 74773770731528) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 86321394720901) (lf 112162266054691) (lf 107759925002308) (lf 86321394720901)) (node (lf 32439284441139) (lf 136352864600104) (lf 32439284441139) (lf 32439284441139)) (node (lf 66526963769431) (lf 122606687289382) (lf 66526963769431) (lf 66526963769431)) (node (lf 139105067049149) (lf 76973599293452) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 10182836931262867980292) (lf 1117004867438575632) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 66524816023593) (lf 1080973873409556526) (lf 66524816023593) (lf 66524816023593)) (node (lf 1827031) (lf 1004418178778546244) (lf 1827031) (lf 1827031)) (node (lf 3178765) (lf 846777896155938854) (lf 3178765) (lf 3178765))) (node (node (lf 85837127537679366701088780) (lf 963853888912883736) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 13490495621) (lf 119860459274330) (lf 13490495621) (lf 13490495621)) (node (lf 1925227) (lf 6272523563778688778248) (lf 1925227) (lf 1925227)) (node (lf 3391803) (lf 909820590197129258) (lf 3391803) (lf 3391803)))) (node (node (node (lf 9740061023700435124228) (lf 3260781) (lf 891820490975920196) (lf 9740061023700435124228)) (node (lf 126455515504774) (lf 1008918477186793500) (lf 126455515504774) (lf 126455515504774)) (node (lf 8781650092016033906830) (lf 74774576095240) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16577880279) (lf 7231871351402665394188) (lf 16577880279) (lf 16577880279))) (node (node (lf 9731956875) (lf 1008926176385433690) (lf 9731956875) (lf 9731956875)) (node (lf 1089973376486105234) (lf 1117024657037197352) (lf 1089973376486105234) (lf 1089973376486105234)) (node (lf 104576584825608357357895706) (lf 1004403883919212594) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 2105567) (lf 103366038798356) (lf 2105567) (lf 2105567))) (node (node (lf 14429642899) (lf 8264843990133075312664) (lf 14429642899) (lf 14429642899)) (node (lf 103916399648939) (lf 927841584031465526) (lf 103916399648939) (lf 103916399648939)) (node (lf 843877) (lf 108858631249990) (lf 843877) (lf 843877)) (node (lf 3293461) (lf 103365233967142) (lf 3293461) (lf 3293461))) (node (node (lf 990895282853224588) (lf 1008918476918358040) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 127008023060679) (lf 1008926176720978010) (lf 127008023060679) (lf 127008023060679)) (node (lf 68727060930605) (lf 6789149491433807593480) (lf 68727060930605) (lf 68727060930605)) (node (lf 3293509) (lf 828760195756130354) (lf 3293509) (lf 3293509))))) (node (node (node (node (lf 1597573) (lf 3195219) (lf 97863783350322) (lf 1597573)) (node (lf 1564815) (lf 819740897712603164) (lf 1564815) (lf 1564815)) (node (lf 12175256455500754599946) (lf 1080983771027472474) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 62129856946281) (lf 7231952413996934955016) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 5033271307) (lf 3473785) (lf 12617351248) (lf 5033271307)) (node (lf 128655344124075) (lf 112161863352360) (lf 128655344124075) (lf 128655344124075)) (node (lf 16309248211) (lf 12616982548) (lf 16309248211) (lf 16309248211)) (node (lf 140754200477880) (lf 828739302619283468) (lf 140754200477880) (lf 140754200477880))) (node (node (lf 88520417976457) (lf 1116971880478474256) (lf 88520417976457) (lf 88520417976457)) (node (lf 101717107859607) (lf 138546787123244) (lf 101717107859607) (lf 101717107859607)) (node (lf 1567305453124927516) (lf 101160975851576) (lf 1567305453124927516) (lf 1567305453124927516)) (node (lf 8657969249) (lf 12617351188) (lf 8657969249) (lf 8657969249))) (node (node (lf 828750302635278472) (lf 112160386940952) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 516155) (lf 1008916280176803898) (lf 516155) (lf 516155)) (node (lf 7852630117) (lf 14966128720) (lf 7852630117) (lf 7852630117)) (node (lf 3227943) (lf 846777896424374314) (lf 3227943) (lf 3227943)))) (node (node (node (lf 1155205) (lf 3440987) (lf 882806687403638840) (lf 1155205)) (node (lf 15100813469) (lf 1008892084880769052) (lf 15100813469) (lf 15100813469)) (node (lf 8634058124478159274122) (lf 8265123247394833252438) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 7718199347) (lf 103363220701192) (lf 7718199347) (lf 7718199347))) (node (node (lf 15944059559947) (lf 112160386867224) (lf 909834883848290372) (lf 15944059559947)) (node (lf 11745419407) (lf 113254932676648) (lf 11745419407) (lf 11745419407)) (node (lf 103367511432038939215151174) (lf 12818743316) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 16846315707) (lf 882782499758440460) (lf 16846315707) (lf 16846315707))) (node (node (lf 12013756563) (lf 1116971880478670864) (lf 12013756563) (lf 12013756563)) (node (lf 35737953558553) (lf 1117005965339246636) (lf 35737953558553) (lf 35737953558553)) (node (lf 139103322218653) (lf 122610311987292) (lf 139103322218653) (lf 139103322218653)) (node (lf 3260675) (lf 846770199574429734) (lf 3260675) (lf 3260675))) (node (node (lf 12550627475) (lf 900819991233216536) (lf 12550627475) (lf 12550627475)) (node (lf 1663171) (lf 138552156323904) (lf 1663171) (lf 1663171)) (node (lf 62129454243881) (lf 14966161496) (lf 62129454243881) (lf 62129454243881)) (node (lf 3162419) (lf 103365502468138) (lf 3162419) (lf 3162419)))) (node (node (node (lf 13355835527) (lf 3195235) (lf 101162049732664) (lf 13355835527)) (node (lf 30239321546759) (lf 1116978477548437532) (lf 30239321546759) (lf 30239321546759)) (node (lf 61028197556295) (lf 1004403881100640264) (lf 61028197556295) (lf 61028197556295)) (node (lf 13724936103172250566708) (lf 74774576168968) (lf 13724936103172250566708) (lf 13724936103172250566708))) (node (node (lf 702640716170477700) (lf 117661166649379) (lf 6980042832) (lf 702640716170477700)) (node (lf 92487031319405306755432466) (lf 131955086458920) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 1549304248956297302) (lf 122606687453222) (lf 1549304248956297302) (lf 1549304248956297302)) (node (lf 1153060609606779068) (lf 828753594659684372) (lf 1153060609606779068) (lf 1153060609606779068))) (node (node (lf 1677910023) (lf 8265105194513416765456) (lf 1677910023) (lf 1677910023)) (node (lf 136901614297269) (lf 109963242897460) (lf 136901614297269) (lf 136901614297269)) (node (lf 70925010313305) (lf 1004423676336767044) (lf 70925010313305) (lf 70925010313305)) (node (lf 3293453) (lf 828753596270444582) (lf 3293453) (lf 3293453))) (node (node (lf 10478164982626875768844) (lf 1116976278525181976) (lf 10478164982626875768844) (lf 10478164982626875768844)) (node (lf 15369543813) (lf 138552156946556) (lf 15369543813) (lf 15369543813)) (node (lf 7315742763) (lf 7305541231908302716936) (lf 7315742763) (lf 7315742763)) (node (lf 3350935) (lf 93465736773674) (lf 3350935) (lf 3350935)))) (node (node (node (lf 84122371432583) (lf 3285391) (lf 990899682778251332) (lf 84122371432583)) (node (lf 57727112241161) (lf 9298239962830412316700) (lf 57727112241161) (lf 57727112241161)) (node (lf 62128917192721) (lf 860288693293219852) (lf 62128917192721) (lf 62128917192721)) (node (lf 16577650871) (lf 747674510937079820) (lf 16577650871) (lf 16577650871))) (node (node (lf 11745222795) (lf 918817896531165200) (lf 11745222795) (lf 11745222795)) (node (lf 64325255864371) (lf 112161863352364) (lf 64325255864371) (lf 64325255864371)) (node (lf 121510733439131) (lf 97862910869554) (lf 121510733439131) (lf 121510733439131)) (node (lf 2056415) (lf 891813885987192852) (lf 2056415) (lf 2056415))) (node (node (lf 7896026202252887867526) (lf 810731499300388888) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 138001394393259) (lf 112163609296950) (lf 138001394393259) (lf 138001394393259)) (node (lf 942187) (lf 108859436556358) (lf 942187) (lf 942187)) (node (lf 3424537) (lf 882796793678037030) (lf 3424537) (lf 3424537))) (node (node (lf 778273) (lf 7896134288639582126104) (lf 778273) (lf 778273)) (node (lf 118211393151111) (lf 1080987069293920352) (lf 118211393151111) (lf 118211393151111)) (node (lf 1957999) (lf 747672312182259720) (lf 1957999) (lf 1957999)) (node (lf 3227975) (lf 103366039044146) (lf 3227975) (lf 3227975)))))) (node (node (node (node (node (lf 155653) (lf 3342667) (lf 103366039273522) (lf 155653)) (node (lf 1319067) (lf 9150548914451132366872) (lf 1319067) (lf 1319067)) (node (lf 8486466154191170060422) (lf 1135043458961997944) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7449731119) (lf 7453250292487068925960) (lf 7449731119) (lf 7449731119))) (node (node (lf 110511187370117) (lf 3506545) (lf 108864268337222) (lf 110511187370117)) (node (lf 1333122668064743432) (lf 102258474057768) (lf 1333122668064743432) (lf 1333122668064743432)) (node (lf 1728595) (lf 76972189941772) (lf 1728595) (lf 1728595)) (node (lf 66528306077785) (lf 7453250294686092181516) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 1187857) (lf 702640709660016656) (lf 1187857) (lf 1187857)) (node (lf 12685058227) (lf 100059853537324) (lf 12685058227) (lf 12685058227)) (node (lf 9224371956933029675210) (lf 122607492759602) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 1958111) (lf 990893079265738772) (lf 1958111) (lf 1958111))) (node (node (lf 31337759285257) (lf 112160386908184) (lf 31337759285257) (lf 31337759285257)) (node (lf 9224227824150619963546) (lf 927853685638807606) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1990885) (lf 122609103339594) (lf 1990885) (lf 1990885)) (node (lf 3440925) (lf 91267250389030) (lf 3440925) (lf 3440925)))) (node (node (node (lf 873778601320824964) (lf 3359063) (lf 882808893406216248) (lf 873778601320824964)) (node (lf 2214830097) (lf 1080949679992406044) (lf 2214830097) (lf 2214830097)) (node (lf 129206509478091) (lf 1135030265090900064) (lf 129206509478091) (lf 129206509478091)) (node (lf 13577380161132323242064) (lf 828737105206640648) (lf 13577380161132323242064) (lf 13577380161132323242064))) (node (node (lf 9597722763) (lf 3375485) (lf 12617318488) (lf 9597722763)) (node (lf 164929764409356) (lf 1080962874132037672) (lf 164929764409356) (lf 164929764409356)) (node (lf 14765670596) (lf 122608834625556) (lf 14765670596) (lf 14765670596)) (node (lf 8389615707) (lf 882808890453426188) (lf 8389615707) (lf 8389615707))) (node (node (lf 1204243) (lf 1080943082922672144) (lf 1204243) (lf 1204243)) (node (lf 7010591510958326464662) (lf 123158724870188) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 123709890977949) (lf 122607895380024) (lf 123709890977949) (lf 123709890977949)) (node (lf 17249050849) (lf 108859436351508) (lf 17249050849) (lf 17249050849))) (node (node (lf 101165808427144) (lf 783709902341521432) (lf 101165808427144) (lf 101165808427144)) (node (lf 1564847) (lf 13691846720) (lf 1564847) (lf 1564847)) (node (lf 7449944167) (lf 14966227024) (lf 7449944167) (lf 7449944167)) (node (lf 3162411) (lf 828755795830571050) (lf 3162411) (lf 3162411)))) (node (node (node (lf 2617319431) (lf 3277149) (lf 882806689819557944) (lf 2617319431)) (node (lf 319523) (lf 918829991964557340) (lf 319523) (lf 319523)) (node (lf 120960038027460) (lf 9298167937122211463254) (lf 120960038027460) (lf 120960038027460)) (node (lf 16309182643) (lf 891787499989942280) (lf 16309182643) (lf 16309182643))) (node (node (lf 9887652990688889487364) (lf 112160655564828) (lf 107759387934788) (lf 9887652990688889487364)) (node (lf 16174669969) (lf 136347495432232) (lf 16174669969) (lf 16174669969)) (node (lf 135804116164807) (lf 828753595129593894) (lf 135804116164807) (lf 135804116164807)) (node (lf 68727732084829) (lf 909804095912099852) (lf 68727732084829) (lf 68727732084829))) (node (node (lf 29139004465171) (lf 1080973871396290576) (lf 29139004465171) (lf 29139004465171)) (node (lf 35737953542185) (lf 1135026961187029036) (lf 35737953542185) (lf 35737953542185)) (node (lf 1826911) (lf 14966816884) (lf 1826911) (lf 1826911)) (node (lf 3449251) (lf 765703203097755686) (lf 3449251) (lf 3449251))) (node (node (lf 8043618171440365453450) (lf 9150404799263056248856) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 1459221259480481796) (lf 1080987063388209216) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 66528037642281) (lf 120953527591004) (lf 66528037642281) (lf 66528037642281)) (node (lf 3326259) (lf 882798992701292586) (lf 3326259) (lf 3326259)))) (node (node (node (lf 1122313) (lf 3211625) (lf 990893079266000952) (lf 1122313)) (node (lf 88859811120682653817520134) (lf 1008916278163537948) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 100949364644899552838074382) (lf 1004411577682149384) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 7986896983) (lf 76971182817292) (lf 7986896983) (lf 7986896983))) (node (node (lf 1171471) (lf 123158993305635) (lf 7785513040) (lf 1171471)) (node (lf 133603213615283) (lf 1008923970718318632) (lf 133603213615283) (lf 133603213615283)) (node (lf 1794139) (lf 122608164356138) (lf 1794139) (lf 1794139)) (node (lf 1007727) (lf 828755793682972692) (lf 1007727) (lf 1007727))) (node (node (lf 5838659591) (lf 9298275985030361579536) (lf 5838659591) (lf 5838659591)) (node (lf 1116994424628740248) (lf 112163609280564) (lf 1116994424628740248) (lf 1116994424628740248)) (node (lf 106390194929471084095471648) (lf 122608700719172) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 3457297) (lf 882808892198256678) (lf 3457297) (lf 3457297))) (node (node (lf 121506840682637) (lf 1008916277895102488) (lf 121506840682637) (lf 121506840682637)) (node (lf 12027736550504854511682) (lf 1117005970708299854) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 16846250187) (lf 630578721870413832) (lf 16846250187) (lf 16846250187)) (node (lf 3506497) (lf 7231952437086679138354) (lf 3506497) (lf 3506497))))) (node (node (node (node (lf 155655) (lf 3539279) (lf 882803391284674610) (lf 155655)) (node (lf 1826977) (lf 9298140881439586730008) (lf 1826977) (lf 1826977)) (node (lf 110514207752328) (lf 1080977173957705806) (lf 110514207752328) (lf 110514207752328)) (node (lf 16175194319) (lf 765686710691774472) (lf 16175194319) (lf 16175194319))) (node (node (lf 900803497552822404) (lf 3228021) (lf 108864268566598) (lf 900803497552822404)) (node (lf 58827831877675) (lf 113254932512808) (lf 58827831877675) (lf 58827831877675)) (node (lf 12470512453668972421186) (lf 122604942589964) (lf 12470512453668972421186) (lf 12470512453668972421186)) (node (lf 66527500640313) (lf 801717704855011340) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 18143082815497) (lf 8264843985735028801552) (lf 18143082815497) (lf 18143082815497)) (node (lf 31339772796967) (lf 1116992771199516716) (lf 31339772796967) (lf 31339772796967)) (node (lf 9224371956382669815962) (lf 1004410481391730744) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 8658067577) (lf 107764756545556) (lf 8658067577) (lf 8658067577))) (node (node (lf 84626873552489231146975240) (lf 1008889885857480728) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 139100906021021) (lf 8265105215404137693238) (lf 139100906021021) (lf 139100906021021)) (node (lf 1990891) (lf 115455096930384) (lf 1990891) (lf 1990891)) (node (lf 3408159) (lf 6789203553321033809962) (lf 3408159) (lf 3408159)))) (node (node (node (lf 4630585349) (lf 3178841) (lf 103366441762872) (lf 4630585349)) (node (lf 4362346521) (lf 819740897712635932) (lf 4362346521) (lf 4362346521)) (node (lf 129207314800843) (lf 8265105228598277226574) (lf 129207314800843) (lf 129207314800843)) (node (lf 7986913395) (lf 891816089439748104) (lf 7986913395) (lf 7986913395))) (node (node (lf 11476787339) (lf 3539325) (lf 120958896406620) (lf 11476787339)) (node (lf 1433647) (lf 1080963973643681832) (lf 1433647) (lf 1433647)) (node (lf 14765670596) (lf 122609640030228) (lf 14765670596) (lf 14765670596)) (node (lf 8255266875) (lf 103363488972812) (lf 8255266875) (lf 8255266875))) (node (node (lf 5570207763) (lf 819734301314039824) (lf 5570207763) (lf 5570207763)) (node (lf 9076653868811560468630) (lf 113263388508204) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 139103053766861) (lf 122608701374532) (lf 139103053766861) (lf 139103053766861)) (node (lf 1157563659344281824) (lf 7785283604) (lf 1157563659344281824) (lf 1157563659344281824))) (node (node (lf 6107144219) (lf 810731500105793560) (lf 6107144219) (lf 6107144219)) (node (lf 1441222253865320480) (lf 136352864600128) (lf 1441222253865320480) (lf 1441222253865320480)) (node (lf 6912794663) (lf 122609640210514) (lf 6912794663) (lf 6912794663)) (node (lf 3391789) (lf 882808892466692138) (lf 3391789) (lf 3391789)))) (node (node (node (lf 4764917767) (lf 3408225) (lf 891813888537444408) (lf 4764917767)) (node (lf 1474692) (lf 918834390011133980) (lf 1474692) (lf 1474692)) (node (lf 990904631520952460) (lf 9150666047623862812768) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 68727597867061) (lf 74773770665992) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 86321394720907) (lf 4496818216) (lf 107759388000324) (lf 86321394720907)) (node (lf 16107552912) (lf 119860189937704) (lf 16107552912) (lf 16107552912)) (node (lf 1108007568553951382) (lf 1004413778718703654) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 14020102025499227619420) (lf 76972793921548) (lf 14020102025499227619420) (lf 14020102025499227619420))) (node (node (lf 10182728842672787832836) (lf 981896878617214992) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 66524279119913) (lf 1135039055815114796) (lf 66524279119913) (lf 66524279119913)) (node (lf 778319) (lf 107758515519556) (lf 778319) (lf 778319)) (node (lf 3227913) (lf 846774597621006374) (lf 3227913) (lf 3227913))) (node (node (lf 18143888187405) (lf 109961363849240) (lf 18143888187405) (lf 18143888187405)) (node (lf 125907840344261) (lf 1135043453861691456) (lf 125907840344261) (lf 125907840344261)) (node (lf 13282196222757368004648) (lf 14966227052) (lf 13282196222757368004648) (lf 13282196222757368004648)) (node (lf 3506487) (lf 891806191956049962) (lf 3506487) (lf 3506487)))) (node (node (node (lf 22541666230281) (lf 3178861) (lf 101162318364728) (lf 22541666230281)) (node (lf 127005875298439) (lf 927853683893977116) (lf 127005875298439) (lf 127005875298439)) (node (lf 999912930287337614) (lf 74773770788872) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 16712130791) (lf 6272640659568023879692) (lf 16712130791) (lf 16712130791))) (node (node (lf 5301723147) (lf 138552156323875) (lf 5301723147) (lf 5301723147)) (node (lf 837769598330101906) (lf 1117012562409111592) (lf 837769598330101906) (lf 837769598330101906)) (node (lf 51133398212635) (lf 122606955855914) (lf 51133398212635) (lf 51133398212635)) (node (lf 2105595) (lf 93465468026900) (lf 2105595) (lf 2105595))) (node (node (lf 12282175639) (lf 900805697581842456) (lf 12282175639) (lf 12282175639)) (node (lf 32439015923739) (lf 1117002670831239220) (lf 32439015923739) (lf 32439015923739)) (node (lf 1153045214564941984) (lf 1004418178912763974) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 3195157) (lf 103365233803302) (lf 3195157) (lf 3195157))) (node (node (lf 990895282853224602) (lf 927853683625541656) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 118211393167559) (lf 1080981571735781462) (lf 118211393167559) (lf 118211393167559)) (node (lf 62129722712109) (lf 74774038609928) (lf 62129722712109) (lf 62129722712109)) (node (lf 3195205) (lf 828760193877082162) (lf 3195205) (lf 3195205))))) (node (node (node (node (lf 1106053) (lf 3260753) (lf 97864320155698) (lf 1106053)) (node (lf 1826971) (lf 9150666008041444212760) (lf 1826971) (lf 1826971)) (node (lf 13490487432) (lf 1080981572004216918) (lf 13490487432) (lf 13490487432)) (node (lf 16040714415) (lf 801715507710803976) (lf 16040714415) (lf 16040714415))) (node (node (lf 1006739467) (lf 3375481) (lf 111063291822154) (lf 1006739467)) (node (lf 102816082649227) (lf 136347495268392) (lf 102816082649227) (lf 102816082649227)) (node (lf 14698602707) (lf 122606955347988) (lf 14698602707) (lf 14698602707)) (node (lf 140754200477880) (lf 7231952416195958210572) (lf 140754200477880) (lf 140754200477880))) (node (node (lf 10035389081661512728584) (lf 109960826781712) (lf 10035389081661512728584) (lf 10035389081661512728584)) (node (lf 101717107957927) (lf 119852807749676) (lf 101717107957927) (lf 101717107957927)) (node (lf 68725718605853) (lf 101161445752888) (lf 68725718605853) (lf 68725718605853)) (node (lf 8658034801) (lf 12617187348) (lf 8658034801) (lf 8658034801))) (node (node (lf 84628054252200188107194376) (lf 810731499300421656) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 138551150198940) (lf 112163609329722) (lf 138551150198940) (lf 138551150198940)) (node (lf 7315726437) (lf 120952655151184) (lf 7315726437) (lf 7315726437)) (node (lf 3522847) (lf 801734197529428010) (lf 3522847) (lf 3522847)))) (node (node (node (lf 9463472261) (lf 3342681) (lf 103366441992248) (lf 9463472261)) (node (lf 6510092321) (lf 927827290380140572) (lf 6510092321) (lf 6510092321)) (node (lf 8043708269824413548682) (lf 9150593980134220103758) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 7986896979) (lf 103363220537352) (lf 7986896979) (lf 7986896979))) (node (node (lf 13624500363) (lf 3506559) (lf 12617416812) (lf 13624500363)) (node (lf 11745452199) (lf 1116994970222805032) (lf 11745452199) (lf 11745452199)) (node (lf 48934106587159) (lf 14966128660) (lf 48934106587159) (lf 48934106587159)) (node (lf 16980599003) (lf 103363489202188) (lf 16980599003) (lf 16980599003))) (node (node (lf 5570453523) (lf 109960826978320) (lf 5570453523) (lf 5570453523)) (node (lf 31339772813337) (lf 136353133035564) (lf 31339772813337) (lf 31339772813337)) (node (lf 16980386013) (lf 122609640898642) (lf 16980386013) (lf 16980386013)) (node (lf 3219847) (lf 7785480212) (lf 3219847) (lf 3219847))) (node (node (lf 10537361547) (lf 8264952076524132401176) (lf 10537361547) (lf 10537361547)) (node (lf 680003) (lf 123158993305664) (lf 680003) (lf 680003)) (node (lf 16577781927) (lf 6980100184) (lf 16577781927) (lf 16577781927)) (node (lf 3359023) (lf 103365502238762) (lf 3359023) (lf 3359023)))) (node (node (node (lf 11208302727) (lf 3514795) (lf 909828286778523704) (lf 11208302727)) (node (lf 15302295684) (lf 109961632284700) (lf 15302295684) (lf 15302295684)) (node (lf 44535523139599) (lf 14966128703) (lf 44535523139599) (lf 44535523139599)) (node (lf 13724936103172250681396) (lf 74774039166984) (lf 13724936103172250681396) (lf 13724936103172250681396))) (node (node (lf 112709673787525) (lf 13690732579) (lf 107759925035076) (lf 112709673787525)) (node (lf 30240126951443) (lf 138551887888424) (lf 30240126951443) (lf 30240126951443)) (node (lf 53332287348761) (lf 1004423674323501094) (lf 53332287348761) (lf 53332287348761)) (node (lf 141304224522429) (lf 990868891083964428) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 10182836931263069331460) (lf 1135019265948090384) (lf 10182836931263069331460) (lf 10182836931263069331460)) (node (lf 66524816023577) (lf 1117002670428586030) (lf 66524816023577) (lf 66524816023577)) (node (lf 1827023) (lf 107758515585092) (lf 1827023) (lf 1827023)) (node (lf 3195149) (lf 7231952430489609371686) (lf 3195149) (lf 3195149))) (node (node (lf 10478164982626875818004) (lf 981868287690801176) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 15369609413) (lf 123158994157664) (lf 15369609413) (lf 15369609413)) (node (lf 7449976939) (lf 6789032397843495747592) (lf 7449976939) (lf 7449976939)) (node (lf 3440955) (lf 909820590465564714) (lf 3440955) (lf 3440955)))) (node (node (node (lf 9740061028098481635332) (lf 3309933) (lf 909834889485434948) (lf 9740061028098481635332)) (node (lf 126456052375686) (lf 1080976071224852508) (lf 126456052375686) (lf 126456052375686)) (node (lf 62128917192783) (lf 122604674252808) (lf 62128917192783) (lf 62128917192783)) (node (lf 16577880247) (lf 7305658327697637818380) (lf 16577880247) (lf 16577880247))) (node (node (lf 9731956871) (lf 6715299469142098378768) (lf 9731956871) (lf 9731956871)) (node (lf 1089973376620322962) (lf 1135039055815114792) (lf 1089973376620322962) (lf 1089973376620322962)) (node (lf 104576584825607806998102042) (lf 122608164421682) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 2105535) (lf 97864319909908) (lf 2105535) (lf 2105535))) (node (node (lf 12282159239) (lf 9150287705672744402968) (lf 12282159239) (lf 12282159239)) (node (lf 103916399648923) (lf 1008906378532094006) (lf 103916399648923) (lf 103916399648923)) (node (lf 942181) (lf 122608834904134) (lf 942181) (lf 942181)) (node (lf 3326229) (lf 103365234032678) (lf 3326229) (lf 3326229))) (node (node (lf 270363) (lf 1080976070956417048) (lf 270363) (lf 270363)) (node (lf 118210990497927) (lf 1080983770759037018) (lf 118210990497927) (lf 118210990497927)) (node (lf 13429788193594314408036) (lf 846767998537875464) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3342661) (lf 882808893003563058) (lf 3342661) (lf 3342661))))) (node (node (node (node (lf 1138823) (lf 3227987) (lf 97864320221234) (lf 1138823)) (node (lf 1826959) (lf 85766202261532) (lf 1826959) (lf 1826959)) (node (lf 12175328513094792527882) (lf 1117012568046501978) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 62129856913489) (lf 7305739390291907379208) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 2885804043) (lf 3506553) (lf 12617416784) (lf 2885804043)) (node (lf 128654538793098) (lf 819754091852234792) (lf 128654538793098) (lf 128654538793098)) (node (lf 14698569875) (lf 12819333140) (lf 14698569875) (lf 14698569875)) (node (lf 17181909176) (lf 828739303156154380) (lf 17181909176) (lf 17181909176))) (node (node (lf 9731940489) (lf 109960826814480) (lf 9731940489) (lf 9731940489)) (node (lf 135802102669479) (lf 13691846700) (lf 135802102669479) (lf 135802102669479)) (node (lf 1567320846489067548) (lf 105015709204536) (lf 1567320846489067548) (lf 1567320846489067548)) (node (lf 8657969217) (lf 12617416724) (lf 8657969217) (lf 8657969217))) (node (node (lf 87971199107208) (lf 963853888912719896) (lf 87971199107208) (lf 87971199107208)) (node (lf 516151) (lf 1080973874214862906) (lf 516151) (lf 516151)) (node (lf 7315693637) (lf 7248412735) (lf 7315693637) (lf 7315693637)) (node (lf 3309863) (lf 7231952432688632627242) (lf 3309863) (lf 3309863)))) (node (node (node (lf 13221601413) (lf 3490139) (lf 7748515317645549535288) (lf 13221601413)) (node (lf 10805780625) (lf 1080949679992438812) (lf 10805780625) (lf 10805780625)) (node (lf 121509793849541) (lf 8855419057754612645974) (lf 121509793849541) (lf 121509793849541)) (node (lf 16577880275) (lf 103363220766728) (lf 16577880275) (lf 16577880275))) (node (node (lf 24740957888523) (lf 112160387129368) (lf 909834884116725828) (lf 24740957888523)) (node (lf 16040452263) (lf 117653516058664) (lf 16040452263) (lf 16040452263)) (node (lf 103366625961301253300994070) (lf 7785406484) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 16846250203) (lf 882782500026875916) (lf 16846250203) (lf 16846250203))) (node (node (lf 14161240211) (lf 112163608985616) (lf 14161240211) (lf 14161240211)) (node (lf 66524816023607) (lf 1008923970718318636) (lf 66524816023607) (lf 66524816023607)) (node (lf 16980353229) (lf 12617318463) (lf 16980353229) (lf 16980353229)) (node (lf 3285391) (lf 7231889380094826070054) (lf 3285391) (lf 3285391))) (node (node (lf 14698111123) (lf 918834389742698520) (lf 14698111123) (lf 14698111123)) (node (lf 1728707) (lf 1117005965339246656) (lf 1728707) (lf 1728707)) (node (lf 66527500754985) (lf 7785406552) (lf 66527500754985) (lf 66527500754985)) (node (lf 3195187) (lf 7305793452179133595690) (lf 3195187) (lf 3195187)))) (node (node (node (lf 11208417415) (lf 3260771) (lf 101162318168120) (lf 11208417415)) (node (lf 56628540153895) (lf 112163609083932) (lf 56628540153895) (lf 56628540153895)) (node (lf 43435743043599) (lf 103363220332552) (lf 43435743043599) (lf 43435743043599)) (node (lf 2023543) (lf 74774576201736) (lf 2023543) (lf 2023543))) (node (node (lf 918813498284261508) (lf 123158724870179) (lf 7785349200) (lf 918813498284261508)) (node (lf 102816619602099) (lf 136353133035560) (lf 102816619602099) (lf 102816619602099)) (node (lf 1549291054346977304) (lf 122606687518758) (lf 1549291054346977304) (lf 1549291054346977304)) (node (lf 139104999932092) (lf 103365233393684) (lf 139104999932092) (lf 139104999932092))) (node (node (lf 3691192343) (lf 8855401004873196158992) (lf 3691192343) (lf 3691192343)) (node (lf 136901614297241) (lf 112162266153012) (lf 136901614297241) (lf 136901614297241)) (node (lf 53332555800609) (lf 107759119622212) (lf 53332555800609) (lf 53332555800609)) (node (lf 3326221) (lf 828753596807315494) (lf 3326221) (lf 3326221))) (node (node (lf 103914386186381) (lf 1134990677303099416) (lf 103914386186381) (lf 103914386186381)) (node (lf 8412634141899923931268) (lf 963883583377424462) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7449960491) (lf 7453115184498247565320) (lf 7449960491) (lf 7449960491)) (node (lf 3375425) (lf 93466273644586) (lf 3375425) (lf 3375425)))) (node (node (node (lf 110510650499207) (lf 3375473) (lf 107764756840516) (lf 110510650499207)) (node (lf 57728185999369) (lf 9298275991627431346204) (lf 57728185999369) (lf 57728185999369)) (node (lf 1513271053890756686) (lf 103363489030156) (lf 1513271053890756686) (lf 1513271053890756686)) (node (lf 9150697582724241866934) (lf 747674511205515276) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 13892706443) (lf 8264825971336519286800) (lf 13892706443) (lf 13892706443)) (node (lf 64324987412501) (lf 819754091852234796) (lf 64324987412501) (lf 64324987412501)) (node (lf 138003542139083) (lf 122607492530226) (lf 138003542139083) (lf 138003542139083)) (node (lf 2056383) (lf 909828284765110292) (lf 2056383) (lf 2056383))) (node (node (lf 1253401) (lf 819738698689347608) (lf 1253401) (lf 1253401)) (node (lf 138001260109979) (lf 927851486615552054) (lf 138001260109979) (lf 138001260109979)) (node (lf 876611) (lf 122608835002438) (lf 876611) (lf 876611)) (node (lf 3490073) (lf 891803992932794406) (lf 3490073) (lf 3490073))) (node (node (lf 221207) (lf 9150512885654113337368) (lf 221207) (lf 221207)) (node (lf 127007486173319) (lf 1117015866312949856) (lf 127007486173319) (lf 127007486173319)) (node (lf 7584211047) (lf 6789167505832317108232) (lf 7584211047) (lf 7584211047)) (node (lf 3260743) (lf 945859287786864690) (lf 3260743) (lf 3260743)))))) (node (node (node (node (node (lf 286725) (lf 3359055) (lf 103366039339058) (lf 286725)) (node (lf 1319063) (lf 9298122867041077215256) (lf 1319063) (lf 1319063)) (node (lf 8486466157489704943750) (lf 963883583645859918) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 110620845065368920025317422) (lf 765686708812726280) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 110511187435657) (lf 3539313) (lf 990900782289879110) (lf 110511187435657)) (node (lf 1400875) (lf 4295327784) (lf 1400875) (lf 1400875)) (node (lf 63228026216531) (lf 122604942393356) (lf 63228026216531) (lf 63228026216531)) (node (lf 66528306077753) (lf 765688909446594572) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 9346855575561) (lf 702640711002193936) (lf 9346855575561) (lf 9346855575561)) (node (lf 12685090997) (lf 109963377033260) (lf 12685090997) (lf 12685090997)) (node (lf 8191345281055680184474) (lf 105015306780722) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 1958079) (lf 101162049536020) (lf 1958079) (lf 1958079))) (node (node (lf 48929945329673) (lf 927825091356852248) (lf 48929945329673) (lf 48929945329673)) (node (lf 9224227823600260169882) (lf 1008918478931623990) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1876163) (lf 111057922941002) (lf 1876163) (lf 1876163)) (node (lf 3490077) (lf 91266445148198) (lf 3490077) (lf 3490077)))) (node (node (node (lf 1089541) (lf 3424599) (lf 891816092660973624) (lf 1089541)) (node (lf 4362346525) (lf 1116978477548240924) (lf 4362346525) (lf 4362346525)) (node (lf 113813212455051) (lf 1117024662674407536) (lf 113813212455051) (lf 113813212455051)) (node (lf 13577380161132323209296) (lf 828737105475076104) (lf 13577380161132323209296) (lf 13577380161132323209296))) (node (node (lf 10403029131) (lf 3391869) (lf 12617351256) (lf 10403029131)) (node (lf 164933992292394) (lf 100059853537320) (lf 164933992292394) (lf 164933992292394)) (node (lf 14765670596) (lf 122609103093780) (lf 14765670596) (lf 14765670596)) (node (lf 8389615675) (lf 891816089708183564) (lf 8389615675) (lf 8389615675))) (node (node (lf 1543675923) (lf 1116971880478507024) (lf 1543675923) (lf 1543675923)) (node (lf 9076653869361651925158) (lf 131954818023468) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 14832853197) (lf 101162318291000) (lf 14832853197) (lf 14832853197)) (node (lf 17249018097) (lf 111057654333460) (lf 17249018097) (lf 17249018097))) (node (node (lf 1269787) (lf 918829991696121880) (lf 1269787) (lf 1269787)) (node (lf 1441187619047669792) (lf 113263120072768) (lf 1441187619047669792) (lf 1441187619047669792)) (node (lf 7986815079) (lf 115455096979538) (lf 7986815079) (lf 7986815079)) (node (lf 3195179) (lf 828755796904312874) (lf 3195179) (lf 3195179)))) (node (node (node (lf 4764803079) (lf 3293533) (lf 7453376419664914595896) (lf 4764803079)) (node (lf 352291) (lf 900818891990007836) (lf 352291) (lf 352291)) (node (lf 990904631520952460) (lf 9150593986731289870426) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 68727597867123) (lf 891787500258377736) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 9887652997286160605194) (lf 4496654376) (lf 107759924805700) (lf 9887652997286160605194)) (node (lf 1425552) (lf 138546787123240) (lf 1425552) (lf 1425552)) (node (lf 118211661586583) (lf 1004403883113906214) (lf 118211661586583) (lf 118211661586583)) (node (lf 70926889558125) (lf 909804097522712588) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 15944596496389) (lf 1117002668415320080) (lf 15944596496389) (lf 15944596496389)) (node (lf 35737953542169) (lf 1080987063388209196) (lf 35737953542169) (lf 35737953542169)) (node (lf 794719) (lf 891820484734795844) (lf 794719) (lf 794719)) (node (lf 3383707) (lf 765703203366191142) (lf 3383707) (lf 3383707))) (node (node (lf 1286173) (lf 837753097870065688) (lf 1286173) (lf 1286173)) (node (lf 1459221259480481796) (lf 1117015860944044096) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 13282196226605860044900) (lf 122610311397468) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3359031) (lf 882798993238163498) (lf 3359031) (lf 3359031)))) (node (node (node (lf 13745036271623) (lf 3260777) (lf 101162049798200) (lf 13745036271623)) (node (lf 88859811120685952352403462) (lf 1080973872201596956) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 131405532717255) (lf 74772159913992) (lf 131405532717255) (lf 131405532717255)) (node (lf 7986896951) (lf 76971719688204) (lf 7986896951) (lf 7986896951))) (node (node (lf 1140973575) (lf 131955086458915) (lf 7248609368) (lf 1140973575)) (node (lf 102816619585683) (lf 1080981565829988392) (lf 102816619585683) (lf 102816619585683)) (node (lf 51133398278219) (lf 93464864358442) (lf 51133398278219) (lf 51133398278219)) (node (lf 974959) (lf 103365501861908) (lf 974959) (lf 974959))) (node (node (lf 5838921751) (lf 702645107438092312) (lf 5838921751) (lf 5838921751)) (node (lf 136351858475160) (lf 927851486481334324) (lf 136351858475160) (lf 136351858475160)) (node (lf 106390194929471083827036192) (lf 107759924928580) (lf 106390194929471083827036192) (lf 106390194929471083827036192)) (node (lf 3490065) (lf 891816091453014054) (lf 3490065) (lf 3490065))) (node (node (lf 121508719730829) (lf 1080973871933161496) (lf 121508719730829) (lf 121508719730829)) (node (lf 12027664488512300269574) (lf 1135020369217814606) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 16846250155) (lf 828737101985120264) (lf 16846250155) (lf 16846250155)) (node (lf 3522881) (lf 7305739413381651562546) (lf 3522881) (lf 3522881))))) (node (node (node (node (lf 155659) (lf 3178833) (lf 909824989048946738) (lf 155659)) (node (lf 1269911) (lf 8855446045267516456984) (lf 1269911) (lf 1269911)) (node (lf 110514207752328) (lf 1117005970976735310) (lf 110514207752328) (lf 110514207752328)) (node (lf 16175194287) (lf 6789203534629336137736) (lf 16175194287) (lf 16175194287))) (node (node (lf 900803498022609030) (lf 3277173) (lf 111063291527242) (lf 900803498022609030)) (node (lf 90068884478223274941366282) (lf 117653515894824) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 12470404365078690807826) (lf 76973062479884) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 113643749955258445950812216) (lf 801717706465624076) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 44531361882121) (lf 79167790317584) (lf 44531361882121) (lf 44531361882121)) (node (lf 65424633258023) (lf 1080966172666970156) (lf 65424633258023) (lf 65424633258023)) (node (lf 1810525) (lf 1004411580903374904) (lf 1810525) (lf 1810525)) (node (lf 8658067569) (lf 108864268189716) (lf 8658067569) (lf 8658067569))) (node (node (lf 84628054252200188107210772) (lf 1080947480969150488) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 139100905971869) (lf 8855401025763917086774) (lf 139100905971869) (lf 139100905971869)) (node (lf 1990851) (lf 122609640030288) (lf 1990851) (lf 1990851)) (node (lf 3440927) (lf 846774597889441834) (lf 3440927) (lf 3440927)))) (node (node (node (lf 1409392645) (lf 3211609) (lf 990895284463304760) (lf 1409392645)) (node (lf 6509830169) (lf 85766202294300) (lf 6509830169) (lf 6509830169)) (node (lf 120410416439435) (lf 8855401038958056620110) (lf 120410416439435) (lf 120410416439435)) (node (lf 8255348851) (lf 909830487949262856) (lf 8255348851) (lf 8255348851))) (node (node (lf 13624270987) (lf 3359103) (lf 120958896472156) (lf 13624270987)) (node (lf 61026049777679) (lf 1116992771199516712) (lf 61026049777679) (lf 61026049777679)) (node (lf 1802436) (lf 14965997588) (lf 1802436) (lf 1802436)) (node (lf 8255135803) (lf 990895281510514700) (lf 8255135803) (lf 8255135803))) (node (node (lf 3422740499) (lf 918834389205827600) (lf 3422740499) (lf 3422740499)) (node (lf 1515577) (lf 117661435084844) (lf 1515577) (lf 1515577)) (node (lf 121510733389981) (lf 122609104027722) (lf 121510733389981) (lf 121510733389981)) (node (lf 3162371) (lf 7248478228) (lf 3162371) (lf 3162371))) (node (node (lf 6107389979) (lf 900818891721572376) (lf 6107389979) (lf 6107389979)) (node (lf 565315) (lf 113263388508224) (lf 565315) (lf 565315)) (node (lf 16040911047) (lf 122609640243282) (lf 16040911047) (lf 16040911047)) (node (lf 3440941) (lf 891816091721449514) (lf 3440941) (lf 3440941)))) (node (node (node (lf 4765048839) (lf 3440993) (lf 891813889074315320) (lf 4765048839)) (node (lf 1867956) (lf 9150404801462079504412) (lf 1867956) (lf 1867956)) (node (lf 120960037978252) (lf 9298240000213807661152) (lf 120960037978252) (lf 120960037978252)) (node (lf 66528306044981) (lf 74774039101448) (lf 66528306044981) (lf 66528306044981))) (node (node (lf 112709673787531) (lf 13690535971) (lf 990899677409542212) (lf 112709673787531)) (node (lf 1966224) (lf 123158724870184) (lf 1966224) (lf 1966224)) (node (lf 1108007568553853078) (lf 122606687223846) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 14020102025499227553884) (lf 76973599227916) (lf 14020102025499227553884) (lf 14020102025499227553884))) (node (node (lf 10182836931263069331474) (lf 1008918476381487120) (lf 10182836931263069331474) (lf 10182836931263069331474)) (node (lf 66524279119897) (lf 112161863499822) (lf 66524279119897) (lf 66524279119897)) (node (lf 1843423) (lf 122608700489796) (lf 1843423) (lf 1843423)) (node (lf 3293449) (lf 801731998506172454) (lf 3293449) (lf 3293449))) (node (node (lf 51129237020685) (lf 112160387104792) (lf 51129237020685) (lf 51129237020685)) (node (lf 112713432342661) (lf 113263389507662) (lf 112713432342661) (lf 112713432342661)) (node (lf 13282196226605860044840) (lf 630578715964833800) (lf 13282196226605860044840) (lf 13282196226605860044840)) (node (lf 3522871) (lf 909820588586516522) (lf 3522871) (lf 3522871)))) (node (node (node (lf 79790579942186610048679940) (lf 3195245) (lf 101162855235640) (lf 79790579942186610048679940)) (node (lf 100067236438150) (lf 963882480913006620) (lf 100067236438150) (lf 100067236438150)) (node (lf 1071978770998050958) (lf 122604674154504) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 16712130775) (lf 6789149493632830849036) (lf 16712130775) (lf 16712130775))) (node (node (lf 5301723143) (lf 138552156905596) (lf 5301723143) (lf 5301723143)) (node (lf 1089973376620331187) (lf 1080987063388209192) (lf 1089973376620331187) (lf 1089973376620331187)) (node (lf 104575551798932480008470554) (lf 93465736896554) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 2105591) (lf 93466273333268) (lf 2105591) (lf 2105591))) (node (node (lf 14429659287) (lf 918820096091324440) (lf 14429659287) (lf 14429659287)) (node (lf 11585104751532957909018) (lf 109963377115190) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 1153045214564941984) (lf 122608834773062) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 3227925) (lf 990895283255345190) (lf 3227925) (lf 3227925))) (node (node (lf 8117414157133615939724) (lf 963882480644571160) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 127007486189767) (lf 1117010368754810966) (lf 127007486189767) (lf 127007486189767)) (node (lf 68726792478765) (lf 74774575480840) (lf 68726792478765) (lf 68726792478765)) (node (lf 3227973) (lf 828760194950823986) (lf 3227973) (lf 3227973))))) (node (node (node (node (lf 1138821) (lf 3293521) (lf 945853785531105330) (lf 1138821)) (node (lf 1237135) (lf 9298275989428408090648) (lf 1237135) (lf 1237135)) (node (lf 1663051) (lf 1117010369023246422) (lf 1663051) (lf 1663051)) (node (lf 8855513644349823500462) (lf 801715508247674888) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 1812045835) (lf 3424633) (lf 12617187408) (lf 1812045835)) (node (lf 129205167055019) (lf 138546786959400) (lf 129205167055019) (lf 129205167055019)) (node (lf 16309215443) (lf 122607492284436) (lf 16309215443) (lf 16309215443)) (node (lf 140754200477880) (lf 7305739392490930634764) (lf 140754200477880) (lf 140754200477880))) (node (node (lf 9731956877) (lf 112159850037264) (lf 9731956877) (lf 9731956877)) (node (lf 101717107957911) (lf 131948912050220) (lf 101717107957911) (lf 101717107957911)) (node (lf 68725987057693) (lf 122607895183416) (lf 68725987057693) (lf 68725987057693)) (node (lf 8658034785) (lf 120958896275476) (lf 8658034785) (lf 8658034785))) (node (node (lf 101715094462601) (lf 83567179038744) (lf 101715094462601) (lf 101715094462601)) (node (lf 138551150149788) (lf 927851486883987514) (lf 138551150149788) (lf 138551150149788)) (node (lf 7852597349) (lf 122610311200848) (lf 7852597349) (lf 7852597349)) (node (lf 3162407) (lf 801734199140040746) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1122437) (lf 3359067) (lf 7305793459875714990136) (lf 1122437)) (node (lf 10805813401) (lf 963856087935975452) (lf 10805813401) (lf 10805813401)) (node (lf 8634004080183119200394) (lf 9150666037728258162766) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 8255332435) (lf 990895281242079240) (lf 8255332435) (lf 8255332435))) (node (node (lf 7453250302387237781643) (lf 3539327) (lf 891820483728162884) (lf 7453250302387237781643)) (node (lf 11745452175) (lf 13422297128) (lf 11745452175) (lf 11745452175)) (node (lf 65426915254343) (lf 7248535572) (lf 65426915254343) (lf 65426915254343)) (node (lf 16980598971) (lf 7305793435686459179020) (lf 16980598971) (lf 16980598971))) (node (node (lf 12013723795) (lf 112159850233872) (lf 12013723795) (lf 12013723795)) (node (lf 66524279136309) (lf 1008919572671741996) (lf 66524279136309) (lf 66524279136309)) (node (lf 15101304989) (lf 12617244760) (lf 15101304989) (lf 15101304989)) (node (lf 3227907) (lf 7785512980) (lf 3227907) (lf 3227907))) (node (node (lf 12550643867) (lf 9297969744653746339864) (lf 12550643867) (lf 12550643867)) (node (lf 1614019) (lf 131955086458944) (lf 1614019) (lf 1614019)) (node (lf 15503777959) (lf 14966128728) (lf 15503777959) (lf 15503777959)) (node (lf 3408175) (lf 103365502369834) (lf 3408175) (lf 3408175)))) (node (node (node (lf 13355786375) (lf 3539297) (lf 909828287046959160) (lf 13355786375)) (node (lf 1368103) (lf 112160655540252) (lf 1368103) (lf 1368103)) (node (lf 61028331806791) (lf 122604673466376) (lf 61028331806791) (lf 61028331806791)) (node (lf 13724918087124272316468) (lf 990866691792273416) (lf 13724918087124272316468) (lf 13724918087124272316468))) (node (node (lf 112710479126669) (lf 13690757184) (lf 909835984165224518) (lf 112710479126669)) (node (lf 63225878470707) (lf 113263388508200) (lf 63225878470707) (lf 63225878470707)) (node (lf 66526426882073) (lf 91266445205542) (lf 66526426882073) (lf 66526426882073)) (node (lf 140754468946140) (lf 76973062553612) (lf 140754468946140) (lf 140754468946140))) (node (node (lf 1237015) (lf 7896134284241535614992) (lf 1237015) (lf 1237015)) (node (lf 66524279021593) (lf 1135017068938100782) (lf 66524279021593) (lf 66524279021593)) (node (lf 1843297) (lf 122608700555332) (lf 1843297) (lf 1843297)) (node (lf 3244301) (lf 7305739406784581795878) (lf 3244301) (lf 3244301))) (node (node (lf 10478164982626875817996) (lf 1008889885857677336) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 13758931077) (lf 131955087179888) (lf 13758931077) (lf 13758931077)) (node (lf 8255283307) (lf 846753704886501384) (lf 8255283307) (lf 8255283307)) (node (lf 3506491) (lf 909820591002435626) (lf 3506491) (lf 3506491)))) (node (node (node (lf 9740061028098951421958) (lf 3342701) (lf 107764756643908) (lf 9740061028098951421958)) (node (lf 31338833174537) (lf 1117004868243882012) (lf 31338833174537) (lf 31338833174537)) (node (lf 53331750412305) (lf 122604941901836) (lf 53331750412305) (lf 53331750412305)) (node (lf 16577781975) (lf 7453232280287582666764) (lf 16577781975) (lf 16577781975))) (node (node (lf 11745239183) (lf 684626312492679184) (lf 11745239183) (lf 11745239183)) (node (lf 1482805) (lf 1135043453861691432) (lf 1482805) (lf 1482805)) (node (lf 121510733439179) (lf 1004410480989077554) (lf 121510733439179) (lf 121510733439179)) (node (lf 2056439) (lf 103366441500692) (lf 2056439) (lf 2056439))) (node (node (lf 14429642887) (lf 9297861658262689251352) (lf 14429642887) (lf 14429642887)) (node (lf 138001394393267) (lf 1080963973643763766) (lf 138001394393267) (lf 138001394393267)) (node (lf 876647) (lf 108858899685446) (lf 876647) (lf 876647)) (node (lf 3375385) (lf 882796791798988838) (lf 3375385) (lf 3375385))) (node (node (lf 270359) (lf 1117004867975446552) (lf 270359) (lf 270359)) (node (lf 127007083520135) (lf 1117012567778066522) (lf 127007083520135) (lf 127007083520135)) (node (lf 13429734148749317144620) (lf 747672310303211528) (lf 13429734148749317144620) (lf 13429734148749317144620)) (node (lf 3162439) (lf 891816092258320434) (lf 3162439) (lf 3162439))))) (node (node (node (node (lf 1204359) (lf 3277139) (lf 97863783481394) (lf 1204359)) (node (lf 8191210140627507527822) (lf 109961632088092) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 12175328519691862294538) (lf 1135026966556016730) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 70926084186217) (lf 7453313342881852227592) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 5033287691) (lf 3539321) (lf 115461338103890) (lf 5033287691)) (node (lf 128655344099466) (lf 98960341893160) (lf 128655344099466) (lf 128655344099466)) (node (lf 120410953375891) (lf 12617244692) (lf 120410953375891) (lf 120410953375891)) (node (lf 2056315) (lf 828739304229896204) (lf 2056315) (lf 2056315))) (node (node (lf 10805715085) (lf 112159850070032) (lf 10805715085) (lf 10805715085)) (node (lf 100617327796375) (lf 113263120072748) (lf 100617327796375) (lf 100617327796375)) (node (lf 15101305051) (lf 101161445818424) (lf 15101305051) (lf 15101305051)) (node (lf 8657838145) (lf 107757508788244) (lf 8657838145) (lf 8657838145))) (node (node (lf 101165808427158) (lf 1008889885857513496) (lf 101165808427158) (lf 101165808427158)) (node (lf 516143) (lf 1117002671233892410) (lf 516143) (lf 516143)) (node (lf 7852564549) (lf 7248535632) (lf 7852564549) (lf 7852564549)) (node (lf 3326247) (lf 7305739408983605051434) (lf 3326247) (lf 3326247)))) (node (node (node (lf 1613957) (lf 3539291) (lf 882806687940509752) (lf 1613957)) (node (lf 15100813465) (lf 1116978477548273692) (lf 15100813465) (lf 15100813465)) (node (lf 112713566560397) (lf 9150566962934502342742) (lf 112713566560397) (lf 112713566560397)) (node (lf 16577880243) (lf 882780299124572168) (lf 16577880243) (lf 16577880243))) (node (node (lf 15944059559941) (lf 1008913529116033048) (lf 945863679390908484) (lf 15944059559941)) (node (lf 16040452239) (lf 119852807749672) (lf 16040452239) (lf 16040452239)) (node (lf 103367511432038939215151126) (lf 14966226964) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 16846119099) (lf 891789699013197836) (lf 16846119099) (lf 16846119099))) (node (node (lf 14161436819) (lf 927851484065415184) (lf 14161436819) (lf 14161436819)) (node (lf 31339772715033) (lf 1080981565829988396) (lf 31339772715033) (lf 31339772715033)) (node (lf 14832738461) (lf 12617351231) (lf 14832738461) (lf 14832738461)) (node (lf 3293443) (lf 7305676356389798494246) (lf 3293443) (lf 3293443))) (node (node (lf 12550627467) (lf 7600878297068635340824) (lf 12550627467) (lf 12550627467)) (node (lf 1613893) (lf 981902372551442496) (lf 1613893) (lf 1613893)) (node (lf 66528037642341) (lf 14966227032) (lf 66528037642341) (lf 66528037642341)) (node (lf 3227955) (lf 7453367404769078444074) (lf 3227955) (lf 3227955)))) (node (node (node (lf 13355901063) (lf 3309923) (lf 101162855039032) (lf 13355901063)) (node (lf 56628540137479) (lf 927851484870721564) (lf 56628540137479) (lf 56628540137479)) (node (lf 100948774286038799349235726) (lf 103363220594696) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 8121147507) (lf 828739301008375820) (lf 8121147507) (lf 8121147507))) (node (node (lf 918820095555379338) (lf 123158724870211) (lf 120954064437328) (lf 918820095555379338)) (node (lf 100617462112403) (lf 138552156323880) (lf 100617462112403) (lf 100617462112403)) (node (lf 1549304248486510616) (lf 828755794152849450) (lf 1549304248486510616) (lf 1549304248486510616)) (node (lf 140754468700348) (lf 91264834125844) (lf 140754468700348) (lf 140754468700348))) (node (node (lf 5838675991) (lf 9150548910053085855760) (lf 5838675991) (lf 5838675991)) (node (lf 136901614280857) (lf 927840484519837748) (lf 136901614280857) (lf 136901614280857)) (node (lf 70925010313297) (lf 122608700686404) (lf 70925010313297) (lf 70925010313297)) (node (lf 3375377) (lf 828753597881057318) (lf 3375377) (lf 3375377))) (node (node (lf 121506572230797) (lf 112163609051160) (lf 121506572230797) (lf 121506572230797)) (node (lf 1630279) (lf 981897981886939214) (lf 1630279) (lf 1630279)) (node (lf 7181262891) (lf 630578719991365640) (lf 7181262891) (lf 7181262891)) (node (lf 3408193) (lf 93465468403754) (lf 3408193) (lf 3408193)))) (node (node (node (lf 110511187370119) (lf 3441009) (lf 107764756873284) (lf 110511187370119)) (node (lf 1333096278779019272) (lf 95660598984744) (lf 1333096278779019272) (lf 1333096278779019272)) (node (lf 1513262256791076880) (lf 122608164110348) (lf 1513262256791076880) (lf 1513262256791076880)) (node (lf 2039929) (lf 6789167508031340363788) (lf 2039929) (lf 2039929))) (node (node (lf 11745222791) (lf 8855121781696298680336) (lf 11745222791) (lf 11745222791)) (node (lf 64325255864341) (lf 98960341893164) (lf 64325255864341) (lf 64325255864341)) (node (lf 121510733373595) (lf 1004423675128807474) (lf 121510733373595) (lf 121510733373595)) (node (lf 2023663) (lf 101160438923284) (lf 2023663) (lf 2023663))) (node (node (lf 13745439023113) (lf 837753097467265048) (lf 13745439023113) (lf 13745439023113)) (node (lf 7010609527555859234970) (lf 1008916279908368438) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 106994141370981130044981282) (lf 111057050402890) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3244315) (lf 909818391173873702) (lf 3244315) (lf 3244315))) (node (node (lf 221199) (lf 9298086838244058185752) (lf 221199) (lf 221199)) (node (lf 8486466157489772093634) (lf 1135030264822464608) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 7584211023) (lf 846770197561163784) (lf 7584211023) (lf 7584211023)) (node (lf 3162443) (lf 103366039109682) (lf 3162443) (lf 3162443)))))))
set_option maxRecDepth 524288 in
private def p33497 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x45dc09f849120c118be3b88e230b4240fc8b0813320a60ecc2c99069078a1fac398885920d6160468e8fed22b2092431991790b5216ac82490fd1eb90c863b88e230b4240fc8b0813320a60ecc2c99069078a1fb439a88650fd61cc442c87ff0bb21a6483585870b0234741908017003a024c20e84510c5e460c816827b1eba1a7413a85a9049a41241829159080d18be3b88e2322c204cc82983b320d2168481f85d90b260f143f587310ffe0c84049841d08a200743f7873910e2216483585870b02346c68f85f50c3e188430d873d0d0217142dc88cf22f22b2456f862f0c6210443759061080e12bc45784c70a8214d43a381a114422b6442589850446159a39ec3210b261dc471191610266414c1d985a1207e0f1400b87f10e7a223c835824d05ee196a190c7711c46168481f91610266414c1d9859320d20f143f7873910e21fb439a88650fd61cc442c85d90d3241ac2c385850b0234746908d1b1a3e460c13d8f5d20ca1a742fa85c50c42186c4758bd9185645e4208862d0c5e18cc8bb806121fa3fb4012824b11a609cc19082f3057a1adc38448d38e161c945dc8c230dd608d42b39145115d1a7646985c70be62cd234cc69d0dde1a62469d02d0c8e19348bc824911a60c147f650658ee2388c8c1827b1eba168481f91610266414c1d9859320d20f143f7873910e2176483585810b5216ec82485f50bee0184364827320ca40b415a8fa522aa3a7401d918583ce03828c1c7710b4210545645161805a4582099c133075e45828a9c7230dad04ce8b0813322870efc25747458d6a1b5a0b1c82511621dda099d06b0ee2388c8a987ed0e6a20443a587eb0e6220641df8d1b1a3e460c27284f7228641843188493091a00340b181330a4e416420a850f0a5614a428f8a5d17b62f5411487110ac6451c427810b0e8a01c43bd818ea307460c3b88e230b0e160c21c843b0882114483490591d3a043c3108480a3071dc4711859301563a7401485a1207e0ebc1e387ef0e721d5c3b88e2301563a7405a8fa522aa024c8bf9058a3031b242fc517f8052043c062515b8fde188439c88710bed453e89187ea8ee341a43b885930b4240fc8ad9053016a02ac7d28e9d00620a8c8a743c1875e0f028b3c24704923e948ab8feca2b7459c398915aa2cf168481f83af20d61fac8b3515b8bb21dc42d0903f205a0ebc04980170ffe216420e824d060a456c7f6517d8afe21b44508858a2f70ab41395179876617642bf51778c6218cc830813f1fd945d63648658a2e718848a6c5d90bed1fde01a811d01b91dc63fb80370b4240fc2c987711d3a00c48a683c922e609321e4c3af079145ce17b90690b0e00dc012812520d6164c2c187eb0fde1cc439c87bb10e240b41828fed049218cc16d836b053e3e948b8c5db054617da8a6d14d20d145be11b819ea2cf452c78147718fee161c01b8025024a168481f83af20d63c0c0199163038e452c3f8873d0ee2054c17b824ca2c700dc8b347f78fee168481f80331e05207e1bc821e8fef458c7d280551eba168481f8057209216a41d88041003e00542c983c50fd61cc43fb83e908a2164c83483c5048a41ac2c3858322de15ec2ec905308761fc439e90690b26093417b881ea2df164c1e287eb0e6221642bf86331fda455c8165163a2c640b28b6c3c50bf245ae3f79165912621c28b1c0551eba168481f90690bb6015c82482450762164c8b291631d3a02641e287eb0fde1cc439c87a50eae21c414780c50bee45a615681050c320b2a8b1c05300a2005468e8d2122c5459e08e80da8237078c08d80daa2cb014c02880151a3a34841518e9d22c7047406d81e303ba087a8b0c5a1207d457e2c1829c903f3c0c40f888f228619643649064a2bb1cf44478658a2b7114483582d10492164c2c385811a3a18cc2bf85a90b5641247ae8061080e09d48acc67b02f20ca28abc585060a0dcc1795155854641a28a9c593079145463ff88a10fd5453e83485db0b4240fc1d79067078a1fbc39c88710bee45363109058a297167c01983c8a29319ec0bc84cca28f08a410185630f164516458884aa287139427b9061076a18c40968492a28321ec3b8513f807a0f7289ec15f0cc2064c348877d10aa227289dc6b50a11024605480da811f024400a808ea273153c2b85131877644c289bc31b226b017413a51338bb217e2898c5e9016a10da897cf1d060e3c2a894c3051de9001e0038005225144b605482b5053944ae3dd88a11111447e88f87968dbf185423746dd8dba1bb436f510d80be0092004c00900064432894c63305b11e7e2aa846e8e871d0c3cf51278dd6189c45788b110f9449645087fea2471cc43fb5121800e00042d58262a23f2284431511d805a00a475c511b91421e9288cc7f91001445e0b7821ea22b1cf440f511380120004888c5a907d1443e39a88648f831cf43e047f98e6a1fe2886c5d90839398e0158e628f33228c3cc47a78f32228c3d3510b91421e5a85dc5a121751efe3df87a991261ea2884c5ab0b99441e428876591061d92882c17302ee0092881c17502e20092880c16b02d2009287fc6b50372142287ec06104e943ee2a8842308dd43e63e888b1114943de1cc83aca1eb030408850f393ee308c26a8c16a1e305b40d146518b2e1a1c32850ef97aa11ec49e43c3875e0f0a876c2350755) (ReplayFast.packedGroup 6 0x468e2a991a2a3870e848e150498b6e41228c6c2332319455638f906a9a3f0eec68f514b8c8a4552432c3bb10c944fe1d7914a8e730e6c39c48d38776234a317c3b10c5d43fe1db913e90a7154442945318a6243fa906c5a121a50b0e1d282c288e7155423943dd876e0f72282c5510a0910ee1dd843a886b0eec21a4433877610ca236c55508d911ae2aa846a88e31554238432787460c9a195c3a306550cb61d1832c870f0e841c3438187420e021bfc3a106fd12861de84a0880b0ee420244d18aa61342267c553099d13362a984cc864b0e8c192432987460ca2203c3b9080d100e1dc840287ff0ee41ff44018772100221bc3bb086d10e61dd84388993154c26444cb8aa6132a905c60d21f514362a8850c8a13154428445078aa2141a285c5510a1515ae2a7856a8ad3153c2b4456f8a9e15ba2c3c3b90b0d45262a99148a2b30e8c8ac520982560b64903d18302a54816427877b91321dea830c5b720c1480e7b082a31e711e363c68202a40300cc1e451ff82a647f68cb83c8a3f704b41e351f9a202067a3d0c8990f4147460b791d1033920a642a88288f9322643e4512ba2560b62129c26f04e200542c08252a3ef00cc8fac65723e70f248f8c7f3112147be09583c6a3db0adc8f5c0ad053947a63b988908b0f01842db840681ff03fc07d80248037006c2c38250a3cf151c38f85628adb14d42b649bba3ce26ec4c1833b155126ee1a889baa3cf27345b7833f156d474e0b791d2a3cb00dc8e291e38b0209428f0c1c101e6087a8efc22910ae07543c4c7e90f11473611a91cca3bb1adc1c045678a8e159a8edc2b504e6007414c51d98c1618242c851d7909e225e44c8896a3ab47548eb8981067a25f28ebc35506862a9a8eac35706820d4c4dc51918b424642557c6ef0dee1b5a1e3c3af006605448cb83c6938b2abc4e251d38aa619dc1f984cea3a3154c87e91c50cee133a8e7c9e900da251a8e6c5470e3e158c3d290f687070e841c14b79806e01540444aaf96f20d4419d8aae96f32b1419f8b78a397083410c819a938b27144c8833913b5472600f8088a38f0bd40128295037e0e128e2c05504e90b6612482d8a3871adc1c147358e461cd24ddc9bb067227328e0c5a9008e173403a91bf90d21d3e424874ea37b08f40d151bb865605b40ba808c9d873b0c76484531d9d46e607482b2870b0e841c251b787421adc1c251b58bd202d414f51b38e1a193436651b18ea60a428d7c5990b9942f62ed85df217946b625984de8523091c04c82908ae31cac2b851ab927a29740608b1ca353135c26a8bfc9ccf399c0c581871cbd399e74e81851ccd469e2cc83c68ea7446c3a951a59bfa3b940c38fa4a34705bc26643c580620f128d0c205041e06723f9c8490fe5467e2d0803f04a51dce4248772a33b00ec126519b807609528ccc3af039e452c34e91978fea1dd63ed8774a32b1be48c9c6ed0c51464601f8250a1fb16dc87e446f8a9e03e423743ad8e220e6411a83aca31f1c4c1d5518d8a8e1c6c23d8564a3170ebc1e2c59d0789462604c917ea30f18cc095815105b2460e3dd876aa2f70ee42aa8553080d45e60c581871df145de0c38150a2d30b0c0578103086d1eee45087baa2cf03e409141a5834a43148b0c59f21c906962cd859d218d06860d082070349455609f84a086230e741885145805a0f1403890ed86421fb2835c39921d9419601683c49f2b091c1248f94a0c30184829c2bd04e5412618a90fc85d7009488182eb0651347e05584349a37154c88280250366087a3dac7dd043722c43da420b8416086c09141d38a8e15940e988eb909a1e0e45487828d6305bc0d140e38d661ac42c840df81be005c07148d3815610da467c1ad09e521c630086268dbf155408186de90cb02ac21c48538d72126c28447ff8a8e08d487685650f4b1f943cbc85510a51dc601d82508e9708f40ce47398d5e06bc1b747358c121c22398c54f0a6e15b20f9c645027e0bc20f8c1f1040a07ca34ec2fd0256054a324c351067e2dc2317c5ad009e0faa190c8a30e9504ce83387711c46458409990530766164c2d0903f20d20f143f587ed0e621cd43cb88590e962194190862f0c921a747ae87390ffe41242d487a522f11ffe2c3858100c2105420247a58b06160412382491f4a3fb415a829b05ba09c239cc5a120d6161c2c2863122ee41842508527095d1a7612285ab04f60114131807322d2172a324c7711c46168481f91610266414c1d9859320d20f143f7873910e21fb439a874b0fd61cc43d287970bb219242fa86190d3a3d7412285ab04f601141318073055a1cf608282ca8d3b093400a869d205919263b88e230b4240fc8b0813320a60ecc2c99069078a1fb439a88650fd61cc442c869920d640b439e8f5d0ffe007c0309167209210442d491790c8e19245b647ff8b2641ac3b88e2322c204cc82990690b4240fc1d983c50fd61cc442c87ed0e6a219439e8f5d205a1e9434e473d848a16ac13d91790c8e173234ed0690bb216041268273003200ec15682b522ce3a747d2809b22aa0a3a317c7711c46168481f91610266414c1d9859320d20f143f5873110321e942ec906b0b0a160468e8d21096218bc34e873d05e60bc41b581790cf6133c1958061205a455c7d280a322ce45ec14947479d3a45547d2473d8c5e0c14816469d824a)) (q (ReplayFast.packedGroup 6 0x9042b5530b89aa057c2b384bd104e213a984c3f108e14c1e41c884c8e6308ec3958730a60b43dc0eb93038f0e1f92980c0eb02254bfe29e844ea5fb09a41738024a5f706dc0f64d1b81a6346a97cc15b02b20b643e0873aa5ef06cc0da8024a5eb05740c952f3843e0c7c16152f190fa18928dbc1b7236d4bbe11b91a103d14bb61ef8462a5d717e4974c75d10ed4b9e3398708a5cb18fc38452e38c0a0ac2907d20f08994b863f287970acd4b7e24a85090dee133296ec7250ad946ee074860123754b6e0d581d6a5b3145c388856490e3214443d87651096086c074860110e2226413d8114a5af06ac3538370a5ab1cac2b751178aa6445a969c71325a343dc967c6cf259b21e43ef52cb87961052964d20b0846040407e8507093a0092963c827098114ee392853aa58b1ad493dc1b924f5493e11a924ea58748ec31252058ace48140c952c181b207aa95fd10f10dd4af620b84608a731c9429c9242a577441c2b352b984361d7a95bc3ab0efa064a95ad10306554ace113851725594ac635f850c835306a40ea5253845211ec060918d24a621440ff876502254abe334816709814ab623d924ea55705b4194524d8bfe4932954d0f724b6044a953c1c30a154a9636788ad8f1222b2951c1af0d5e0dc2950c1af09e5497e29f925ea53f0f2c224529d8412085c0ce529b82da0caa94cc42308894a5e02a8272a52b183c314529382be064a948c71321ed469e3b38787234e0442947c1b90a154a361e584aea51716dc2025289847615aa943c21102454a160d6851525071a9427952818a1e15aa93fc23b0a6e15aa93ec7db115549ee211850aa4f314e42b452538452494a93bc23703d549d621380b6a4e7108c36f5271848214cc2b7526f884649b60e186bf0a1549ae1f6846ca4d30fb423886ff099d499e1148564a4cb089c931c71d21ed49861209138a4bf0f2c227525d8bf60ac292dc7670fc914c62a984950a6114ee29d9238a4b343dc15587b10fc5495e38f90f6a4ab00dc12a5253a31a23ac0eb524f8e3e493c87b5251834205b41b1524f8f4a1592926c0eb08c1492e43d8626a49302ac07052478fce221a922c72f0fd5490e120856ea483075491fc7830ef148f6120856ca47748bc2b35239847615ba3bec77d0fc948de0f3856ea46b47d404552338bfe189a918c565245f1e5c442522d900e1d7a915c605056548a608a87690c4d489e88a87f0a44b1a9427852238b8e488630c82cea43f085c0d1521d8ac61b3c90dc879109948668c691070229485e11f9138a42705b40cf4b6da4262db290ac7f30f21484e8cf9211849a00dc20a51f580a2014c10f51e18e7e1e428eac20310b946ee08986250ed31da444351b98c1a11c28d3c1ff03ad466601a80db231f007404451898b3e47d28c3c237033946060688024a2ef1834314517587da133a8b6c0eb022945a601b824ca28f1c448a2c5170ac544f63cb8562a22304fc32282f2a1eb1b342cd86ce85d70e8c17550658a8e451a4e2c3af22d9233e1d191ba916f09248c341d38452074a45ac3af228922ce1dd91689163135c89e48af805645da454c59b22e9229e2cd91808fff0e643ff48a3844a43d22b6c54f0ad922862a891e08e6b00b48d346b38d661cd244cc39f2371224e8ea89c4911f0e648c74883875e4192440c03323312156151918890931524467483d8762444208dc03502351a76019869c8db71c8436d42b1873e0ac2149c24705250a3e123828e88430ecc21045658a8e15921f2c3b107c90fae1d883ea86270e741894265848a0992130c24504c1098e122826284cf091413342b3873e0aca20ec3b308390b6e12482da87570e641d543a987320ea21d3c399074d1fa601983c289230ed424843e787620f9a1f4c3b107d112361da848c891f0ed424744ef8a9213ba279c54909e511862a684608f171fa43c547e78fd21f9a3ecc7e90fb11f3e3f487ce8ed31fa43b4420390aa080a3c3c8550f0d202e42a880a8fb7215441e476790aa1d9a3bec8550ef9004e3ed80128ebb1f6c3ae47518fb61d423e2c7db0f891cfe424873e908f212442348179092205a3adc8490eb52086424882090f7220c4404809910620223dcc8830f711ec644187b08f47220c3d148279132209a43cc8a9114d20e645488388fa722a43e947ad91521eb242dc8b110b51d064588740906f22c441b482591622092403c8b1100d1f4645887d08f8f22c43e3486190f6223a422c87b108920ce43d88328363224c0d848439126210a409c8931025200e44988028eaf224c3ab46079146181a417c8a3105d204645188108f2b22843ca472f91421cba40cc8a110311bae45b86ea90bf22cc375485d916a1baa42dc8af0dd5181e43c86068aff21742bf485990b615fa3cac8590afd1e4e430857e8f23217c2bf42038f26080a3c7c79104051e2e3ca82028eff1e3c10147418f16080a0d8c77f0361004e3a080128e7f1cfc009473b8e76004a39bc73700251cce39980128e5f1cbc009520f889e10e21b7c39b06dd0dc61cd837089eb152427a44f18a9213c225dc54b097512fe2a584be8987152c26144bd8a9612f2260c54b0981117e2a6845e88cb153423244638a9a118a20dc3b30835107e1d9841e88330ecc20c4493876a124a2b1c5470ac5479e11a91e6a3bb0e848ee513b8aa244ea2b8c54f0ae1) (ReplayFast.packedGroup 6 0x4c8c2e554838b321a3413c85cca50f081494349618e52490a4afc96112bd52062cb93f0a8ff09049d947bf86d60a7a148c2db0f7e0a42a3ec6370c760dbaa3dd1410eb151e637c8504904320843e154778e4e51d634994738dfe18a2a38c373053d51be34284daa8db1ad4282546b8d0a171aa34c5e90871519e04d80c4a8cb18842fb546385ee195aa30c09b0bb21072a2fc5a9008e0fa2a13c5a9284d1ff624987fd10790a462ed82a30521517618a8274a6c316ac9b0545b8b521732399c7990e6551663ba8150a8af1bdc37786d889a319ec268545587fe101c02b8414a8a7091412d825d23c1514694887410fb9513e1139304a89b1a4444b87d4a897225c3c25449826a18ec24948f791ee2172a23c18700e951163f3889ea7f311049fc544385b61f143c954418e321a3c44f87e7075550fe38c83aa8093091404e8049002550f6095803302a2460c16c47438e861fd2a1dc01900420372a1cc5db0bed50de00e80dca86b0f248b585f6a8670114a0f406f808a061403754318d0e195a453c5db114d509e0239426a7af1c1c37a93d6a85f16a4a16c6210b9550ae0399429a37e172aa13c45307d144662d08770a227114c0049119222550962d485caa84721d43ad9414a843446420e541f805a0f248768072a83b005412853d58f921dfa54ed3d51539506e0238074a8331a1c5b6436582fa0d92a0bc047030a01d2a0ac0990189504e1d083a50bd202d415054118bb61e52a07c68517b15036a048c13272227baa05c5df0839502625890f309a6135c4f9540782560bf4a02d11523d222baa01c4d918754ffe0968631092144562cb82fd27fd1ff688a87fca8031354623496189ae13644ad495f92be240426a8960a383165c34291c091ef1534078820291eb23d419e88f6a7ff18cc9f853fda60607529fdc5a907c94fe627b8864a7ef015c20253f58146177c20f53f3876216a43ca53f18d0a195a9ebc3a527ad4fbe1d083a327db04fc32282f4a7d700e41ee53e985360a649f3c583002e09429f2d1e902a14f8e0a891e90cad4f863428b6c86cb19fc1b253df8b52011c1f553dd8c7604d424849b7831205424d9c9b5136614444db53db90c2195a9ecc6330cad4f5e31482c8a7ab4f5419c833f13594f564bd833b153d0bb617782ed0b0a006412a53d387460e9402a826ea75b135c9d653d187361a9c42d47c78f8e1f729e7c71d25cb08c4954493fa5ca24fc5f08479128524fe23d8475127d4b964a28be308ee2fea321c64325c94f3635386cea7971cac92153c9841e14329e3d1150afd4f160b7819ca78743b41e1510d843e04e488653c183861afc28453bf8e421a5a9dec7290d2d4eee07980f5004948e629b8729247106d60da81b32773020403d8024a4b7496c1d553b783561a9c1b753b58e2214442b253b38e5244e2980c23308ee4c029d8c66902ce0c4a9d7c51703ad4eb60af8661097d4eae881802505be0ca29d4ce27030e3c229d3cc0108ea2f929d2c47514cd4e8e1a1815d0cc60c4a9d0c5c520d94e7e9cf906d0d1243aa9cfc6850d1a41c29cec9e5273746a45f54b45a7362d142898a40a737144428b8a38a467171491944d182f21342902c22f240925de2888976a73308bc0c949e3a72e2fbc26c89e2a72f134c26a89e8a72b08bc94953938cc21a3a9c8c4d921e504e609e8139043d4e3e24e8542940f285c2698a06a71b1254264538b93f2145c4b75389836e0e240f45387874206dc10f5309820218349845385836e0e1261cc53f01b20f5c227496592ca11dc61c5383942e1444505531d846e46040ce52c78a7e4b049a98024986f1c6c2f986a50a221b3a61ac1670cd24b1c3f04963853a184498e495992b231344b18477186d25664ac847b08f230d24acc96108ea25629c0c615020611c29bfc1b526fb03f493a534582ce4d129bdc28925454de623d8bfca6ef0dc43d890f6a4af08d414486af035e495c9bac3710f631f4c3ef42a98c020a2415487ab0f62086c3f182b103f2498a9b9c7b5056146de1c691b6a6e308d492b536f8d5e06bc3e88370a5431abc95052c58a5a4b129b6cbfd128e11dc5f2536b836e470a953d34303864a9c1c25369842247b41c25367879614f494c52f190b64bc2883c0eb044a11dc96c910702254d9601a80daa6c712542665357a6ae06f41765361808a09929afc49d094d4d5e0f9935705dd179e2f3829ea6bb052411181d4a6b71a9436747798fa61de29accc230a2e29da9abc6430a114d560b88324901320244285353836607aa9a8c2d30e714d3e0bc84cea69b05bc267534b894212b29a4c3bd0776141a8c0c53f041e05ac0b49277258246029a3c20102294d163348310a68710a40e0850aa683108c99b533f8f16203299ec1670cd2475299dc1bd043d4ce69168114a66f1bb437893358a1608443cf48ad915a075a952c1ab0d4e4a940eb53338d4a212493e86cea66301142d591e0a65f05bc8ba532d8422142a995c49522914ca601883c9018a4c9e3ae87f4a64b49141e441a9828a06a2991d10f0fd94b5611d92d4a64347d4044521ba436158a98fc77b0fc20eaa98ec5e90f3d4c6e1208570a633121425553178e5615a298ac4230ad615a410286ed0a1512d63ed81ad0d4a080c25a84f0a6271e0c0eb531184824b72953c29d053217a4953530f849a093c00b915ea61b))) (q (q (ReplayFast.packedGroup 6 0x30c082808892bf1bcc3808db70d2631bc646800902fa08742a78553041a366c091810f12bd466e39b880328c11f663ec803319691f661df93190fb133b611787170ac631568eb869092af4e4460947d99162372c2cf83c90fe221843f587bb0fea002462a85530a8a15446d683bd2296340465a86330eea167c1d782fd0d3a04ac32c8657044606b49d282db05b21454278815d107620fc3e487d90f164e8c02492d691630024379854f0aa61c042a88db70d2622c4a008c3e9163153c2a9855109ae500a3acc357116100263ac8dad001232d23acccb52336003c001949b0fea1dd40a681c70eb122fe2c1829e8eb31d646c280a319da026c64688bf12ae08642a9820d0aaa36dc0ce84b3006a35d402b8401010e02428cdd49b0fd644946e487591b0a176420f8cb500124dcc6d640098012357c019949b0fea1dd42a98551077a452c680919b1b954dce9b98d9aa93f015c8bd549b9b9200246af94598b3a0f029b9cdc90012357c2ce89570912121c9b98c6f28b21fac1e054599b9200246af859d0eb236142ec83b30aa61554892841d08a635d42c3805719b245ec12285a30f294dce6e480091abe16743ac8d850bb20ecc2a98555005a220c3f59125083a114c6ba858719b20914022872e801300246d688bf12ae08641068db7033a12cc4ff8d74801337246e5859b076e1d646c285d9076622fc4ab82190aa608342a8914b1a0232d4124863302560bf42518dc3033a22a44ff8889112235d489287950ee60f84004815093ff154c2aa89fea55345743f8519b82560bf40a849ff80ae1024200475993fe36b48cd87591969229e15188a6a337154c2a88555086a10cc010858d09411d666e4919b191a00bc5048ced0132154c2a883bb13fe36b48a58d0102560a8c9548d5f087a370c0e780c90eb245040a652a9a336323401785530aa20eec4ff8dad2296340409583af1b960f1417e924ba8b21fd28cdc5530aa20eec4ff8dad2296340409585551a3e02ac6e4843f0876357c2c1859d00660f243fa877502a20bdc8cd49ff92ae15442aa89ff191a347c055843f087616242a985551b6e51549b949ff93fe32d2504c5510aaa281e05a85e9087527fe6e489ff005e04b41da88bf12ae08641068db7033a12cc6ba814d2552450420487f1078a357a4ffcdcb039e370c0e38485117e255c10c820d140e36dc0ce84b31aea4aa402b8085081245ec6af858113fe0bdc12a4a078a9e15443608543087a12aa4dad3a717f922fe45f8db692e3007406d48bfa93625c44ab85530aaa22fc1db84a3088610f41e58cb51b9628246d68c8d1b9236144da83b5091212cc017809b0bb2166c6ba858707fe100466c85a3008209148f048bf92ae1bcc3808d5f1b962824349859f117e134c46083c10fe221844da86570956154c2a8914b1a020bf465a49b58aa6154424386331b5a452c68048bf9abe372c2cf87010de61a4c50386c10a9e154c2a888bf136a0bdc65a84ab078e452c9254a07940e526e6cd87050de6153c314949b13e6527623a89f4a93715544f6549788c61b842b251e981da03bc3974a0792e214f437987010d26153c5098553140e36da835c6f30a9e1c048354a098a9e154450489570de61c046db869323d141ae6db8693281127fe2a985510066167c89f87f50fe21dd443081510cb20494096862b094236b24d9c373072525c665a8dc30a9e1544835897113fe083410a81ed060e08346e1854f0aa241ac4b8821503d6372c4d982fd1a02466c9c185a1095926ce2a7855113654e0e2a9855129254aa62a985510aaa0ffc2008589003a10ea8f4c4d3141534968f48658941b083410a85511416144c4ba838f03d927fe37d86f30dae27fa4daca13136a193450849ff9b86153c37987010d2a372c69294971206283450849038a9e15444b8820d042a1554288938313fe27e438b81eb0172035c48189dd08ee08cc07592a8a92f154437987010d2a372c6928a0b141b1a246db497192e2525c50485171419525e289851514254dce2598d7483470864106808703454b8e07892e2a49704ac680506b8df61bcc36b4c43860e0e5a617c82f0fd9255ea4b895694071c7c83580f10c0a4dca4abc9570a9e154c60989571406154c2aa8d9b08ea301a0e9c1ad03a5280e2a98c1493f71c742ff823108f2257692583aa92b748bc313495793f608742a9820d0aaa366c501895b12ae30bc23b8bed293625724abc21d0aa608342aa847508f62f74a4d895692b708742a78553041a15546168c4308f22fac4ad949b810e048a501cd9b0a9e154c2aa8a03185a310c23c8beb12b6021c9654a039b36154c2aa8a031b86110c2208dc91abe36142ce949d08ea11ec5ee8957010e526c207549d8aa61554617847708a62fb44ae8d75010e526e2c38c6f19b2526602288b4940715646db4a018e3a0ea24fdc54f0aa615544fd8a01292e280c23a8d9aa92f1c143798628a497492c3f152cda59a1b329cdc67f0a9e154c26c939aa92b21844335493877a452aa48c30b05b1523e183824e9907320c2c38c788da31c44368548d810e0b3aa45c6bf03860e12003c59f111222443dd87f3000e0f22968c7130d4a4b42a44c59d28694e9631c86a705b54a2e030928aa3870e2c8e14977a74a297a4b8c97112ee25caa43c7270d35460e095863305fa05448c182daa90b) (ReplayFast.packedGroup 6 0x83438081a3030e067468086930d0a2642628cccb187f0c54178801f28b928368bd945d199527fe2a98555192913ae2d485ab09d635ba481c30b062a33e409582d88d3700cc1e487eb0f7604ac16c93a3078d13ae2d485ab1a021a6c2758c9703451a6e0d18ca10b5216ac680868518a21c0437986930d36168c61f89ff09461544505854f14223234506890293ff0864106819d06b227fc8e28cca987f32842d485ab1a021a142b985790cae22443b98c65025a054401785a10ee230fa650c69b0b5216ac2d18ca30346061c65084ab18b227fc653cccb00aa5172651c5530aa20ef48a581a3194316a42d58d010d0a15cc2bc865711121eec2d1818718b2325c27589ff199633e48e2812b2921325e34285730af247da641c3210ed923063f791650be91a6e0d185ab0b52312c6b7868d0e021bcc34d82190aa608342a885550312067c4608c83025a04ac632914b192b33e42c38cc299070864106819f0b5216ac6b78c4b03121c04379869b0d1a153c2a98a0513d215cc1e384eb0796502263bd3e527e131962a9855519a2161c6b64c598aa61554632858718b131462d485ab0de61c0434993e11add312e2a985551a1e161c6634c3f8aa615546414c17a2161d2253ec0a9053929ee08e808892cb015c20549598aa21554055843a8ca315442aa843f1a3d187e8ad83c8834725940d1803b189232820e9c7910fe60f020d1c009197e259432883bb0e0a1bcc2a787010aaa326434a8687034632e43148cab12b2035c0e941a3997e326434385971b6e00ec287854f0aa615442aa8d1f194e0ecc65c8ca103ce037c07080a9192a46446518c1714ee2f6461183c10452076c0d187eb0f0a43cc4fb88ef104e057c318862d097d074e37987010d2a259432884430076143c1dd80090aa615546c081d30816478ca2a41d38a9e15446008a6917fa2fdc30f862103a525961dd8c7691df091c2ca941091db0d1c37dd31f031d19461dd80090df61bcc2a78553041a08542a8855518ee36dc65c8cb10076165465f86d70d92259468f8ca70766176447688ef183e309428984e714f232b40f6914b192e18cc2bf88610ca2312464c4965996232e465f86c90df61bcc36b83bb18ee00ec00487010aaa29ec61f8c4b0a2629f406b8c4919321a543438965195529f61dd8c770076312465f80090de61c0464c86950d0e29f2625c3bb18ee00ec6248cbf00121bcc380855119321a543438c4a987f0eec63b803b187e3126183824c987f32fc00486f30a9e1c0464c86950d0e314253dccb11972002438286f30a9e083410a855103da18a46558621189229ea245c1350c76510a1ddccaf1972122c05c80090df61bcc2a7820d042a1c0465f86930d0a0eec65881eb0dae1b242578d8518560f2c6cd43bb997e1a145048c950bb6091c6db8595077630fc2518cad076a18c43ca88891b93518c8cf4c3f8aa6154465184ab075e0f148a587eb187e325a6e1c7890dd536fe2d585a91add313e3188656989331242898c4e9b5b114c3ab4ca5a6460f22064d3270191324e2d5804504f6098a62bc5990791311e11a871f07561e948f3455da64e0f22245cdad0012329c245855d1946166401883c90fd64494655845328c232e261fc2490f2a18cc65f455d80121bcc3808cbf195e1a4c34284a3196a12cc656448b994e36b40048ca5187e15746518cb90aaa154c2c38c9313fe315c022827b0052128c656824501360ecc6db85950bb2122c431942d1955122e397848b0f2915760048ca7006216641e4855d0d8232e43f791650b3217642fa8621195515766538dbf197236b46538009006216641e487eb224a026c20e87f50eba0efc05c87050de6153c2a886291956112431085430aba308261fcca500120864379854f0aa608343808551195e370c65189ff033a32fc3498685188e30fc26a8a0a9b87002404d859900620f243f59125083e36fe2ec8cb89b5b02e41068215196207ac6d684ae9b6f154c2aa85ab0b52324c2c38ca49b5b32fc00486f30a9e1c0465786930d0a36146cd83cb14ee144c6114d9b94d2144c5fe4d858aa230741e58bf69b03360434386851a4136066df868d1a5535d63428d8088c34cfc2304d7189120f8c397455d838e11dc061455b88ee03ac11992bb022913ae2a985550b5616a425cccc90b0e352225bc3df081d116e2a785530a8a15442aa8be517fa2fdc5f7845d08b615742ad84ed09d612e425b91d49adf154c2aa8cd30b0e35ba6afc055011934062a9855519ba161c6be4cb58aa62fbc1e58c16991b154c2aa85ab0b5231be66a85871ae131163ae80c29863443c2e3495f803247224abcbeb116311d45f647d98652224a3b7c4411a3d1d5e02785ad07d100266db87570fb2357c6e580090df61bcc2a785530e021a4c458876f0886255a458c7010de61a4c3ec8d5f001205f42a788b08eaf1f646af800902fa1bcc2a787011b6e1a4c3ab88b1a0d60f2c8d447579b961f646af8c8d12be36dc38086f30d2622c43ab8d8500121bec2a785530ede10f44abcdc31b36372436b85590d9231123b7c17d0a9e154c4ab475793fe35d400487571b86128c6d684b30ede114c6cd476f8aa615546038c3107964e6a3abc09b13fe35d41d88039076e00240be85530aa2139c6d6914b1a0232d412482fd025600bc0e781530ed61dbc39787570082)) (q (ReplayFast.packedGroup 6 0x52aaa67c227111d533641c87de915b06b4456935a9b8705240c641d983b207d40ed41f78a8e370c8f141958df21bc436c4191832a07dc0c84cdd8f923372a65d4b100c2185466554c9a35e4c8e99183c0a98f277c5d2835517b153160f38396a9871c6495b543d8c6650f2a60c35713b152fe258817aa56f08b495b5431814e50c2a5ed111065952ee1839168a97317cc5ed54b78a5a1b5aa5ac4d517d952ce0e18386a963018413950eda1da01e288fc5ab1926447c2e547c78e3208b43e354af845a52b61d594450d214f9637c86f127c952ae1ba82f2a953136460054a78a4e125425254a58ef61f2444b8cdd031e0bf434754a38e1a193434754a18b96447c132549b89b22d1aa48c017003a0232a41c66302ba4752a32c05500a60cb2a31c717045e13642b34971802a25c24cfc347150d26764cf84d313392cf626c84d716792d064d18b4909aa2d02a18c1dd01b550be26b9292a5c308d4970542d814e077407047c7a7461f1c1d554178ea65052a08c379053d502619e8a86a807079c2575401831e07f40e852e18e3e4b848aa53f1a37e01ca9f2c5350dad4f8634390e8a78f04e42504c5598aa159a9d7ca9112f2135454740cb8cc61a42063c0cb0006031a9cdd215227d2ce623b8b38a72311044695373815203729b0c02d008a305e6498c1700e54d3e11c81e8a67f00cc99dc63323114c9e0af9204a62b0ab4649530580ae100a96cc63302560b6a960d48507914aee6c2874319254ab61818382a54f04ac328527b81620a722c7c5850b020c54a2e801f05e9122e1da848a85d7163c17549c58b3a271291bc597286101be13b806ea3ef1654a3251e384524eba8ebc3592425472635f92a6a303081c8c0423b847648da45bc2fd116d22ce1d288b2996308a465848db8a26236a8d6c599240127fe17e89fea35316aca41517b80620f228b9c595285d456e2ca9172a29714fc96051438a7a1b5a895c233255935261518d48a1e709ec9b0506b8a6615aa6e5c227252136fe11492d89b6f14bc93d43c5875e0f1266cc0f9237101360268cd89b370e4c1cb81b7070d36162cc88829adf00f421f92489adb2b5c23b8ad89a9302642ed828e9a3f167c1e44d01884e03f42364cf18cf64d3a66dc52b19b53376331831090131594404846299b71254669494197e6250423b8bde99a706e42844cd180be1002667c20f040e07aa666c5e10875332e2d784029993016c10f4cc788f62f5a22fc0eb08ee117a661c23901ea087a660c5ab04c532e62aa80f9043d32d6116818e9963144c2b14caf8c221642656c5212629329e37c879e994708a438f93048fff1c7c3ff4c798be61c3c3124c7781d611e42ff846298cb02cc27f843898b302a414f4c538de21be436b4c518e421a4a625c551267529ee11c80d722cd236e0d688da94c308a40ea48db8452075a412c22725b51cd619e833b14211aa62298c0c8d17362c5048cf08ca318cc16c46358a2227e22a2c3cb17d112ce23a8b1e8923209444a445b82fa0fae01a805514f501366698651009a332422d81a2809b068c53085990ca212e462983b104aa153c2a985450aaa0f243f587f50fe21fb489188190eea2184419910f1896316439a8cd10966124424788db17ba2fac1f586350d5247a40268c51029a46b434581ad0452080c3a0885d1096115c2b247358aa615441de914b0e6931662a98551025a04ac66894931985314632882550a9e154c2aa939b0b8e31445ee8beb08ea333a628c6f30a9e1c0434991a89897143c8a1465189720f7c328840a97df008400c80da94c300cc0d147359986445466e465189721bcc38086510e6a3352328c651199a312c25c47358d261cd42518c511969194625c83b107be09545048cc1048e194463c83bb14c2336c2ca85db0816128c66e8cd1025a12cc31893c70921298625c83df0ca231e453083ba8ca319442054a6189720f7c2058cd50a9e083410a865118f207ac0e78ccf0ab20f2c539445b8de6153c2a9820d042a1c042a88bef19aa116c666865118f207ac0e78a6114ca298c26986931b352fbe25c86f30aa61c04349873517de128c628c4b319a1116e25c8c5319aa337437987010d0a1a4c22d4c4b8a9e155466784530ab20f2c60549ff825618cc89591148e6b33743428cd289d700aca0b44b98972165c68044b99ade12e41db8d011896068c62884eb18b200ac0c3919f05ee31da25cc4b9075e13ac62c87350fe2218468084ab0346154c2a883bd229627fc88a8d6e8973154c2aa84b898a304b40958c5118ca19144ff4ca1862a0d8a64ac53f03d532363108d7898a3154c2a88125025a12846324c4b8aa61544318863318ca452c4ff44eb89d628362c089b7806e0942275d49f09d627fc9c18a0d18ca312c0d18d0105fe1a1c4db91911a9126de318859923ed240e09689b689d7527c665805504321c0416884eb065209d23dfc7bb04921e5416d85d30f7d13aea4f8ccb238a068c68082fd1a02165c665863312061eec44493f11add09562d185ab0b52095462c949f09d6068a506d49f194d13ae2d585a904aa316427582f70b4649542c28d0105fe0bf46258c5113fd095627582f70b5216ac2d18c8d04fa312c0d1825522f6283464a8cf884ab467c2a98551002a007c12a8585192f12842554c9585fa3402646cdbf00ca16a42d582190de6) (q (ReplayFast.packedGroup 6 0x167c99255218df21bc4a9055d785720b22aeac6f90de20c1c36c475390aa1d4c6a455d382be12f2ae8ce191ea609ec81855cf95962b3c23a8ad0ab9b491cac755cb989a0b2419580f7112608f409155c9ab32498aae3cbc706822dd2ae2ca8725c22a42a6cd4d913cd566eacd8bd6ab33491cacc540b8146502aae1ca3d08ea28d2ae0d101237956fe2cf83c6ab7b464420a55bb930a2b741aa8ab8ab730d4c1a08b04ab6f00b499d4825904a1dc2adac5b104e556ce30a82c8a0a716c4829559f805a4622412c82507a21054412536184f64d82abac6330cb1548e13d9550948700341e34a1f8c621962412d52f01721be437886ff104a0b14305819507160e3c36b850f060e0c1434a9531143e14a45d28a5d044e290c1a983391705287e5698ab7143e567c55948258dfe3144164861527ca02e437c86f10db21b5caba95b30a1e548c4128ba4ab670c1c0d04f81ab6609f413b8f80ab67416c13d8f5aab632e941a889de9c43416c7ad827b1c4156be30888652ac556b67ae906704f6388aac1d58317b156ae5698acf09b2260aad4c2bd059126fe19e89bea19716542ce90caa1db220c01690ecab4f00c497555a580664622ad1c02f25d7176c151809925d603125d1c62117ad25ce4b98ba292b71c6c4ad55a1989a066aacfc7192b2b06aca2755758df21bc41c586d8aab30d0c5b95557966a13644cd52c38e3608bc9615303845a0d54ab34ba3aab24c0a528c6f124c127065288bac904b25cc4e087e50f2e1e1c412871f239a560caab482594ca20945cd4a51ab2a27324e0c97314a21c6487b47358e6a55d41aa89c0973308b4113896c94870e9c3f287dd0f0e2e8c3e887191486513c41281ad173156760d6851314c12e9e5d48ba717552e363308b8cab3711d45e755998e3a18925d3c475174d565e38d92c2ab2b13645d45593846a1c7c2b387a526e1564643d8622ab1f1c74311558d830e3bdaac5c6f10dfe1a52ac4c42308d9561e38e8623248e498aac2c0cf01aa440a9bdcbdf08ea2fd2626c207042e048a528c97326e2498c6264a4394c62944521937b1461560e26c89deab03198425d557f964a13644cc4973aab208b41138972aafb04fc255557b8d4a06b428a84f0aaf308b4113897497471e1c53b8ba303ad55de9b18542aaeb1cd45c855578aca52b6a568c26aa3b08fc37891388c2f16bc30b550daa1a5472150c7070e0a178c1509557015a087aab9c5290dad55c60dc9276aadf11dc5d35445a88a528aab6c04f04c9451638684d922891bee26b86faaa8b551496b4bc98e322f22ab5d50f13c5076e0a481daaa7f54fc5dd50dda0b61a1482f50dba0b2437434390daaad308d42b34c558e2e19842698c54a9a7534c89c490188f62eda47ac90111ea0d541a1892c920324ec480833b1261500611181492801325e2938c96aa3f1bfca8f8caeaa7b00c42ed89c497931c345e454d9aa7a2792a55c7070e0a1bfc196821f29561c1c382813729b1559e38e83aaa223444425555578162555a9acd359185555962d78406aac703e423646a9a0521aa48134bc58e2e1c645e255618a262f0aa56c475181d03d638c94ac80c703d4031555f8b3a50caa57c719295d557624c84ccaab72eac600835513cd2e3e3308663171d556611a8229045e25aaaabc5e30541555667889e2aa2b0084179539d8b5e0ffa4f1c9e32739543ea8a950ea607275c1118a588df7057c37d41dbaa6e4c0c0ed5553976e2ed423a8bae971b198c5c64ba3835a06ac5d155518b3a507a2f0c5e1086d35b605380a5043d245e6b68916903f1c1c382954323d6207aaa7c5e305390b4e1699344aa9b02c410f554b860a0e1aaa4c3bd076e1292011c60905360a741c580b10045551e00b829caa8b43e49e648eb8a2e23ac8f155438bc60a6aaa0c8290fc954fe28a8bb2aa7b11d44f0553b80760242a8cc52b2a3152960ae8663294954e6a2a840aaa6f089c1d542e186b20b82a9ac23308ee159aa99c34716d954c6194832702ea09ca93dd27b070554be37c86f12285337666e877e85d31be437f82e923b354ac19642e5892e1332011c6090df20e0c1c282e5053a008c8ec552d841e44ea245c249091554ae1078386aa530fb426455278936108c28255258bc629f2a91c6f90de20e3c36c5521860a1b62a8fc3ed2a1532be3098caeaa3b54542c8551b868e1beaa8cc49b19a51bee11681490df54ab618392acaa2f2c4419d8b06aa2b0ef41dc84c8aa270cf406542e185c24aaaa88c6af035e13c2a87d105099d543624b91a2aa17125c2645509847e15c2a83c1b903d5241e1148906aa0b05bc9b1416382c64e62a81c15f256d12de03284b6aa031c4490254ffa9fe0d541a48994a9ff265c1a78afea9fb168486a54fb8e2e159aa7cc2dd22b1486e0bc832c9adb155c6b646d184461c3428b84d924361b42a7bc167097d53d637886ff0d25477e8ef8564924311ec23a892091d723ac2b154f38e2e2bcaa78c4d515d153be76686871d9d53b61028508a95352a45fd4cb9847232e2a75c163032553a628b8c46a9cf14cc2b454e585ba470aa71c2dd2386083c19654e18cc21302a6fc71b0acd4fc602393f12849537626c8baca9b7198c1a186908c2f0fb430b4191845a052498f8190a9b304ec10f54d78a1e1112a6ac1790655534e10384ce967b2cf45a054d18276) (ReplayFast.packedGroup 6 0x31cc8c88d669b7b0294055879e883315342a485d9083135ee0c384dc997b15342a593fa98e732f42a6854b0a8e36f43f487eb0fe21fb489188331022137423f817d030e31cc6bd8105006e0222b1fc09b083558f60e7851a891f15242a5812d091d210620d9125108135ee2a6854b0082015c1f38d7aac7718ec16c563980f646f220fc5d9083d58de0148072ac6b1c6c2b2563395a6021c48d4cdd8252049c0958cdcac6300dc02a808aac5f24f45ea8477179d58b61d186710e111d66115806d0eb151a605a9468ac4f0184b13562b847e15aab14c38f0db9589e2db8402ac4b2cac580864d1651179e33b84ce86f70dec2f356238c8218f438456218446089447d50f9a1f20dc2b0fc9df127a01b4564561d8906581640987eeaa4f089406081d6a4571ae4a934d218d6e0e1a68ec0f124551ff66908d1d043d18de38f823507561f8444b86610d221f943cb856702be58141aa86610e3e08d42a3839908ea187462383ab0fc21f743bd882710b632d4a7093ad0c6e13a409680470ff958161aa9604ac3719b43358590ac0f0d44b0346258bfe11e4312560984625822b0cc66109ae1a42b0bc5350ad158563378692ac271c84a3a56118cde583e1f691752c1b085c238560b846201b4b04d25b02290b5616a8310ac0f01b4b02d3990efb1df48aa54e182be135ca7055f58e3657d2b01c7210dad58061f69380abef17fc0759228abeb08cc23d8566abe70d548aa55e38c1a576e391862880f319bc267407780f2000403b538587124e12aeac347032156a63948568ab4f2c441a98b28ab4716cc38455198e5215baa85c5c52061016e02d8400a9ab08c487b54bda4b6044aa21d44308d552c6045805100ae11c29e7c479279d510e202805b0f3d4f9602b808aa6ef089406088aca4c7150436e47b782f233c48a491f929790ac60b6836883f30a2438e86010f6e0ac40fc81ff26ed1ede3db821b0fa61f741b881f524c54ece11f93b282ab08f40cf414f82aa00140a7536b82de067a9a4c02b07914c962cc917a80df00ac0374bc98e2e2f22172c67305c92f1638a8bc4a5f319cca85456d847e15b2979c02d1a3d0b8633a82e0a5d71ae4a8c52c98cf653528fcc5b7296144361c6936aa0b30ee488644b58a9212d2230c54d08c135c61d88d70919f0924a214825874a4bca14dc15d25f106569a492c880474644412802300f6020499295d52b160a6c08286ff20a6233c5a0819480475754ac5829b104a1bfca4880230072023402a8057119e543c449952f2b164fac9f281328047209414d93250046524422784490a5a3e9466640238de24984412829b29224c94aea958b020a1bfc7d295e32b76008c01b956a9f4b185430682c880471b04099905920ce3a7481f90690b2a188401892eb1f4a2f5c15c80229713006c8fc4b6fabb62e245b78bb897130ce41a98b88a9bf57dc2414b6f86822dc24adc95b29bd2d06ad48b4106820d4c5b755218a7a12ba5a0cb8306722eb259ecbfb17ea144c533429ba3220a6a4cecb41167a267214dc8252baa562c043829b112601f437f952120a60c9a14dc8252baa020c0829325032b1b0417b82510b26160c0ca8133071657ccad182b90535568eb0095a32b4e1884afa87ed0fde443c8b285f50aee176c2e386851f5557d68c587e90062397a613d5f5184d57ce8218f09273e47cc83855bbab76580caf98bb8ac070d4c1ab89ceac0341042ce9600ab4f3a6c7d195a72075580674f8fa72b4e4102ad1ce951f3a568c77c55ff85463e8aafec7170ac557ee2fa95f9a2d60f02afbc81110dd57d661084d913e957ce1a889f6abe3006400f808ca7cb4f944f155ef88824922af6cb2d166211d459955e98f421f82af1c057199557860cb821e95cb2bc457284d71319577e1f68cf0ab9b064c3be83a6aa870154ada553d841e1422a65c51910861fba9b0c0b30a060712133c04f04cd47ce2cf803323e6196a992c11d104b20949b08c4d299646f498d86ff18a2183c30592872b7a578c19588932322548462991c30a1e550c37f8c510d824c94a9e95cd2b5654bcaef95e105462c72ae6c6ff18a25734af455e38dfe16c4a909530a9972094626874b0dfe20949b08c5106ce57b4629850f065e4c6c3058c4d2bc6532c67889e32a5e2e946238bd4abdb1bfc412936118a2183c3058c4d082652c4af1d5e306cd57ae1a98a10abc71be437886ff065a0c0436c5417844e505aaebc3030659571e12091669723571c19c83531721573637f9521064e224cad645b18b6209c2ae5d5cd2acd2dde5bb833f13b148c638d92310c4956a655b8ad3067a2aa2acccab715a60d544c154f1a9e226442698988a9e31364a785417ab32559a8eec2dd23b94d869f295d52b16464441286c10dfe578cad482c92bae0ab408295cb26c2505ca9e55e3abaa314c28795bd104a1bfcac595a905921854ae595e2abd32adc8e68aceabcf473457855e5abca12ce59384b31649578e5658ad1159e11d4af155e596221ffc59255e3956e1ffc5674aab930a2ae419d8aaaa82f577c01495e11a920a8ca0b55e19e7209ec7d355df9cde09ec74f553d9baa37f470d82a32a7957765438a95067a2a0aaedcadd15720cf455555d9950e25e41aa8a94a6c3389c7b0904326c241b2992cea11c4e3ea47b090431e123fc48388029048e026402283af0256))))) (q (q (q (ReplayFast.packedGroup 6 0x43c1068065043a048c10a81eb034600ac61988f30012154c2aa8d5b075e16646c2941f0fd61fd413d875d19aa30ec2c3840f1172242405e872e9883091c04c872e987b51ec0a84b3788f22cda61dc0c5282a026c6758a091b0530ce2a98555008a011c6374c2d88a6315c8a7883c9823047416748f3825a04ac4794aa58c6618c4479ccff270636a2249c631092523c64c78a2502922a923d2d5f50f4a559a292c525251119ce0e08672903700d49fd481582de461a3fcc4950a0d1ba6299962a89c314cc986449b8d721644216850a877b070c35f838283b70d1c0ed43b98cde45d21dbc61307f211c20fdc1fb076e0ee41de83b703f61bbc28f9363040e15aa247c6f10dde583a218c2410a3e15aa1dec3b703f615342a583bd0a3e2f749468c06877b0ef41db81fb09c2152c656851f2a9215a42b59337040a0824216885308e216441f78bd0877b0edc0fd86f10773147c2b443b787720edc25543b9876e10c40fd84e1077a0ee424d8caf08d60f9627b84ae87730ef421883b903f613842a5854707da0fbc35c849b195e1644216879f0422142c2938c12876f10c41dc81fb09c20edc1f2848f07e2127424d83d3004a32bc21780fd0f3d123e1db849d09360f4c2518caf1aa211c42178d0287cb10c41dc881518e6123c2a6854b08124e046b98dab091a206c3fc83e50c5e168c94b8cd6886310c42a685470a9630b40fd8815092a123e6da8c6d1b56123c6594673837a0092286c35f034110c62a685470a9630b41dc81fb09c210c424a84aa886315342a388f10a9630b42048039092a4be49c684cb0dee19dc10791050b2210c428643b98a9a151c5f081fb0772125463143b98a96151c1dc8bea8bcf083c10b8ca70a190ee60fd849707721bfc37c8467279213321dcc3b903f6085c3cf84230a8e2f521dcc49707f20ee40fd84e1099a1bdc33985e70f3e10b42c845e7842211a428644978996132410b86ff08e107ee2a38549092e1534619854b187623cc0fd84e10bce3564a8f960d0995179e24b85490a8e2fca2a2c23922cd125e2a58549092e07ec2f385330a8a12922f3c54b0a92304224bc54d0a92125c37485e718112efe96783aa8bcf125c37481fb099215242f346e983f61334103906a892f07ec3779139040e132c2b485490a66125c2f3c3ed17a5125e2a68549181107ee2a4854b0bce125c0fd8d55188107ee2f3854b0a92125c5df881518e61ba40fd8d670e5630f46bb86c92b0d35de24b85e7102a37042a585490a6630426b3c5490a96539c6084d558e4a585a24bc54d092e179c6aa83ed0a922fa46044d559aaa15ac251840a9aab15342a482070412133c37786ff29ce11c46044be98a664a3224bc5e709c235dc6b385330ad215ac37786f1040e0ef42a685490a962fa45ef8497099e1e7c1fc8d549aef08242b585331acf15245e945e78a92151c5f985470a921534619854b18760ef42708d592a3e11c410b8c190bce45d437f867308d6355621285909aa311ac23686f9265933be0e192b08d731ae435e8590997b18343cf4cb78b3e45ea647c0f908e1318e2a5854717d520d602b9640905b0ad48fc481598e620b441a881518c6152c2a38d551aa21a1465e84da98c72054416862118e615342a38c631b4e123440d881108f9318e6398685105a18842cb8c63106620bc433888b0b8e15e46e4484385ee467a40acc73105a18842a68547102a31cc41688351aaa210c639964b1059210e2518db2906b165cb21482d98e620b42cb8d7b1ac520c601d80da905b36e441a8c730a9a15242a38c63105a20c48928813108611fc0828cb7191e00f421f84431b0e3714210851b19de071c0484cb78a92151cb1f8d87087a371428d81cf196d349e2bc94809a0704040124cbd9ace1232638c8130ff520d66dc93f909c231cc2a585470d0a136c4169123197a35dc41a8c7108124faa41acc730a96151c34284db105e222c9fc84e1106a32dc88a8d030ea2061ca37827d233e0c0c693546f80ee043c3b88c8ea7f3358c63985971af732dc01996451b713576018963f22a20f22210c54d0a92028c2ef84209ab315342a4854b0a8e30ec1f68c3289c3168427048019022200240ac47d102a20cc6314d4b8e4e18a26a3c7272c29320602b8409011913866ac8d7b18e615342a38d6309c23204407847d0c423572640c583224a206420c8d4b27f2351a270cd7b190235ec63985470a9a138423f8815106635746318d549a8f12346a84c638a96151ca3744e19af6358c639854d0a96151c082810f18c63574310803708fa203c40a9123106632f46a38057011205f46aa868509c135666bd8d5d1af631cc6ac8d632c9715342a3862108fa20544228518ac87590c2a685470c4211f2b22c54b0a8e1a14b2583c89af731cc6bd85932c8a152c2a386850782592e61784daac8b164c2a6854707821fb4408847d0c4236e2b1fc54d0a9258fa6bdd6451af5592608292209af731b42c9802d0a96151c65983c90fe220cc6bd8db4ac8b164cb2280370a96151c1e087f1106636d426e817d01122594047564782560c343285645820a164c2a6854708fe590eb0283c0ac8300dc046448d8c6215242a5848c8a3315242a38518a7f702ac01252278a92152c3189227231514663648518a44f489c246448f8a96151c0c384dd091e359e40c882c98e7) (ReplayFast.packedGroup 6 0x8caed56678a2a4b42ae6c22d2b9958e64088480ab5f19bca43555d84265572475c22911d555ce1a9966687c716741f14d3b88f234ea3d2c6b52ae50b5611a87a482c3058416a46fb8e321beaab4c72929cd0b9e0dd82e6a9e30d6ca7854a58e3e55a26dac1011b6905ae0b5963891fb08d447e432582e20c928eec38b23b948ae293922a995307ec6544d4d83f635326ccc1fb1b3136560fd8d949a2b07ec68a4ce783f6339a642c1fb1909367e0fd8d9e9aff07ec6bf4d8d83f636326d1c1fb1b4536460fd8d9081ff006c07f5483873a520a64bcc97095d477e11491de866f0cdca52429b84920a6a0cac5270329530ead78c8e8df70d5437d41db845a076a40fc5e3103d52be1aa94ae8ceb0d54a6142eb8cea0baa8a2c22322891f1e19d87c6aa271c64a89568d989a0672b45c52f08755a2607c879ea3771c6c8dd4cfb83f633ea159d3710f6a0acab43c513109143e63538713279a43e496941f78e2207da699c1fb1a6549c63959270ad0b200ca0556838a96198442d56818e56539ab3fc22725a559f60b78078acf704141674d219a420e42b3cc71329a958260759608ab1f035c11c852f2a0d491eac79247140148c611a9230acef08c4ab3495d86a617144ae4da78462369ab05c3512c154a3629f928caceb08d4ae456738e1e17cc3655671845601b40c6528184824a02b37c7192c11599e2e2966685cf0b9c1c3566d8e2e032ab35d4ad1845001e31980070cad59a637b8c50accf08d423a96658bfe2572248d61909225382b27c4d52c9d598e15a82c8acc32ffc532851517e52a9e9458aa72535597e23d891ea59b1c4c96683a8acbb1c7cb0449398452089c1128938acb7040c07c82c6a8a3123c8bb495d8e3a25728ddc23308f646ea91ec72124794e6e1cc81ad28a12166338832a8d471c442b146a18d461a8442c464b8c96191c9cd56598cc60cf434750f983ea43e247bc54d11ed03d62e280f4acaf08b4ab356558292567290ac599235a16a490a56538e4a490ab28c7171961593e0af8cb4ac9b0d2c1ab8b6cac97145c8e6564986a653a297dc38925f559162e29618ac87026c00948f78c0a23da6d3c5ff1b4d58fe11b81e92c77083c0cf563589c60f0e61783c2a24f171489347cb80da1f2a9fed3fd29a912d61cc84b50fca372ab0bc7130751583e11381ad03a91b3635287130d99583633893bcac0b1ec49db55f583120f1aacbd197078555b6162808aaabb085438451518ce20c9a1f1c45322f64544a304135826a0f0c3f5912510321cbc20e83e327b923ae38888eaaaaf167415185f722d6220aaa6c5ad2ad948c623a9230a4531c5407584790bfe171491447598e2a17143ac55498bfe565a2b6c7250ad9547e306846aa9f708dc0f654f185ba1ccaa75c35d24252b7e56f8ad8a98308dc9c3549d86ae0d4c4ee549b96d213644d75497ac0a1202a3dcaa706552b7e51094e915bd51be16e8368954f16cc33d93f6866b0d1c19a8aa6a73313640ae834327312a7e1a78a9ea77f19c49df4b39924a2ce45a3544faaae2cc29f1c1730aa604e49f19138a7f7372409f9148a27714b489d53f98cde55729f0d3e121cd4f8e37784cca79f526c4d040fb874a03ec059821ea79313646234ae5a9e22b929bacad9130a136456e5339880e162421d533789ee150a996c54309ee12aa98fc63305b54c1e01892f98b3216ac96052798e4a49e2488c913067a244297ad1590b0d47fe01991fea5cf135c0af94eb29c1058e269835702be058ca7052cf8e4e351c8bb8406a57b1834ab252b981f232f2958c66f099936ce0d68db2a46f08a42898564a43711dc0759496a26b08cca7d48f382da44d217dc63305f623ca8fed1fd029d453e544891d00da26626e4c67b2435371e1f68c8e99af41c466b8ea289fb179427e84389b8b02d42f4829c9b8303ac2a687e10fca1dec3b38203031a07240884db9842e0824042819c915b14544564db58c1a0fec2384db38452144cb1a930709e136ae19d92f484bf1eec122863302561e54397825f0ca1044e3f2880b08f217fc07592bd01d611e43f28767022602e42254da98aa64b9a6d3c4792b91365e1b491589b0f18c409693e2837b06f424e85069b070aec1394a51815629442374d7b81f249a41f68c4d081a10fcab14d77873a05743c54d7393e6359ea4e89ec9ab71c4c0d68515289d356607593ce9a7708c4075933918ed13ce2b2930709e5348e93281ab26e9340e8c8840e99ff13142084ceb8b32507a66bc2a31f55335685a82a31f7532ce14c80ad2a99329e1a991548f970964074860111324ae408a46ab8f461f2a277c4f109de1aac20e4c8b8b8a0a0a639cc732a6627da639c34906aa26c2637c22d263d31b609a963a98d71bfcaa1832a98c716742cc859f21d515762ae80c698770d4ca604a15942a0d445e54c3386a2285a616ccf123f24b22399c67106510c9616f832487bb4bdc0f4403f807e16841ee42638e66098a552c5ab0b9523f6116823111f925661e091f1246d23ce2d5830d04f21734431910b0f76099400682d8917300240d188b918d645a417b91911ab600cc62b8dc70fe22a9443092371a4652ec69d48b991e646446ad88b9034600ac61980091b2e09ec3b884b90b0630b44ac8d8291e700248c88d5b1b0a1fb4887859918660954a0f96490b9522e68c88d971916)) (q (ReplayFast.packedGroup 6 0x13638286f3077618a43ec80330012315c3fa87750fd6448c12a83bf041a04d42aa8dad08a601341f48c0d0ba2116c22445a38b461fa43ec45a38b461fb488787d9001209542cc85cb00120eec3108dcc8c6f0d5431b45a38fda443c2d186650fb20eec0048255235e45cc45c45a38fb2167c1dd820d293e168c00485cb0b9a188445cc6851b7519963ec859f0fda443c1dd800904aa32342e545518fb20efc98c4487890e199425f43bb9b2615446b583bb041a527c2c08771190d0eee00484b90fb21664106803107760f243f887ed10c2443c8d488b9293e160468b92550606369488a8cfc9173002425c87d90b3200c41e487ed221e46a468787f110c20eec09a86f30e021a4c6be8685222a2db41818cf88aa31f641ef83bf0a9e154c45c85510816278a2a8c7d902fa32ac2a8859d1b4122e637987010d251ff6607895308ee308a3ecd1911aae353c6b48cf7026a00242cb86850cae222c887946b0c4235923b7c10f1169154609a91fb1b1e4e0c6d28c6919f90876b6e88b90aa215543b74219830e361a10ac44321fd08366308cf50fb234acb6e88b9043a086410682152706128c64c8cf30ffa343462d8c698b3e5b5a630c70119ea1bcc3ec86970aa6153c6968215043a086410687fd18d231842554c69843a0864379854f0aa6083410a87010d2e5b92630c3cb28191f663ec8d2d19ea1c0437986970012068c13e8d81030a26423eccd2d19ea086437987010d2e31a43ec813518ea1a245b6830518c134b667a91ca9a530c0c8ce4d19882a278a67accf5060e0864106819d1a3219fc1b44d19826a1bcc380869316d933d637987010d2633d2684c307233933d68c88219041a06742a78553082a278c69c4ce58256565a275c187078d04d609a84eb05ee1c1410e86f3041a18a4167919d2976048a671c17d06d131fe29f839684a70bdc8b441359a8a04d4b678c7e826b15442a98135292634d431883b50012165c12a82f704a633941238ce30f2a1fac8cf8d2d078a350a671c5db1a85094e17b8253233e34b2129c1a3141234bc04d802f0012165c17b920104a645a4630425380125b243f585510aa613ac09a9493034634d409683b505ee1cbc122804d062a0ad41294135826a33d2275c4eb1a120bdc12784eb1a5604d46798d290b06002412a85510aa6524c68c8631076a068c2d08d0d227e1fac4778ce306e6455c010829e826b068c17e8d4503460bf42758d2b2976068c17e8c7500560bf4168824905ee154c2a88555233e46746b48c912d9a0ebca478c490b02160c2c28015002e006421d84a1080e362c6d88d7d0136176409a4cbf802a09ca275c2f70012068c17f919f1ad246b43fa875122d20cbc65f84eb18e95b964f187fc900b1dd440256d785fa47ba17dc68705f513ae13e802b00ea13acb6b4cbf9a565b9465f53dba27e1fac3dd812b27b55b960c28c74a7b718cc953859f227e56fc3f8834327b5492e019924b0fd15b8e06b925e97e32ffc5f889eaa8d70954a3556e1839e47fa8fec03323f9565e019959702a55b7e24284a89b5f18ccb5e4d058aa6154468294931b5d2fc626a8bf0adbb143cb6dd191095d316e0c3818918b523b611688ec903708d4269866110355b6607886050565449e3308715224d31ce6398bb9139e0d3c5ae56d7808a12e2a1bc035286e022ab6ac01d01155b4e1a98a208c6b18d44f852c389aa4b0ab68cc1f184a306428a8a72983f307c53c851114e15b3e17b919cad9b341417e8dcc983f144c28b8c1ead97061c45b56c9808a011c25c4d53802a50da67bc6310c66354c9c18cf6a4870cac196835905e5148e2919242a48f0d4c2e29246a9ef19a4a7b488f837206541eb888e8e8b1c843a255e1802e0074058808903325782b63c03526415b168fc8cf097cb2f9426c89e0ad872f7426a89e0ad8314f4a0656bf83c60242b5ec59f0d924aa48c556bb892a1012158c2b1065952de35a94b686cb443c879830b06c923b60af88eca59b1a9428a92ccad731e94377952caa07135ca8156b7846e58ec93b46278e36189aa67c515299d5ad6394879f2d67082489c56b1892a132a1b2c5cd06ca01d2b57d1010339332602f8cc8a6ef14549bb52678e36499ab56c7210f495aae06092e4ad534bdc0f55251a4a2461ab53c8570fce57cab52c10100495a8e29e86dcac37034c9a755a3819a034c880552d892a4d8c294952ca99f06b491294cd299d511e8fc86df2c4d13ce0d6822909e5486623d823324311746000800d02a1173e28f856f040e4d8a2b9c5d10ae6173aa22c02b288d16be2d795a2911f14fc0dc819508460364223481b86925114447401b8036206a24dc01b09351ae600d86b88ce7006c33943dd80360f7268dc01b1a354bde00d92f6ab83006cb0d52b580364ad2ac2c01b2b814eee00d9584995f006c65753b980364ee20dac01b03694eae00d93baa63b006c9d552fd80364c72963c01b258d460600d9180a38f006c97e51058036471a071c01b01c5440e00d9102a203006c880464180364412012c01b0049164600d859089f3190427c84a0ad4318ec90a52bfa57e171ab4fc4232d115a763378696ad371c9c8bb56998a1e333a922c3af22f600c4922436d86da080a8c1c02f23055a4eb4987c2ad2f167445a56958a0612b2651c51319455a4e40b8480ad2304ac31988cead1f) (q (ReplayFast.packedGroup 6 0x49f69ae927ca9830e54aa58396a82302c4a0852c786e60bbc2c68c58a3830e5ca6083948997126426546918e2a1a42079c0f3258d30562f98c148ccb4704332556fa0761a1c86354efab821a4aa60c301070d346e0668d1aa97352a44f354b38d7e52caa4fc64301c1526e0dd821f026e0e1a171c0cf01ae00941ca81bb05c505ee00e817aa92b0e1c1ca5493884e1e7a769ced10d0e3b4aa42c77128fb1604a98426f80ba09ba990c23903d51b4e3699320a8d70d6c34a545f872a008c1c8444d86560cb4180836886f30de48da839503c21132a15c7210b9936c6126824f002a36c29fdc35b06361cb4120821ea7c30d6495553dd863a116a171c2e3070d36a66d486770b214f1e23b8bae9b2700ec9b94b7596ea364c5e353aba1ca1a1c87053879b4a37b40c48e54a7074e7c9f0535d9cce373c0c48de09d1f3aec9ed8e8ea6b713dc50353218daa116a960c53d089949f67338dd4a4ab3a743428e9ea46b4e04503521f8b5e100a8fdc3a5052a0de4880821ea3eb19cc28551cb8b0631620bdc02102f547061bc821ea3630e2c8da4da194fa160c3b84d938686275a0c5cda10316364a8bcce2b22f241e2816d02d236242cc34490a4a3631a1c34690a8a35f08dc0f44d699d6239846b48ea49a4b34940a951978c8233427e6ce0d1f8a3f847e69173805a16649f85157941240ca884d4ef1d3540b681a90310d0a40b287fcfab20b31a147d34f2f9e763b9c7db8fad0b5635a2053c0a701b53736319921499cb397c7448ce51d2936ee00e954e9b63160413a4d059a0a3ac26d2c18b030a3cba6d0cde9031238d26c9c1851e29363e70c958d2059362e17a8308941328248584d899bfe06147734d818cf605e4321931c9afb1c8436c4d7984ea4bdc881821e83b71c7c0ed4d758b3a525c44141ed842208240f64d6d8dee1bb434a4d6b83ca077c10f4d69806634d209ac481101e448c89281350f293596229945f18e331c42404d57a92e36126a7c17b043d35163f684532c71350eb4986509a7344043454d358b324b02697c199032e190a696c1991a57065c10f4d178b3252148bd4d0f8a2e300a686c0450b5650aa682c6871d691b8e32180dc897b4bdc10f4117823e045c10f44bb909e212c4138837097612f437181fd09e133f68d8941499f308e40db81ea81c7038c36b4cf7a20245ba661ccc3123933d6a4d8b6c99e702cc10f4ce98ce6142245bc189116d33265de833b1715330e58f8477164932ce0678024972f07ac1ca45e58bca10ea499c933172e11dc5cd4935aade24d245bc30d116d32ae2ec83b30b3618c48be914c987b00bc61e9466885319cc21480b69933316c10f4c91837e0092646c119043d32262148506990f2dac5b3847516d131d65948b2109a62c92630c5170a22298a62dc1bf18af06ec012414182e20502530c209243d236e1d1816d043d2136b539462909308e42a94823991e52c214dc6af04521364afe884b106e21241d981ad09e221343c187d1109e1f241cd871711b629841b8836f28fa4d7404d814702860a6c9ee9065104601243e293a318d9308624a8527278130560d6870f0a2a4d6c93e9224981b03fc16148ad856a371202ec05d00b2087a20dc12b0c660bf42cf913f2b7e1fac3fa87f10f7644943ba8861254e0b6ca05869d27b219640ae81ab25ae088c38687d7115a080c04f841a8097167c0188633076204ac89f8c6905fa20943f587f1044646240e487bb10c24a9c16d865902ba1a9c38686cf2a8a21e4620804b0f19282678d908b1c7609f40158185214e470485a48ff8b2e442245cc2fd254d209634e91971a3d1fa608191b88fb302c410f47b7963a1c26a5c8bd68e0b19ec0bc87b727f600949d581bf043d00260048cc88e03002499046f380125b1a2d7c0090b5d1ace00495e081f7002407d468b80125302332c0091965190e0048d6c8c7b002491a45cd801258b22e5c0091985168e00486428aab002482c455380124e1a09cc0090271154600488248a9f00248fa44b980121aca22dc0090e11087e004821e883b0024b1193c6877700246648402800b003c00280c484ab165c32b94950b9908762c5863d252e0cb2106c5770839068e3449188801300240d141358af615e420e800b07d101362bd86588013013410e841707761f64019800918ae1fbc8b28599026a3734648868b02c718848b841358012013410e8a090fb200cc62b87ef22ca16642d18551026a17143428dbb19d245c4644413587761f64019800918ae1fb4887859904aa04d42e395a50c4218cc682404d80121f642cc8255077600cc62b87ed221e01346c486210b8e35d46c5404d87761f64019800918ae1fac892912304aa168c09a804d0c4217140b1845307d2373400595a50af610720b1c7050de60eec31487d9077e08342a787010aaa35e4a4f85810ee21a4c224966a809b1c1437986290fb200cc0048c570fda443c2cc82550b460efc10680650a9e154c2e3804d08b6172c33284b90ee2112460a8163184112e600484b9048a1f642cc82550066315c3f6910f0b8e1fbc8b283af041a1604a4f8d791afa176432585f48ccb0eec3ec83bf041a153c4fa8a0f089211dc08e88fe8b970eec3ec83bf041a153c2e5844917ae3084043847712a1172e608820c88b700243ec83bb0066315c3f687050de618a4408967b0901) (ReplayFast.packedGroup 6 0x37148238fe7209f45a46cf904f29760c0c759907f1a7e3c6c85a900500972204025504f87623a848218f611f525a4c018917b009e0c143f58c411fe204ac7845047a52e45a4197845d2a620c148588eb3211641fc7b985a904f2345a20fc1050892107c7e38fe7a09a52ec8454fc79f8e52ec84d909318e23dca7e3d05d20ae31c47b042fb858a336437786ed0e461c9c395861905f63134943840f1d8637146c48ebf1f2e3e7c74b8cf91d4d3e7e1518f9f19f23eba7cbc32f16820cac1948cbf060a38b48468f0f237a1a1c0c289e89b134a1c7618dc5081e31340828d891f2e3eac67c96ef1d4a39840239697030e3ab27d5c3b12dca3a7c73f8e951d2616542d4917304f6220c73787eb19ae32fc47783050c663a227cbc32f16820cac1948cbf060a5bbc7588ea504fa45ca6c4cdc5081e313408282a31b123e5c67c96ef1f5a3b9c0239697030e3ed267cc3071892523c6218393002e160c67c968b086d3e5e1518dfd2dd6011c8d296969b130a8c1978b4106560ca465f83052dde36247d680472d2d32fe127824d0b0232fa7c8c27d27e13b0e207844917b22d445d28bd517b62b245e780f10c0a3b1c14382a305120acc5ca8259070e2dec16e8b650c9a3b0a17dc619058a1c9c37786ed05f626dc2c0929711ab23546e28ebf1eb239d42d58d691d4e52ec74b4f5985463ef479f8faf006216aca5d8d3504f23e7a46ac9b70b024a5c8b48449083e235474b83071d4d23564db8581252e160c2c99169054623548138faf06062b5e93d93e891ab0bdca5d8305206e413c7ab90471fce3bec1d7803122f6176404d8ad6883f0cbc22e929b2b750bee30c82c50dea1c8c393872b0dde1c2c20f88d51b8a0bec8b489b70b0239a42d48d691dda3a4c1818f499d4a0ec474082470bb63ad47308dcd1d153bb61d894bb060a39fc7518e951d12397c764c2471d1f176c6e64d69a52e45a4197845d2a620c1473882791ad139a617b8ed91d6252ec1828e9f1d1e39a2754d3230b8d0bee1628dc50c321c2c37786f50e461c9c395841f020a0a8c8b489b70b02164c94b8ea908ae3eb47e38f3d29760c14b7582fb1f21115e2d49169054607ec018917b1a2e525c3f587f10fda116422b91230f76218488788110b8e120c7648eed2d263cec7dd8303048a013c77396f11f1d3bb601882f729760c1466f8fab1e723e34772862f0c6631a409592a7104a072432c822f274a4cf2764c68704f23d22754c2f71f863edc7a28fe322f652ec18287eb1f4e3e5c77687bb2c8d39de18294b30729235608c81210dde041422488d50b2a45a44db85810b064a5c7ac90511d9239dc8478e99060e3aa2847d5bb0d0e09e4b195051a22631c46a24f59a2d21bbc0828f592dae41d4a5d8305207254c45b74f5985464a5c8b48105006245ec1f194970fd61fb4891881109063b1c043807d2b763d647d894bb1f413d6637a86ed0dde4fa414e80210162087c95690291eb20c143179531297d3b1e5a88ba517b63b1697187b5075923564db8581252e23546aece7b18e23b1a46ad29711aa0f8c6388f7891ab45a484894bb060a54c45b79054883f5c3420f8dc52dda45a44db94bb060a1604a9896e708bb2d040438892883f0ec408c8121089245a44db85810b064a5caf0841f1d723b147678e790bb2091413c8e9b060639946e68e8c883f1124af082a3083e5bb47a194bb04f25b9a20fc105053a024c058821f02ae588c04395bb08ba2354018841e91ab41dca5d903a883f16a42ca83c91aba1fac3fa87ed0fde44943ae910f22ca030c2e381c712e6107a22ed08f2976414220fc1c707621764a30841f0bea117427281ad273614542a188d5176a437c32591deac47588cb4c962cabc357840438ac8ae1b3b341519169136e3f6484c85811b8a52ec18284492a622dbc82d570b887613fc2274d459ce6351473b4fcb816619cc21d4ebf9d7e0a8c7e55497a92e462aa05ce0508a6380a400c45309022004a0542e386ae0d4452d406380c60b8ab84c16d0e9510d6055844109fe10d2b83c0d52e050fd61fa802499db13646764c719b5a114c6384d459a8a462ab82c28915655c0e067910127760d9ab80d41f116a5bfe1ab8351175950862ef9420adfb0e5c1ca8301296557ee2ce86c92bf550860518453284236b2b7dd49122061132b7cc11d1c195bde34d959eadeb277c26a8bd0ade75bbc1518ee71e763eb47c78fbb048a01142ce96f18256209405e9244addf37fc1518dd6addb3aac1518fb2add7410c74a82a31f395ba68c587f50ea25bac1518e6f24fa5ba2b75cf39234a5ba60228070adcf3e8c74d82a320b95b966fe8e27054637529e1c02d278601c2b6ec23d2d192b5e12f87ea9537114c6ba4a0395722b6456b8a0315355b5e229946110021202af5d5eb13ad5b3e5b491cd16b55b3655b9593159d5b260588024ad8f19ec0bc832b06063722a0ed0b520fe3c6c634900488030ffc200858128395a9e7b98e3b04f642c2b49d03305463e6ab3dc30529654f9e21993e7086959ae6e4962719e158e64bd898106922642b16cbd517b6297428b962397aa493c5d255e1930a2b6456e884d1571570668483052a6152ae182830706510ba617494aa89f313e4255558d8e461b62a14d42900ed206e5e88bdb16ca2e945ec881b17a9552e5d292e117a94d7610b8209033d)))) (q (q (ReplayFast.packedGroup 6 0x3cca20fc2b304e618a43048cd9058a18648c89287189a1c1c37c86ff020a103c1ba841f1d7e115c2d895b5197e52aca35805d004609047cb8ec31f3e3a9a22bc59508ae3adc73a86431bb5115e2ca82a31c062b5c79f441f881e4a1c38386f90dfe107c2d895b5197e51ac02e80230482362220fc375020a107c22b859511aa2f242f0804f18e2338c2ed8d0319f209ec68695511cc533e66eb8dcf1bb233e401983c90d822302681c4491aba3772671cdd30c863a0a2f0c1051ce63744736802d0792176c6a287ef0bc239c25e4ceb91bbe4a9c73c48d5989a1bfc082832b1a063eaa22bc1051bc63ac47438ebb1cf6115c02385db0b3a00b4aa883c904ee1fbc7d585e1a2ca17d43608cf8883f313408282a3083e5b5c46a85950b522f246f8824d004e178433f85c710d21fcc8bd8e011a1a3cf22f0c24d0032005c1278585250e313437c86ff020a338c6b4836906c608f446d832d05e633342f09369089e14b467c4df1860e0c0cb7780292de535a62248e051abb09ec5644ce39be23cf479d80472d2e0c1c6714bc98dfe04141958bc91a0746f44dd4bc9adca3ce456bc0291a1923560828e0b1f863d147e98fb7008e554413b8fa7189233e400b8c53199a14b42f0441f9c0e44747ec8f4304f6437a1bac2871b8a47ac98784490246008c12083748567464415982c504e618a4aa186ff0c32107c86c8ec11efa42e401885ab0b320f243f6910f0b8e19fc7f3441f85660b1413986292a86182c37f8619136e164c20f904f065e1a54823441faa861bfc0828dc5083e3f1c197958a88bb58748bd42b3a3220acc16282730c52550c30586090df21bfc30c916911aa562ca5d830315ae3afc7ac8ea685674c6c15944579aba3b32159c2730c5253d48c882c519b209cc31486f90566550c30586090c3204148b489b70b261174a5d830315ae5bb4681845705463d2222bd16905ee3a047dd8fad1f1e00c422b863317924622681ce6918630a8c7db445d936e164c37f9543020a340c22e91692dd65b9c61882a31d3e3bb47494c319e7239fc7d385ad22f6115c3f68bc9186111768b4845d2a620c1472582a31cd216a46b44e4b9e5e3edc13c8f3a9a070a1c6e2844908160dd65ea8ec7179d0ace1398629004645a2139c2c50c321c2c37787270e560acc08e827306ea340c684908a9a070dd472390d90172413413e8d031efd0dd61ba91911c953dfe55b8acf046a4962725c0b9020a09c48ce87711a120bdc181859305570aac83f90b1200a42d478d87af005a18cc3e48d0d2ded09c62078047233a1dc42c085931c9609c4ae0915684e32d041389043254e3d82725d0d12e0241b21bad19106e928264008e4a86eb103c1ba8d091c750dd67138b41233a52141828a0884e70acc08e87270e461bd437782c50c3209cc8c8919d081e0dd47ab8d09060641cc8468f0f1fee31a40c390849eaf1dc42c985812322103c8ce81051c6e570484490271efe3e5a71bcb4104e2412c81b8f570c8700b468643759c5a34241ba8e1c84e74644139413587623814a0585d9026909ce30c82c519b21bbc37686f50e461c9c39582b3023a09bc6d0811f0e1604142078273233a1dc401d8d090606160c7478f911c6e190c08b8d651d9210ec9c896949d930ec47d88ff91e22425476490749c6f011c19780b9020a38dc93d970301562e941d487df0f5a0a9440090752a463da27c8d07d1f6e3c648599003005a176c41288012bf6071c84895ef21553a3e1d890771f664264789909d1f2a3a3c7fd4f79841e470406680d324f538de107831b222509ce1d8919d1a120c0c7158dff1bd238e471e8ec91c2109be8c88da1020a047c717840f04de09cc08b8e3700c610d67cd9035204a176c40095fb205210d481740638ee2160401d919d2b8250b413880629c6f1dc42c9919d008e2d04b8094ab1e1a41f40158f9084e71dc42c0803b233a011c082820f1c6e3de400e80cd04e645e481890251ea64a9e13d9172a2f30c14a4a4f79a20255ac0994e378ee2164c2c0919d020a2d04b80816d277657048bc89de84df1dc42c0919d081e011c1378e3720b640ec8b9902b1c4257041384e378ee2164c8ce8b41295641dc84c827d283d09be1078e37168209bc82d903b1f0245ca71bd48502da555418f8f812d9938be8c88f79020a103c9538e311bfe38ac3b885db0b06200471e8e2f2bf64e4471b52a7876246743b883050b0252141388b411be637f470d8e291c1e379c1228e8e86eb2d047bf8117065207741ba83949eff05b49dd95ba9ef338948c8919d1c72103c182948516812a6e7bf8a9b1ef149ee881910106cd3b165658a99156e2b3c7628ad4a3bf430cb80905a856746441594d0d84f63432889c367047a09ba86fc59527e1423e6af96faa0af01ec0da82fb98b60e52159c2c519b21bbc37687230e4e1cac30c82fb1fce3134943840f20a243647cb904d056633e48455051881e4a1c626810520a20acc6e28cf921363acc7dc8e3b216241fc78d82470132011c014859922f649143b787f5188b050c62242b388922d445d28bd515922f3c07886051d8e0a1c14482b3172a095c12c838516f6310c8c3844ca0a3103c8288b411c4e3a84836904320ba011c2cc917b0ede1fac3f6817d224620449ef8483272e41a2828c32b197e52ac8ab4fe7936e16042c99297083e) (ReplayFast.packedGroup 6 0x5ee8c882c5009e3714138843508ae4ae420a840280bb0aac0bd805d0e4e1a4a0bdc17b2db901760bd8c4d05560b1402791f90a060172155c6ef28e501760bd804f09a2163c200805d250e082c626836711260acc15580150b960fdc128824d0b0a465433e917900461b4c8a942ab80ba05ecb72804f23225bac2ce88830fea1d743f582b3005a4a1c08284072aca1604314824f0dda1c8c155458f82f63134162804f23f211448bb858f0dde140e195832d06060da2268c17b2322140c2d8841509a10aae1d782f7060a45e415581c70016003c6728c412b2e3b922d8c17b189a0b1402791f908a245dc377858f06565b1c1b4458f80ba05ec8c88619020a0d9c44996eb2dca35d4b73450380ba05ec943820b189a0b1402791f9002a172c12691952d8e0d9c44982b32d1e45e2268c05d02f64644162804f23f204142018581049e0944b63802706ce224cb7596e92dc9115e00a801d22be094221ac5810b12551c128405da32205ec20a9191058a371422492b9261e0a1c0bd820b009e47e402e8401048208f4b6384350e4e46543148dbb243d10d6add8a03174a277c5a88bd916f60dd612c87c682f7464402781210232015c4db80370b020dd495e84070c524ae437a817b043e02cc012841f827212aa0bdc04f00ae0dd44db8581080e4ae401b8273010e161408c812102f605c4881842f09420eee8c884aa82f7083c02792bd0c521bd48c8817b0aaa12aa1bac9b70b02013c02b9191006e09cc967808704e246542c991690232048416291f9020a5b1c1b388932dd60f043fa875d05660eec31486ff0e0e008c1ba821f099a4bdc09c8c9128bd0eee37786f50e460dd410f84cd25ee04e4648839486eb083c320809305550aceb498e9285570bdc1829179038e339401880c284e7015c08c8121260a4fdc0469177257205bc37786f5043e02cc9dc8139234509c64db85830b02013c02b8119024246441628dc527d20a7495c83a10162101c137c21f098e12aa11dd2cb26e904d61ca839705ba0e1a031c32b28de0cb202ed28702460eec2c491ec809f0b1430c810504e618a4305804f023a01740318e47232246743b8840f0b2609bc8454063809e047402e82730c520b14a9280b90c12336430c8105232246743b882f70b26018c09a823b1a120c0c155423b8dfe562c1384135820a393c50480230156234c66680d71cee38ea031d1912a4a0414b7c8fcd1fc209f47d48d091f7101761398629058a013ca92811f023a182c30487070df21bfc66c8619020a46448ce8771081e164c1598063026a176c11d826f20e642340168d852bf634343f590871ece44949c885b12b6a420ca35801d003e01749fa81df1eae13941818381038909be37f837484771bfc7168d092b823874ac58b40826b1dc42c9919d2322549437f8e031f7a00b46868f3f0b6257047d740638c320b1466c82730c521824305804f023a047c15987710b2646740119191081e549438386f90dfe04141d88135083e091c2ed8063047616c4ada946b003a017422b84352722234c66693cb2392140c137858f09a20d644f18f15213e3ffcb509078886b359402387710b2646748c890752e0210d41818ec888af464483b917304fa40ac1818e8e8477176c11d8d6508ae02ac9c888d3199a47242f0827b2e0a447a2f0cf751eca57ec7b744579ed2190c83a423ba0ee4a9c7b54063a33a008ca9287070df21bfc684958b04de08ec8bc820f00c5107e30c82c519b209cc3148609009e047430582b3026a011c3b88593233a008c17b9191081e549405c86ff020a107c22b82570b6251ac7d68fbb054a3ecc6ba97010f5e1eac22c8f9b0f92086c92e830316aa2d5c7738f8f0c8e1a6a22bc105058a09cc314860b009e54948c8919d023a103c3b8861919b218241598135008e107c2c9802308ae35942f0939127963b1413d8f3a8bc33d043218fbe88af3f049538f42883f1bfc68495c12b1616c45a08f392a463e7209ac5a907621dc42c9919d2322103ca928135048e176c20f8d09060638ac7088de91b9a38f220fd5250dfe562c7174135820a381c20f81352816236220fc0230156234c66680d71cee37fa159c7710b264644207919d0dfe04141598e4521120dd668495c12b1638da159d19d2322549437f810505660dd42d895c11f6e426483e90b30bb62004afd9091272242aa1bac771233a008c8c8810506ea176c20f80ab2722234c66680d71cee41f485995fb2155107e0238593083e200454d90bb2122507c684827720a9107e84c8d092b16477a1bac047232204147a28fc32aa209dc7d38d091f6d0ace7058e411c9a396c2ed88012bf639249c88e56809f09cc31486090dfe33641628619020a0acc626841f2322013c86c8ec11c8e42e401485991a1a422c7be85b1295632fa027d191081e0dd494387070df21bfc082804f0b6256d465f805d004651ac1209050809f464422b804f1cfa3af49538de4809f464402785e10b3223562cb90d48bc300a402391911a1a3e0c7bd8f470ede0f2412380990fea49146228ee0809f16a48c88e0d1c9e37ec72182470132345c0278599006238ec13c83c908ba491471387f50fda155c72e83070eba443c6f680c30b8e05140e786852d9d115e8c890e11cb23b5c8688f891fc2011c01482450132318c1e4876f248a1fd43ae80c30286)) (q (ReplayFast.packedGroup 6 0x5a3c3a58039009e140c93881a1103e2c445948b2b164a59240798a308803100457dd191082a140e2818039058a26dc18282ab28f91f1e3e38b1906a2268a3e3c35306ae265a17dd2f705f5140e8c8931b0e9600e40278afb0a0610540d08893103e388c8338b1115122ca4583899904f61f1a281c50302320484b47931b009e2c24040905716ae31d45a08b0296af0db488b4b09a636013c449881f1605140e162811d2d1e01f4041919508923714281925f22f12c0e09989b695f72bec20a840095f71d2c02782c50802021c545837595f62c4c59a8b0906ea266a40fd57f16511d2e01c86bf8e4e0ba6ac5862880731d2c01c86bf28ee2c0c1b1816d072208f439182c50c52207c0ce81192a860ba2581d68f00711d2e01c87230e960da401186288e970fdcb4783608d7f00e41c7874b0d7e0da24b1cb0325c22bfa3a5c039071e0fdc1b086bf8472070c08e81b50a8207aa1fbc67118a100e601c823d07ee0e541d086bf033a0e5c1af8c4d2e0e1d2a35fc23d0232020482b8d2a8d77077408b43f780724f5c0e1823d023206d469541c3a30e568c62640398e9649c4027874b28ee0d9c01c839706020fdc19782c516ae29f40e188d91622311c59241c3872a5bf40e186bf0a4e371428540398e9600e4079421d96562c445188d5b164500e61fb947706ce087401c82ab211d0876162811d0e9611246e2844f28ee0d9c1b4830107ee57c45ab853f072a325c25586bb2a5608723a5c3f70803013c58e43f7a8ee10044b1823d058a0db48ca84130e96085c62683f71ef1258ea3b836906020d9c162896316af5b146e44963a8ee100416282ab232a258c2094a7d809e4c6c4ce4401a8ee10040278065010e0d9c2d88cf126360f2c4ce832f16ad1006200947706d20d8c04397088803100420a4963a3f20d9c2268217189a05d47bc8a7d015216244b1840696af266c597815f15bf266cae68b1288030aac043804f06020484a3b8367023a019419782c508160f7c8fc8dc9089a083c56f84491b8a4a342004adf93362c4c5978b35045a4b9a56bcb31239a2c4a54dd6ff139a0d4c4f44a6ba0fa3c648598c692005286e2cb8d0c941338ac13d8f6494070e0c14a91c691b359846308a6b0a262fe2469c241024521a610780b7220520061aa95e68f9b36f420347af8b5617822e5c3a32206009410f813b0659082e388921c81e7035c11c820b189a4a1c09185cb01e51c1e06b86f5a50e4c8234ac599194a171a33ec15d2b99140e0598503004919962a78d4e8c870e5c1ca860b85ba4f82304c427257117862cc8ea88b1f59342c78345069a276a2c7c58f16d916c601c8c80899705cc265458f86ae0d4c4d64503a5ee06ec1ca4457816e4bdc0df839482f70964b6c405f95be2ae202ec3a1043d013e30c8105058a013c8fc82ab00ba047402f867f0e4e46448ce877105ee164c34a8d09060605ec71d907f04e2190c7b9417b8ee2164c8ce9191020a0bdc0bd8403833609c413d8f651dba3d3499f8f7484e341f48599003267e3c620cdce3d1c5637a499f8e1082f7066c0bd857310d21fcc6c28f6504e23c320bdcf712abe41f202fc05d023a05ec8ce82c50ee2013c08f858100be164c0be91f90c3204142019191086a115c13d827d1eea3d947a9830309a33b746348f4c88af3dc4a4c907c886b464471c8df51c7a38ac13c8e19060637a46348e1088071dc42c99191020a066c03b87510fea10d420188831ec910d6441907c833738e46fa8e2b0b5634d40198de880bf00ec684819b2b0a017c05592b8880716aca14440186da00248e092bd23250cf65138a1b067a28721fbc0a914fa19944b1858900bd0db637a87070c51017e02f816f080d05ee02e82ab058a013c8fc817b06ce0da43b8803b08ae5b1c2c0805f24f6101c95e8dbc82f705ec02e811d05560b1402791f90c3204148c8919d0ee200ec2c0859307ee224c1b684d087ef4b2419592b500be02ac95c840686db34541fb8503080210d417b830508060db4022827b1a1a55440158ef886db091c6628f551db63d8c7a583af1aea00b4441812b18d2060c0bf86330fd6567c34d87bb23d21f341b682da8a070bdc7d38f5f2062410483785db060a0ebc01688831e0e3fbc3f5812b0c66097c3dd828b05b50fde17b8e251be60fdc70d8e290b560004006918b1c3234d43f5830504b61eec3288e0e89a33d848368e270c86410a22bd5d706cd10d67a986432049100e79c82711dc9100681d86431eb50fde17b8dfd1c4a37cc7148e1b048e176c2d583af1c320c147078de72d2218cc019812b05164782138c02b1a19017602782710e4e45dc31483f704e21c9c314917700ba0aac162804f23f218648c88695080210546654401a32200546248eb321625a9c7b9930720fd0fde02b8d472ac909c6138823d2d1a09c402789b7006e021c139c58104e509c602e82ab058a013c8fc919102f609c41b38369060e0c0cb63832d041e085c626805f02e24d3c4db8037257a00942c08629016e101c98d872324ea4cb4759907f216a3c6c8028881215909c60bd919100ba0aac162804f23f21864138889325920cac193820f040e085c626805f02e245a44db8037257a0094182858107ba18a405b840726364e0c3919275265a4d648564271a322410c7b08ea120da16642d5917b0fda443c2e3939f20d1) (q (ReplayFast.packedGroup 6 0xd54a994a9f953e2b126bad42b06c135a6b7a8bd4854311b423593810412085c1504cdd8b9a0d8261dc8fb13ea11ec4f94a15942a263c66e8ac2942b30ec50a4d65a922357c95a4d5dab622b22619cc331799353e2bc85e092cb00dc4b280889a8b1bdc37686929837306c53a4d2b9666597c5984d21877a10ea681d59b17a933e6224935b089d2aae4bb8a648c9319245554ce5995e11c2671ca7514da11d45394cdd86aa2bca66cca9b2b31333653a85c514ed320638c8c80983730a45db94cf183533169e78b4a9923081c0f441638b2a058a644c2fd27b513ce28984f299030d54a814bf9844e2fe2412c033104931d638c965898d714ac9af47258452451a0e0c1c11911148e3928522988b11e4926417382e64fe2611c30506e616142c19515053d30661158dc0981f08949fe44b58a2a12d2131c24504c525662cf895891ef0e7c47b4bf98a924e6a5e4c5db2aad2efe1ce8cdc974317fc9184b758e2a48ca5b6c233243505ee2cc817a8c6f135c31b4b5784f6447a5aac6df23f12c865908477181e13644f64b2191f613644a94ad9926e4f1c5da4917922e2b6258fd2f726c92c6600b918e8f8f1f1caec46b3815a1aca586c35925352b7e25584af0a561282560d70b08912a8e224843b150b149c22747b5802e5b52324c6490f692086a24882118d92636542898c952f2a5c5518349058a2b72551cab9069a2ee254bcaa3058a2d7202fd5bb00bd2a3e1a9835113f92a16af5835106ae2f1a4c6cac115e20d544c64a7f9846304c5da950313e529f62a184fb0955292e9708a4a94d730649b78ba0949748144e747358e6a2dd24d1c13b043d2126a3392e922991ed64e7833913791d2e52d834114951c1628b8bda8db3089c33ac713177d193e32084cc8c1308bc4e745cb96aa09645c144f989f212ba2aec67b26991346a7f89a32a662c6214dc513053510d66d4845a88070d341628b18880303340698024874f0e5c4248392858b0d141a98b6c831f0d7c34c414b8d6e5632031c23901ae048a027d1950db100e6027814b151256f4027814b00c6013c0a589790072063c54a403980720194027814b150e0d54635871909a2540c33e87dd151e2a0c10d864f2591063e35f8039809e052c01c8063810e2a2201cc065031e052c0278a87065e25e411683a70fba086c32787d100722a541b38c6b0e3219d4a81815703fa2a3c33d8dc900c60b44542836f0d3e1a9cac68a96831f052c0278a890296013c543832f12f208b41d387dd0436193c3f0877b02420194162947f00fa020c201818f06b61002201ca9112f22a3c9d79394831f25e41978a87150619f46a393ae8297100c11e8435031e052c027855d21e22c222aec039029610d48c8840302fa0b140828e192062409413d802d1ea647e4813804700e21d443fa8d84880710d40c7814b00720b1402786190f8e40cc8c88e19204a00b42ce918b0fde4594a1c914d080510d62ae8087031e013cad3811d029600e402784348b87508c8b8455d823a00e40a5804f031e1f1c21ace93058a041481884352322409221ac0310b3245ec3fa875d018a505404d84039f363714814427384e638e413b8f7084e709f413c8df4831f052c35f417b806215720a5c43528ee0cbc162804f031e052c0be817b28ee00e4162919108060d8c8ce824d049e4c3c0b69287232a0aac00c8585070a490a0c7c25723f23364139414ba8ee0da417b8367086a05ec1978039009e063c8c896c7060629f4590814b16222664330815f0e320ea4a5795cd0fc228242e1827b0f923dd476e8f4d0c661a6a268c719075110d60bd95bc88070c0c5358435141209ec2688f7488030e8c382427396522c4457c8b1f0e3234743da83a882f709cc66c81190242013c162931b080245a44db803706060aac2c0817b252e0d64a3294910b9510061399191081509ce8b48401136e00dc139440180ae0b148fc811902420194a3b832f009e021c0418367136e0c0cb6382ab0b020cb453e85cb080e055c3048ade86eb06ec9dc417b96222be45838b2502f62c7a19bc999164a1354590418f858a013c12b91f919b22c7c4cc8b1117922be20a5c2f723220c0c201403980720dd40a5804f0e962a540c78a8708022a041a4871907521f7410d864f066e2a0c358c2ab25350cde0278a8706921c641d487e1112e198ca518a9718ea2a2a0c7c23d009e4c6c54884d3151e2a2404386b08297013c200837515022a1c01c8619020a25e41168347074e1f843ee821b0c9e063c54a871918d60cdc0a58b0c831f0dd40278a8708022a044bc8347045a0e9c3ee821b0c9e00e4162872715162fe40c7815702ba2164541418f95020d1c11683a70fc21dec622818f029203cc50c464f809e0b145ab8a7e82971c641a3822d074e1f8444b882711da4e4ca7096192a06052c32793f098d7013c26c931b15213116540834700ca048408c867d2b9a2a0c0ab83a30e6631ac10f85a329a12fe6027931b290e19bc9d74375880200e41ba8c45047a4674ad04375880231141ba8bf918eb54bcaed4375988a013c3a58401058a467465f8c4d055611341ba4c619a420e5a622c40122d12fe60798396979308b468e87b5074d2d5e12b91f91a3a33645464b0d951e4b245414b09ab722c6419c8b0c95f7198459745038b3a57e42fb4401809e2bec544840115f6) (ReplayFast.packedGroup 6 0xc14151865a898b12ac25784c52aed0cfe34c95bd13c61a6411d92c900c61dc42c291910072465419f8d9301be50ec9c294031b150cfeade95ab0172464401c8c1b2a7625c441880a50156111429e833f0de22e7a19fc0390c5245dc66588f90b9625b41ab833f17f925b64ec8e211c3a387ca108df291f323e44b689e513c2441c4f54c1b8a7e12ba5cfc2c3058d2e0eac18bd496b30ad41634b558dbe0b1a11dd191095e2d5434c823b16b234649958b830a7e56ea5c1d191095e1a6411d8543259633625acc6990a7a56ea5aac699112608ea19fc4d9067e2e0a59dc4b107870f0c26f4ad7801a492a54fc2c7059e03dc1614a13805a01c234bc5990b3a41b211dc23b0d324644ade89e913ce12bc9cf85f30d2d284601680331bcd283e159882d2ba128063f8883309bd27fe7f88f8d05463a224eccfa71bfa09ec79c49c19d3e3a8c6ea8e951d121a14adb497d9d3e375413d8e6e8477363c4be8699232208ec26c89ff138212bc255852713b127fe0318699232208ec26c93d7071e0e2c167802313fe02e420a94a929ba29a45cf84af0e36143caca49ff92fa49f415191a5236a12bc25592c12d821b4c67f8bd893b314fc242841514d252a46028c1517ed0bd609b82f49383309c2f98c2a935f02a4070423b8d32263434c823b232227045078a110b8a41b44d7952113e527064be91910d3227048c884af0a7a10545ea465ba73e389c821865b20e1270620a8655295126e6036822b245126be50785f31425196eacf86331fe119562f98bfe8aeb196c2ba8654935b2d542c3423b8d3208ecad549ab9906053a4bed387275125e62f9870f26ed259623b8b3a92bf49547514063ab7a018a4a1d2cb289d1b4628893b52432212c0ff883724491aae1e592fe841717cc11787170a2e4514368820b10a21a1c3729590866b0cd44be46658572553a27dc9b909f626b419c89aa89f70d4419f8b5889a31fcca2c434f8d560c4a1a5c0f7058d018e03184d100c62a240318b010696018c09d84fa8697018c19b96db1332351c1a58b25045e143c593958b1622559c89587e52bca24743c39689163a108c0798b232caa28c2031c6990b1e1a64332869900c633d41a740638d32018c1a7c58f09f5018e34c96db00c60d3c4f48039205a36244ef872318fd0d3e4f4834f13ce1714837864d0d2d018e34c834f2db6018c01c85cb1c5238946f3868502922f6429f8a688b97473c03684d91285018e34c834f2952018c5fe85c51c4a061c78340638d320d3c4f19191095612548ce927d09b22fdc2e580631859172e4f1849509b22fdc1a785cb00c708bc26c94a913820b3cab380f70fca2f643c380632caa29a22e5c24d002a093c2c08275261e172c9014823807224aa34bc9eb0a7a277a268c81f09a213ea1a7c34f2c9a27a41a689ae8ccb56ac27dc133049d0d3e1a78ad288df1a5c1d2c727059d0a0e09b82f2827704ec4ec897881f72bc423d891a80f300dc4db919122d20b1c2c283a500f20d9c07d808f2be259046af81212d8e13ec2a740fb80f20d9c18582c7074a45a418189b70b06160401b919118920cbc0c88039023a0464090807d08160f74332931124c24c3438586ed0de2143c41180fb12be11bc20393e32d8e05e48a4802504ae476c24288a1183630746e7828312ca3edc75882a32161259631090051e3627fc85a428380ca2a2c1418b1292bf1bc401c83a518ca46d49fd82c29047315c1c04665806e31240c88121023a01f41ee91910816046401c807906ce0c2c16383a522d20c0c4db85850b020cbc03280fb0cca1b74a2b850f1ba2107c255852909425b1caef825723b6208c6e78c2726ea554c13f95e91401208e7da90a71d5a0a8c56b466580fa0b1c25584af266e150c36f932b080d03ee01b81910242047403e919102320b1c4db858508920e9420f84ab192e009454f80fa832346444b24079a2d20c0c01b8c49065e0d6ca7a819100f21994a3f808e8ccb4644a3f8964832304746a582ce80f300dc8f294f5058e0e944db85850b0646440328665011e5244b2081190242015c02982c30a9e208c03c829f158206dc0c84665a9ea0b1c1d2895f0232048403e866498af0e0c14a8c5692bf3514a7a82c71632257c16780ff1a8e0b0c14f84fb070537468ee966329c5012e8028f1b216a41fc69f804b1d65373e84c8f13213a27fc7fd43e587ca12aa164c58b192d012e025908a858f0b241634dcda36a1b7a645d4d902922aaa60ed0a7214a188484b489b926e11e45d747a3991617143d1889b0d210a0e1d487e10f42322c1419579183a30ac31092d094d729ac3ee4d899b120b3a164c0390591372647d894f09aa252a332c2c3083e5b243324dc1826e4412332c21f083e12ac54f86649b7751a436f4da98072362694a82c69923083c64841919ad2064227dc4af09f612aa0c8cba52a9600e452e8bd51a060644a748c8f00462f6a638c62118e133f60f181dd043d268e0128137826e268a54fc4c7081525f64be833113010d3e550834f130526565448b290b8a2c9a19ac34b06690bbe2d4863311dd04ee57f899506a22a0202ec13b026e017417744fb89f612824ecc34b068a265a4dcc34b068a0ccc4dc49618a4225824ebc9d113b211d44eb419197aa277c5eb8b6514ba1c6c0c8499f8bb633f24bcc99f12f1163e2c79639153e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xdb66598403046e4a3420a836d010a346418383dc880732cc1ac84ab13d612bc293841508160db41638403033201fc042860f13a24d94012929f093204e4234933893d732cc25584af1bf25424155841506da0b1c0cc8197010a183c36989ea9bf332cc25584af2a12465420a836d058e56346fc4cb3882a51dc6594dffa5d6126a58acb1516364a145174dfd80da30626fdd6ed213537e60cc8197010a27ae53e938f13d537b66f68eb087bb4bbc11b83dc9be73f1404c8ebc8c9f008424c864e9be316641e04ded9bae09ec73849d180421acc60643f1802a007c1f849bf937e27426f2c07f2d5d378e4a784d31295378628b89549bbb183cada426d84da4c726edc23124b604426ead0ab0d0a42ba6e9cf4f1c2609ec8084cffa14a16ac7b640c9819245ea672c47709a6301a285c6f90a1533261f78ce49247248c6644435886a5432501c27919fd1c26068937e87e719dc1f945e38a561c22160c5e30581115e00e845680bf4dd402f480186a2200212fc2fd04bd1d162a591268c970ebc325438594060e12296c52d0e89001e2cf80069ba30ec490a44b5844e12d233ec33b0cf9373e19793829b772bb42898af09b4b185459cc3f118592cde430857492470d54aac43f187e2315a490cb3912422cdc4914b9f841e085c5cf41efa5ee07ba6c5c869065136065178a3b147a0b544824d5f9b760cfa480c901126d0b0616091ea9a33065c04286e299ff1a1c47f43dd80fe0f7267ac08500fe009221ac6ef0869032601880c899a3436c86e86890d1a438a483c233120d24b6ab790c28c2f0d4c1a0892c8993185c26443f387e6132244dc89b176d332ea9f8a568c270fbc309846a99672a3c1b34caf8f3e11b4309840486fb1b7c8fc837c990703f4657879e98ff1214a674c658b32532262bc0fd08e130b601280fd292526ae5ea8bd717b22e945649573179d01d64d5807498573c4c84e82fd1ff51d0e57b8af10a2e289a347c7170d1d0df6236846b020256d218cc74321e507a6108820903d10c5e18b831906fa557410f4be798062ffc23a8be6984f2454568847b159d3076300885c81fb03f4b524c1ba1de2f5a158c2b106c51f2e11587ca973f02dc3204b87875e0ed485f437d843e0df41414703aa825382283c1b90a0d04f609e9360886b1bdc37f87030869017602e82f0970b4e0487e833e951f0d6403c4403a1fa102a1a4c403069113ee5478bbd06ae13ea45fc019004222fc128404f8e46013a19ec74b0679293e6328cbc8e971d2c1a98339149d2d264a780c114e52cb6344868d1db124be5c38b8508ee24ba584c5db0bb23ec256ac7231b510d265438a9506922a023ecc033005a37a2056c0ad0fb12b2e06c80d122012ade36484c6954327dc4d389cf12de1c6407496aa92932f9c4a4847717fd2666a8b8998952328ec4828477146927fe4ff8a90953b176ca444935926a2ea2546c42f004921a610b8868941f08240f549ff88ee2a324f5c0ff043d2796b3d8396923f02d455148c19d4a3eb4151907e8f9b2cc45968477123d1c2624e8cd28a6f22e46368f00898f1674460918a898b12ac26384c489f72a3c4e842c5858a2adc550834915a50cd627d83351539018e8c8806285d343f413581790f9a440a10ecb092bb9018e3848415059e0b1c174806304824b744b6930d0172147c29b821c8e13250c03142e980c61c2439482e924c20b3a174c70900c61ca417449e193ea23ec23c89ec93b351fc16749c1a3f60e4a4c1cad10be62b52384c70900c60b1c493896d059d1c263848063058e249c167926126224c3437694c503ce0e54182803b09c250b407080a9070d1c260d0870892db03dc4694277ac4e09da384c06312da4c4401c89832b7656f438490329307018c270896c92fb1cc4167496d80c625961678943858e249e395929492233b9c73082a31e3523e613482c6903f24545658477159d0d36488891a80c7068403142c5858a2eb41a68b5a88070b142018afe80c71a6440f88f900c61f1c8c88415132a419a47cc699103e00e403187c71c4656f48a7481f8d32018c4a1881e8e8f2cb4a31922f16e9196e5a48965124d0ffe9c082c686f3035465940638d32018a13bd2c907fe33442d9832a80c7018c32d827716b223e43a3427780c6464432d827712da04141bc88f9a32225f21bcce2320d240fc7ae80452196507a13bc27716b20de43a3827d13b223e213bd5ad04ee27046fc497d882a33624b6c96d059d0cfe30a833e92db1a6403191910cb625b45ac83790e8e25f420a8747130627a413e938313b33b441518fde84ef09e413b8e52938309f413b8f8692db196c03195bd0c32464466c896c92fb399c6d2818505463baa4b6ce231eba419c74e903f04f64c1a47cd0e704fa395232dd5bd00c61dc466c81328b973ab485382a31f690de672a8de10546382219fc103058509be28791cc84771124add40638d3256f4ad58a9b00c608ec01c93d704de1a64ade89e3067e2d648c882f705665bac66b8305142227044ff865b26760a8c82c433fa3221dc401d8581067e09d46c084af03ca090a19fc01d12e2306c06e426f8d3256f44f192c91126018c8c8833f0d3256f4ad585cb13c64f5c11d8039058e362415b87231706018c8c885cb047600e4542844f089214fc50382432702283c1bc826e8b970bdc159897d13b2) (ReplayFast.packedGroup 6 0x1b470e449194320d5c2ad8a3b0e2e13a43098039147a171423a8490877759a4274872114524f5c22d866f146e173451696030a1e28e4427882729ee12141dd4a399452156c51d91e7145d28a62ad8a3b09d2136426a8a3f146e1c84b34866f113b4f5c22d48958c6604ac6924613920a156c51d84e9146211ec5488a33147a12ec30983cc90e30d441d5473d845a135c3308355288112462488a3507be323a2adc55b058d1ca628795a88ab7156c91089271479156e517855b146e00e451e871d14320d44b2b87e1112e51fcb228a3e8ab71ca451e855b147e28c4a3f890509d2123c51a847901d628bc38e873c8e53156c51f84e90e5218a22adc55b147a2026b408a328e7b582c50c455b8ab628ca247c3ed091e5acc238455b945e0d54b2b822d1462539c2708533091e24140898a3489d328c4712855b09d201ec39e8a3d2a122a4451d8a351012241239ec55b0de21cf490b8a3a8e7b38942ad84e9146a01ec4828479101113a637f932f09d1156e4b4855b0de2539c519455b9c4a28ec26c873d147a18342ad8a348e7b1cf4482847b101221c239ec22f007253d451e8a3f1432136439e8fa514691cf638d847524762dd2274ca370a9617ec228860d0c2a28f4514839f0e7a28ec38d8e2f08f628cc482807b01f225a4a7a8a3f143219842e283572c3233b4248889d112a0f7c414885b2b124eb42748a389c5f28f4712866109a621c4482807b12d2518c4278a19112e17141ab86909c4b53d451f473d8de21cf493089048e7b183430a873c994f0fb47124871994e08ac51a86151452183451e871510e2518a653c9692a3a28ec4b48a350c2a28a43068a3d0e2a1bfc1198a31265e28dc269913510e321c450c4809846603ac65384d9101225a2653d13510ae1f9c5178ca71431202638b86f90de217ec37f84d3146e468c9a6849507be20245a29143146538b620b929e9c534b2c519455b8072241438b855b00da2862712c6f10dfe534a25dca3b146638942118a391c52212c51e871b08f6241403d8c8f1b8e25a41ef8a37045e13542b19319097538a61e58a329c4b28ec5199689120a11ec5188a3d0796212e51d803914622a445198e290c1a102c1f68a191c4a28dc01c89050466134cafe88570fce329c5174837906e212a714c60d00720f346de93650829389e1f6840a9c4b352c51f46138c1a04146de936501b60f3c20a43cd8a1e18347128423088e4cd430983cd0d7138963558b449c3f01940314e1d947a00e44824e1b97f6311c5d54b3196621c6ca794b3195de1c54578474780f600e459a8b3313362a2c59895ed0e8d383e1d188929c1b01ec03c4e0bac0a372a41bc837254118263048bb5045a27ca304c2350c111b3e38986ce8ca716e43294e09891e5852701c08f00c5173e28f84950b9e15bc37b94ec9c03440414ec29f053a03fc3454a69928e03045344df985fa4b626e6c50f241e5b426e0cbd7127a11e45e74dbb8032007c0454caf87f2133a646c5790d29322e28a92d2986330c48584c0580e646fca2d495792ae2f725fbc07b0072322a5e5d1f70c42537a5e3ca69175a2fdc6ad8c04965f2eac5338bf51ab6300a53ecb3500f600e45988b3313362c4c31b8b2e94b752b49e49552938319bc62848d58056286a2f2d4b70bca1b5a2fcc9c1058d16be2d78404896f0cf43ff41b5836a2f1a24ed0991ed609ec71844339b76289a199cdcd170908f603080248387393c13e90e0836b2ef423a8bca816331841bf4087868a0ccc5824081857a4f7203dc1c3023a02c40da96b70a7e08f40cf81c324fe046403d808126d6021c01c910102da0b1c24e8699135506d60e18197016208f408c93d7036a087a0e1c1c30161107e17e90b2827b0fec67840b18162047409e421398c606760ce90d30b3643420cec59511a905ae2cd85f922d644fa09ec0632322105409e80b1232208f40be8039278a06740b4816b007646741288303095e12ac2c284a1283a14a43db416b819e0354880413d816204740318d09016302c409e8217023246f209ec0b1047a484c1098081016205ac09e9191047a45a41288309095616140cf957d27de05bc27c8dc1058d04f61098119027a08f446d80b1083e084c2b68395033e13842b68081047a00e416392612c5647ec378851f170a10cc54f441f8426021c03d813d0162464411e803902324f5c16388db222e087c0b493b9093a1a6420f89aa893b32bc05a8b84883f4bfc22480b509f253021bac03914b5084e058806282ab0bfca0c413d8162083c0aa40b1adba065c058823d27ae3232058d6dd232212ac2428087010201ec197823d0ce602c427092dd083d02c6b6e919109560dd409e8213095e1274058844914f902c61ac8197004602c224ed1692db9107e52e8bdb174a533c5e940b1a32212ac24e823d00720464058841f043e474425b93b89afb59a46be4d19a5160b0c19f939c9967167c9544a5ba2ce340a2c4d3d7043d115e9eb8cfc8867440447996630b1210cc22b46bda78246d414f86bd0a0927aeb28937a86970d2c091451d839e14724e8c397072214f435b96028163020403d823d02320b1c09c821f27721284058858b04ea303225bc0b1153d127611e849d11424ee21bac1bf06e91266ab08a5a88d31dec4139293096e53821b6c36d2421100e2d9840687bb42047fa82fd1e19)) (q (ReplayFast.packedGroup 6 0x1ec619807b11fa56ec0fa86cb11fa01ec09082c70f8e00e450a85f301060cbc449858f064a369427d85fd114b17fc23a96748d9700e403d88fd142a0b1c3e385f303ea0cbc44992c90b1e0c9404189db178218c46d284fb0bfe1b2c4c681b525851b2e318812120d518c647e87ce8bfb41ac4c641f580f623f4449858f01060cbc192807d004a10fc11d81f515ee17f455a443f887e0b1a2fec07b13222b14116832f11264b24574854b00722854387858f05ee1a9c87b87e10fba1f7c41388790f8e17ccb3984bf04aa561c2fd85ff153e1b2c57142558e1e09542fe85a727a112fe574807b1322057c31886330c5a12fc7058ae524fe289a0fac083065e01ec47e88930b1e0c9403e8025047607d4563832f00f6224c9648abd0cc2152c2c78039142a0b1c3e385f3114a10fc1938ab0887f10fc14a82dd0dfe1be48ec48a5807217ec2ff8a9f15761b2e05a9688864f1a9c38a93d110fa229431186870d9507d601c807b11fa285438a8083065e224c2c7832500fa009411d92c907320d544c989890a96198416387c70be607d454f843f050e02d44bf90f92d121a9c28789871a4617fc4b392f1251211d44c641f5a59226242a583990dfe17ec19382d105ba25fc35393d110be1f743e9929103ea0dba11dc07b11fa163c0118039153e01ec47e858f01060cbc449832500fa009405a811d0475241622395ba8477464411d48fd865e1a62435c07b0072275a425d06b15c91f3e03d95ba8e6701ec4be47018ffa2b641a98916887f008400b8295181901de89f82ff166e1fc2020c0411c0a01ec03c91910082381403d811d1f9e3f547d08fd30c4200e42248adb13ea0d445db404180ee0bdc77480411f420c0c7eb8f9302563f4445791410fe24bcc8c88fbe80833f5c77480411e820414037875110d601047a08a031fa501de7e980411e820114082827b233e33ac7df40419fa63ba48c88fbf1f620104684919d1f423f5c182818518d23e4a020d1911f7e16647d8802d00f604147428fd707921fac3dd804104fa3e84a47830706c2124438040418b3200b41e487f50ea21fac3dd8ceb087e01dc0208fc9030a16dc87e8fa128ba1c0618588b91f251ab618183151b61193e19780628bef0bfcadf45c9951e471216bc39b04920b5c9d186630f2a1f3c35686ea8ab70ab46e2443f808e58da130c35b0e650236130808d233a3a42046c261233e40343278ff3204216640468e1704fa3bd40c2884b21d9023613091688117022c03d808c84c30984327806284c340842e4902304c200dc21f8e910c9e3fcc8c88251201a16042ad87eb223617dc7a8929716b20ab46a48f988bef09e4549862120291726811864f087e3a447f982a323223e648068b591ea216ac13c90150c42345a130d023087e3a443278ff30c32098415191911f3240348108b5909d23d442d582791a69098601b8251204640842ca864f0c3210fc7488ff30b4240342ad87eb0fda1fbc885910f22ca45348b885f7201e3e642bb8dc5055a098415a8f5084c309e413094090b9110fe21f807b0072408c3278ff3023a408470b901504fa18844c781852252401a21fc2cf0c9e3bd4184843f0076036c05580a50c9e3fcc3b891910b02018c80680332042341c8cc811b02fa40742058cbd0d1a2ceca2a443f91fa00ec327830928623bd481182f71fe6341c0e381e3120a403c21f900d0066462c3fa8775029e05f40c287011c2d2416327830911fa105c0f39191088923f6327830900763fcc68380dd01be354c6c980a519fa1dc42c082c70c1e0b0c13a88f30646521cadd485195ae4f0a425c10f2029193e8109023200e3424748884b0c9e385c2ca919f201a0b1c44182ad0fd6446c8858d4919263e645ac8f50909f0ab413d8cc090970c1c8034809830e47f2327c0371892401a31ed4fb00f1184e6978b188ab746b477a411b806a50c43da811b0c790ac637782b089d300cc0188e6a87eb543c32783f4897723f41d543178796389a02ec31700b912462c28581187d123e01b93e4879f07cc9e09356879b1b741bd96028777329c247436d80720db21a2c07b059d063e1dd896900f60b3c1a2818f14310d161dd89692a120f320c7c18f145e0f3c1dd896900f62414274880914761c7cb2e87ff2c12039451a8a332416576c5a2418f945e0eec4b483451456063c1a98a3e879f01947148a30877728c42ad8a3b07762864517835114660f3c24892e10ffe13542878b45146e12541e584a4879f156c51d822f079e28f41dd8a4114321c4451788710fca1d9c1a88a3109d224146c0847b00da45b426c84d5146a28fcb088a36892328c41e78a3d0776156c51d84e908ea28d425d80f921f62d121e7c3cf147e13a46a543cf8ab60f3401c890514760eec5208491146e057c50c84d900da0d5ca8043cd807228ec2748a3110962a4451983cf09764c246168bef0799124651880390ab628ec274861310962a4451983cf09760fb468084908c2728bc1aa855b14761364970449181b60f321ddca310ab628ec27483bb147e124451b884f0c2600e46e395c2909f0eec51f8a1906ae156c51d8717145208bc2b3884f112e214451e85c50d221b9c4ad48518ab628ec1dd8a3f0e2e28a4117856710a21d9450c83570072241403693472409124650c83570ab628ec38b8a29045e124462a93270b8a) (ReplayFast.packedGroup 6 0x14d44c641b591fa04840dd81ef06ae082c07880390f9e41ac0da425591fa03c40dd81ef06ae2f0407888fd037607bc1ab807b00fa020c09081191c1e095410f8673178604740fa814104760b8c01c8a1504de263483595ba84df1abc38d84f31c5a56ea12ac1ef11fa06ec11d82e3044601ec041811d03ea0d5c01c9663041613ec0788a15112621a420b8255131a1354aa495bb0be61aac5e642559aaa4c3428f843e847701ec47e889303ea00e4b3181bb041613ec0f7835701e2020c03e81190242047470792f7043e05e45e0927f00f6163c01c8a15131a06d411784d52a9217cc6fd838f1799082e0dd81ef06ae03c403d808300fa0464090811d11fa07d40a090531c1e11c46e3837d105a16dc5e0820b25ee35e49be95ba841701ec3e3841706ae163c01c8a1511260cbc171820b131a498498886ef047610fa105c2230e361354add90fb09322f0c41b856283df03c40dd807b010601f408e88fd03ea163c01c8a1511260cbc4ed85c503de0b1c3e396630416580436f89d304aa26342698fdf1da20a8c8734255882e01ec93093110dde180411dc42f2639082e0fa807b007223f40dd8a1501e2276c12b806509f6082cadd84e110d5082e2e28b7510fe1e8414041ef80f6048447e81f500fa020c97b88930232383c10f8b5922061f1c12a807b010601f408c8121023a23f40fa814101e200e450a81bb13b6224c70792f7043e440c5ac817913a6198411d89d50d5e17146cc8715073613ec2ff874510b621ac43e853b0c4617cca4e40f180f623f40dd835306a203c44ba811d24be56ea078c1bb06a601ec47e8351010601f408c8121065e383c4498039142a163c08e81f5028207bc502854b0e3a0e6c93287e50fba1f6c078802522064c74625865d0dde19e450592970d5e216c2ff89fd0dbe105c89c9687131903c601c807b11fa2854041807d0232048408e81f5028249943f287db0fba089c0d581bb06a60d441978e0f1126163c0f78a050a961c741b5839b0416282c4508157040609bc15a882d016a0a844d480f109f509be03d823b885256ea105c7d10a960e6c44986af0e724a8c1688287041621a420b9687250a26346aa8a168417224c707832f043e0ca4059865d06fa216c2ff84fa83df01ec33d915902f24c74168821f1142069c97b8a0b03de25d20ddc07b010601f408c8121023a23f40fa81410b1e00e450a88931c1e0cbc10589810376262433d915902f24c74168821f1142069c97b898b12ce07be35792650f620dba0ddc03900f623f450a820b13222604041807d0232048408e81f50282224c70784b10a96198416382b504d61f1c0f78025220635e462589671316499435787e5037656ec3cb884b0a7259444c641ef9302264411d896703de264c2f983270bfe261c12ac7092b7507be2c7853b071e2634572826f03dd08ee010898124ca1f7411d89871b4a56ea11dc9910e2a0e6c2ff885b2b761abc214898a841701ec47e87c700f623f411d820b045e088c4c6927f1439082e0fa807b0072598c47e8a1504762b1438a88cd1196020c03e8119024204740a0839b0b1e0bdc449830b0416055c881817910d22af420b854b09ae1984add8429084e2afc55d81af0d5e17fc8ea885f10ba1f4c41c882906e20dbc27a94e1090e0a3463683e108b21f0497885f10afd082e03d88fd2b7608ec03d88fd00fa020c09081191c1e087c97b8a1d0ce62afc562811d03ea050410584b109c20a6c4c6420b80f6020c03e81190242047447e823b1c1e087c97b8a1d158a00e450a884b09c2263410586ab158d08ee03d808300fa0464090811d11fa07d40a0839b00722854449832f06aa1c7411d81a7041e19cc97b8aed144e152435792650fc21f7441387d106de0b448ac832915d2197433c815f10b64a5c2ff8ae327022b741ef884b098108ee1aa807b023a23f401c8a1504761f1c2f98af70d562b7211dc07b11fa020c03e81f50f8e01ec44981210232383c10f8179063e0c8c881822d0072285438e8355023a05042c7832f2cc643dc6c587e5082e1f6c11d8af706fe143c16e9653071e09521bfc35500f64a84576852315ca200216ec03900f6285408e850f2ca607c412ac98d086622942178ae2847700e403d8a150e3a08b487b87df10f21f8441387dd06aa224c09081191c1e087c0bc8ae90a960dac2c782f7023a1b0435392d32ce6143c25f8255172e42c20a0c07b028208ec55a8ab106aa25fa11dc07b0b1e00e450a88931c1e0cbc16e8c5b043e539419187c72cc652cc6c5838706fe105c34f8389037617f45628ac7157e08ec50e45fd86aa55e457b8aed144e17cc64541bb9302264c4c589670be61454b3f414180f6163c4498e0f0bfa0b743658025027206ec0a046cb80f6163c44982dd007228540df87c72cc6539405b837f2966105c1c4843f0c020d4cabc8a1712ea282c2f996668c03276c4ee896b13aa08ee38a823a887f0d441ab82e3179a2f0c387823b8be6145499941f580f623f42c78893065e01f40418325004a10fc0fa823b0bfb17f41a88357172517f64e58353138d08ee0fa8083065e01ec47e88930b1e0c9403e802504764b2401c8a15073617f438a85c506ae0d4ca4e8d9913a61a9c330860110b621f431185f30f8d18061a983570bf617fc30084fb134a1b7c59c842f1abd17f60fa823b11fa))) (q (q (ReplayFast.packedGroup 6 0x1fc43dd886100223ea47f88f611e1202646fc828d04bd00461d782a31f4e3ce47c682450b5618cc0628794801f000c0788141050e003c107869700620f243f587f10f76218400885f322d20bdc02086211fde55d483740419fd255d482f40118d2e3fc415391690f560bdc8388f090fa218cc6fc882525ae1962007c011050e03c400193d7023a05040998121023201f40418039020a010434b803107921fb4887800f20da41747f88f6108ba16ac2e382a720e23c2438b939f0f66220441281cd2279003e12980030072020c03e811902420474078813302824f5c00880410d2e00c41e487eb0f760194082800f089202d48da802506d6049409c80bd05b64c7c31d9062817b00c41e487f110c21fac40c8ff31fd23d2c7788feb08ba525c122924b23fe4ffc2498c4f045e02f46b892e6801f00c41e487ed221e050409980f100ca003c7f98fef1e9616ac2e386851fd9003e01c88e700f627d456d803107921fb48878105001e3d8c82f906f0b561174a4b85c70aae1144785867f02565b8452d400f80620f243f6910f0fea1d743f587bb075e18ccb5e800f05b60b64063836b1ebe46d412d964320a9003e007812b025e04c4061822324820632063c6330f760b640ae80c704ba169c1a7827e818f1eec31982db05b20ebc68a85c70f2a1efc34185d501260b5c12d92448083410c7f290411eaa16542d5916905ee411477c802f0256031c224903901360102063cef90256411431980b5236a00941b58139263e40f43dd848b111203162f7865880830bdc56d88e9008217642f79039236230a2020c6330492514c3c987c50ca100460a0830922d1000e08e80f1028204cc090811900fa020c0828041018a000c049809b012e0254008869707921fd43ae80c7033a01ec041807d0232048408e80f102820094099935502f6071c68a88bf22d2316c8e1821f02ae06ec0f781b50e3a1c3c58d41ef8446089c4cb41bb873a0e6458241b584061e2c3f2883f07562c4c5428b14833b01ec0908119023a01040628093004a0414001869707921fd43ae80c726aa025404b8d15007222fc4d091691616316c8e1822302ba0e745a682030fca372c58b417ba8263442008c1330282020c03e8119024204740788041018a024c0129355012a025c008800f1a2a410c7aa820f1fca01ec090811927ae04e481e863b208216ac2ca8d0b023a00e445f89a122d22c2c1b58c5b23864e2417b904502ba0c3c4678b4d031e175c2ea86c704464752062c105041640ec82190411eaa083c2ca85ab02f603143aa875d221e204443b85c70902120c8ad91f70cfe11442ab90390ba6247c3a34041820a0104105903b20863e74820816310ea1d6c062817b805e3be2020cd150072041400180930136025c04a809919c23e8c7d38f3919be01047ce8fa90b3216ac1e4817b0c42187c3f6845d292e174c2eb85d5221e08a42288fcb004a171c10f93550e2e055c3208b8f23a9050609980f100f60474090811900fa020c08281410b6206d40dd81ef033a024c012813718f60264670419d833a083c1058e9f1d361884750420fa076410c3109040833b07d40ce8f5b20b640ec66887ae833b082c8218f9d20823d5481f819d208a058c2d58685257d082e34b932883eb3a7c7378e9512be1eba0f7c135056506d60a0807d036a2d545068406836b020c03e811902424f5c09b80250282047409992c907da06d45cf93d7024204640f782f50b0a26da0f7c295058d06d610f8c5b036a4b24201832a836b0bd49f6858b0c7e13342034141828204cc078807d010606d409a902a8377504c05a89a2836b04740908119020a04d49eb9191026e009405a9563089206d474f8e971d4239bc6388e98836b00e481981b5209641041f19054836b1884354414181e204d4818811d01e204d41598105026640ac0a08e971cfe3a8473785a90b2a1884a1c886d10ea21bc8918817221e18bc24185c709a63a720a0c0f1026a3e6c08e80f1026a0acc0828133205640cc04c85950c42176c0b18bcb10da21d443791230eb6443c062802f1db63bec2d5862f0b8e134c7814135860a45a2099c0392cc604d434c807b023a01f4090905327a603c408c808323ca050415981b5232211240dd9159133a04cc2c3840a837704dc18f8cf3004904ce2388427084a16dc17581330b2106d603d811d026a03c415981410d3201f4829825700ca00e43a38a8b16662cd4a278dc715f61e8a0a0c1350d3203c408e930d056600e42998a8b1666542c59a4135a3ca45a40a086ef026a083ca55413580f6047401c808300fa1a64b318141026a1bbc09093d30d564b7436a931d00421c2c078811900ca087c05b815702f206d4217940d14fe292c6b395cd2aa506d604182510b4216149a541358dda0bec396927f02690506930830b0d32047403e905301e2020c0da86c10d561e9417b80392cc64f4c08e8121023209442d083050282164c53e841d19ae5bac1e087eb0fe21eec4308537143e3faa0dac07d0242414c9e9811901060bec10f8171064605e422d82510b4213e20a0c30522b24792078c07b11fa1f1c0dd81ef06ae03c403d808300fa0464090811d11fa07d40a090530b1e00e450a88931c1e0cbc163966304760b8c0da8255229219ec8ac8179090a4c742a888a1016633c45e185b10d5e30546d98905179a) (ReplayFast.packedGroup 6 0x3012041c083060e3c6a191d1cb0ee107962cd865923e20f120e9d1b51b8a0ef491a400b821e00a43a8875d00e2002c8bf408386460004183830305ee0dfc04181e51e223c641948ef30c661f64b5e8f170882074c2e985db10ca3b9c1de8c5883a7166c0e941e58106000418383230bb2166c8c88f0d1e321f640e9c61f1e25020e000830706063bcc31982490646166c54781e501063c441d991e51e323b742d5879510da456c7894083860e32741bf81d30006184c01d807900fe00941838c9d00f2020c3098a8f17de479419340838bd23164a9d80831b2507961bf8307193a174c2ed81e51dcd074e1bf803b00020c1c181808b2322007402b80551e1a3c3c76e85ad075e3bcc31982490b36074c2e985d90bb63c447738da118b24e04690437f860e3c4c78c80010b360c1c8c88f0d1cc200c41e487ed221e0c8c30f86210aee171c3428f14865346447864323860e3c64183800106063bcc3198249193a0ca417b83231bd226dc2c1837f03cb079462c437f860e46447868e61078a0c1c17b800106520c0c77982490c662d6476e85ab23223c341d7859b0fd61fc43ca88610bde01f2191cb591dba16ac8c88f0d005a09ec19185f325f10dbe3108f1286cb19648f88d84869f000c04541e59b420adc183811d2a7606dc31e8d2d03ca1bca191c02d064634d2194c307122202e4000859b06060bdc19791910ee23c642c08329048e176c64f8c9b1e1a3bcc64e83af0c660d3c6f487d92d7a3c5c6c287eb0fe21e542d58edd226e01646b588610b4a18cc2cd865927b21b1c36186810b7a216c3c087dd03b20ea450e434f9e1a0ebc2e48edd0b5623bc3f58df086530c1c77343278fee047422081ed01890c8e1d7859b0bda36143f587f10f2a2184329431f8a9e5902187c47528c50bee1ab93a085eb0e8c33d84b885df57b401c87cc85d702bc07e843685d302a48c242e38946428216ec22d10e10b6e1d0949a85b3000c96542c1800635ea02cc0591b050afe33b8cae856708d42ab897300f6241a150c47b0da10a6e11c8d1a852f167452188b4851b06e429592c51b6e108c656888f18061be437e8507037a2fec14b87112d3e121424a828d128a2fb4239823307be0a6c11b930b13cd0a6e8a5855501a2325214bc1b90a56046449f8db708461be40de90fb051b08248a580fc823303cc08c825321f61be46db42818d6e15041c686da84ef105c942426f96d22d9c6438477104505ee0bd8b0084b701ec1b0425797b614445e9425380f601e434c82530006095c13b8cf084af000c0328039136a01eca6c8ba711262f1411683ab0fc21dec3d0825702ba064ca5495ab0b8a0a1212bcaa917022dfcab98b7c84a7000c01c8ba70072000c129807b29b20d44ae7425380f601e4129425597ee321a129c00300f600e45d3806529b208b44ab825325261dec3f0965722aa2fea129c69913c508ee4588bdc841f08dcb54420d822a1da4313420b84161c5c38c8ba884172ff438f8bac836b06d438e8713185106d65db870f177505ee49580c1148d032629f81ec8003032477191911e4600046f781b51e6e16741e487eb22160b1c98a8f3481932d64777800100c60cbc0bd8f370bb6464479181b50b3a39ac1518099138a032478e86c1038e310a0dad1911e4600b40da41f590a6126a0f7c641296906d60008dee831b16742e1417ba25e4672000cf351e6e00043108f2c800345a400080371e6a06340458ad100aa05ec771418d8002000c1674001806e3cdc79a85950c3206348c88f23136e160c65d80011dde47b45ac8ee30b56067478582791a6a2a9427488631b42442c1569120833b00e4359829f00f201fc0cc8197193100068b4912f036a000479b8f350b2a18648c88f23033a3c7479b8f350b2a18648b4912903de07d47718279061a52820fac9b70b0245a48f283eb11e606ea0f7c0371e6a07bc8b441b5806e3cdc79a85950c324644791819d22d23c7489781b503df16a42d58f251dc6015c8fc906121fa0ba40ddc2ab295506d68c88f231e6a3cdc2ca83c90fda443c30c85c70d1a3cc20cec5db1cd613a41519434831b06348c88f22831b3cd401b803927ca3c942d496311dc6022c02980510f6a36ec0478619136e45a42c180c5053a25c47358d1702f709e48974141821e286a00dc01b00c504ce202847082630844507412fa24a448c0238453041a0fa202dd28b067e016c68c40f18fd61fd43f6910b0ea20d92063d0050d924002062c2cf058e183c16140418d3206dc02081970d16031c6a280c5070d031e063858d0b0a53bc3938344818f010403d823729d60d7c1788dbb032e1a2c16382bf1a965232062c2b7058d010694e835f046e0e8403d94f5018a0e9402040c5a21a461c0b48815253a0d7c0db8237068a1c9c6a28693070e0e0c336866b15be0b1c2fc829707b6164205ec46b058211b2041c1b7046e0e24a7d8441271101f62cf865880bb000c031404b80061052007c1fb11822444025805d075e1fac3f7916500fa30c40b18faf1e763eec7c782450c66003a03ecea71d6a3ac474582ef1d01017646092011221000e70680028083168c02e4003a3220474078813300063a6c74f8ea10c4207d2008c5db22fa50e2007c599240237443f885ef22b9000e08e80f1028204cc001800f2dd645a41d7869700620bdc66b83c90fd6)) (q (ReplayFast.packedGroup 6 0x1248409191060e01240a0819d02d641dc310801103f61b2429f907a80230c1c02490770026299c0088039021e24220fdc14100920c1c1818ff501060674015859700260bdc44a419d8092003c18391911c5505ae8c88049060e41fa0a0c049060e032e8c8907c8093020c0248013227e1fd43ba869d05ee318c0078307060638444048ffe8093318c041801306060bdc1c3808c80270c1c02490b300920cbc17b8303060e020c00791910026050405c8213200644fc3f888610fd61eec0958633117237e49ec95bf00fa42c471c870d0446061c36480cb28964b6a024c32f05ee0c0c1838083001e464400981410172084c0248e311c7648043f888610fd61eec71e8621006601343648e1118d222e46fc9115044605740c9923f25b501268c8821300260cbc17b8303060e020c0078141033a09c40fd8d850fe221843f587bb0fea02e401983af04fe401469f941d025622e46fc91150c664f64111817f06d606ac03e86810d064e9447592a502d60a7430e85b9236a475416b80491f710a760fd8d850fda2044019819b08fa120c34d80eb27a909fe8c8801304260cbc17b8303060e020c0078141033a09c43108d850fda204413f81050072355c428848308a2061c2ab96a317ce1b2470d427f838e464419782f706060c1c041800f002605040ce821304e2188405c80332a7620c405580a5088a2c24263829d05961b7c13f429d997a09fe29985271282356c49a4271810636143f888610fd61eec3fa80b900660ebc183830305ee34cc84d8ffb1a6204ac6348df90c664f64111817f06d606acb5e877103ae160c3c2878118b21f243a08fb300921a6a0cec307213a46440098d850fda204419782f706060c1c041800f0282071c0ce850f0dba111485a80ab0c4220c408280391a1e120a0ced191002636143f59123065e0bdc18183070106003c0a08033215e42d42208621212a509c84694471eea066e13d92f88283084c224819d04e209fc90087eb0fe21fbc3dd886122ca05040cd404d809a131a0a0c21324021fc443087eb0f760ebc0a08eb31d6a3a2c6348df90c664f64111836b00fa1a0434191b5053a23bc7404141a4021fd43ae8033021e050485a862110aa34347dd8b591ee905060878851030e429c0878851030e05fc0a181c924021fc443087f50eba1fac01983af0c4221540a08d5708ba0d7c3dd824911724f648f4839d0d0641920cdc19b1bae38f471d8e110d0a07340b1863318d222e46fc807d02ba064c3bc92d684ff38c401983af1b0a1fac3fa87bb0eba3aac7fd909d049204ac6348df904fe0dac8da8dfb282a3eca138ce392132084c44187eb0fea1fc43dd87750eba2184859900321623ac41388633025622e46fc88550cc601f445792d70d8e51321d0cffd1c66427c145c12b28090a2634282188027071c1d180118426003c0418307060641dc7158ff520fe420483e8ea5005618840088f6514122d5c50d8aa5020a218ca9d87bb1f5a2a241448df880230c1c83e907720fe188484083031fea18cc041812b001e38ac0158ea504260bdc00890732c4e0e84a238427020a20c2008c62104920ec402385a916b23eb42ed80110f26233c14580128747084c0078083060e0c0c17b80b9005e41dc7158ff520fe420483e810f049204ac319862102823d941d090730b522d644608fad076200421d0d0fd2c4e0c2c2288d4286bf3d345ac8f8e853b06ac0eb8c7d1d621e04142c5a527a109fe05d8067002505ae109800f01060c1c18182f7065e05ac71d907f2162424c69f90051a8200ac1d7920118d2106c124812b0c6656943f5817f23d20d94341868122161eec3bf86c511ee22e43e48c93062505ae183850f0dba003c041830305ee1b2413f8e111fea3fe4801802b0bb22adc0b591f30c3217144c1427f8d920c1c28786dd0426020c17b82490c6622a44448891111a1fcc8b2913f20fa41d41d985d922661e542fa86190b76260a0cec1cf033a3a9475a8eb31b5e3a2a10fc333058d0676017819c83a70f2c1b6419d805600cc6ec41919aee227ca6d414b8b36167c83f40c9844e50fa028c07b1b825424b17401f8fee0474309400f801e00dc128858323222a3c8f28083060e0c0c17b805100f205f403d835f032e066410993d707060b1c371801f20f241f4840868506da2ca2028c05100f1022601b8057106a014e001808880a30c0c183808323224f5c007803704a2160c1098a8f23ca0bdc0be807b06be065c0cc8383058e1b8c00f88c120f241f484091ed033a503a00fc60f23fa0f1c0e38125025603fc6068e8b033a46aa007c03704a2160c54791e5060e003c08e805300a206640cb811d00fe007a029c00f023a0644047405181161ed46dd805112e23804062401fa7ae184c00f80c926c9007e3098b1f043d003e1818307006e2a3c8f2919104a2160c007801f00f25234183803706062a3c8f2919104a2160c007836d003f2a3c032832f01162a244688b07003a007c0298e0d011e2474588817d06be08c4594871907561f843f287df0f421f6c43c827f050a16ac12c89950b8a2be43078c0d053a0a7c0c783bd02962c8c5958515299e1b349428cab2839003e183830323220e0c01c8037151e479417b800f06da4f92007c2130892074c0074387825647fa007c00f1bf50e0e70682ce86ff32cc68f4327808e) (q (ReplayFast.packedGroup 6 0x3bdc0ce8de91e323c6c78986211e2a1a3400091690bc20bdc2bc89588107020c8ce400f9dba3c642d5819d1bd245a400780011dee1a1c13c8c64833b3c6c2ce81e51cc2220c3fa875d1e2621547738b59033907960168f1b23161fb48878f191e36054c0008ef70d0e09f41b78572833b3b740ce8f1903af00b40cd419d9e36167430c88830fd6442c022819d1e32213c165419d9e2606740e4c0032b7906768c88f0d0072041478d8f190c422f5c0ce811d1bd21f646ab819b08a23b74b138f0f22e609f40a98ef6833b00e478d8621164e3c342ce81051cc22444224803108ba3714a4b8557056a11445688edd04a609ec6f4401fa7ae007a0c9c5150d4a06b411387e50fbe1e1c3ed88792c1e075c94184f10d9e46cc09685f3187906464f889f512de23ec4bc89f883075a7c211947882d70e7c60e4153802246720a5c6c90ae905166378cb482830ecc04d919a820f248c4df89fc81c332948d440c38e3a54da051c1850bed01f63939294807f0114a228685007d0136026907e80eb00448b4403fa37e00fa026c04d2976390c8688011049e3c84a7e8c2320160bf414590cc809b0134a5d8e42809b342475e804d21a200a403a80c100fa0b1c7bd82ad008a09ec60b407580ea3dec03ecd091d7a01340e393d70022310c1638db11e420af418e81cf0da6433a03acd091d7a00a46f9804d21a2004402285ab04f60b1c54088c71e420ab40a28262809b3c84a5d804d201604ac6848ebd005e004403a824f049a160ca7e8017053e0bf41b592071bf101d67218d091be60134805812b1a123af401790d10022523ca7e82c705fa18cc15680751ef636c4185920880eb01142d5827b1192098a026cd091d7a00bc6b18d6121a20044a5d824f049a390c2c185851846124400b80191f8a37cc7bd82f105e6091c02285ab04f60c2c1b582650f3a1e6c3ad88470f520b1c156833f052615f42ee90bd0bbe1cfc21d8127025a04a427290c9018613dc0878107021a433c10184610a361f949b88aba808700e403d898e8027464486a401180fa020c009812b060e0bdc00890b5232242042ce84eb2151004617b83070106004c03e91910022050483e830723220bdc041801300fa00440a0828b20f100fe13d88fe80234644008807d0026020c18382f720fe220483f83af1a7e35040a58633005604ac89f95bf23fe1fac0c1817f2b4a0dfc3dd870d009237e2008c307007e3acc88c8307007e3acc69f8d41002618cc041807d005604ac124801105ee41fc0a583af21620d946c2882518d2569438687eb038e060c0bf86810f7601346fc93a51f7206ac02191d50bba1694325403fa32200fc0e3859b002618cc03e801101060c1c17b81411d4a41f401d807524920c1c00880e10bb63a9401d93d7010601f401580130256092483a80a31eca16dc89b80df023e527a0a0cc69013a061c69b40e19d4a01347d640758b3618cc015812b049234cc04e8ea520fa01d402685db1f5902762cd863300560dfc89f95a50d8e1b0c3f587f50fda1dd404e40759d4a41cc01d83b1008e16a43c8873f0126038201fc59b002618cc041807d005604ac1248011060e0bdc0a085db02d601d401f907d20ee18840a981910ed64fcc83940758b36004c041807d00560bdc44a8307001e004c0a085db082605ac2cd86330d9201d483e90770c420646041807d0056004c095800f060e0bdc904815306161db487e910f1eca28245524075802618cc041807d005604ac124830705ee48240a9830b0ed61dcc44893d921fa01d43ca83b50322428c251909e832344541718dd480eb00ac09581530ee62244319920919fe061c88a8f71008a097403a40a38766028c998416b802620940414141810601f4015801302560c1c17b81530ed61dcc3dd88911bf20dac0a091151d620c8c7db4141860e3ed41918eac812b00cc1d78633025607941e295bf23fe1b1c36187eb0fe2088c0e487bb10c222e46fc93d902ba4b5c33187d50fae1f4c3e4820310be0c4c04a85d504bd01f600783071c76464400783071c7a166c0098c5f01060bdc1978e2b227e1fac3fa87f10fda1dd4430807c818f00cc1bf404d807626ba009c303060e020c00982f7011a401402691911fe9013680180330b360f243f888611ff6031c0b5401386060234007808305ee004c026900b203e385425185970056405c144901a809b013418183071ffd0136181808d0b36004c0078083060e0bdc7fa90031c22128c342802b04320e82009c303011a00440078083060e0bdc00981911ff6023489f87f110c2318c01981930cfe01343238141200501360268bdb0c32188429a8c1b203201ec5c1419397b251dc5d19002832344fc3f8883310c21fd43a887750066407c70a901320361a140c3948109c617442bc8a1308f61a520b5c62100990506a408ffe80fb18cc03e86c327b21c343dd88b90cc631a40ae8825044637e40d583af013a38e488a814103260dc43bb828511dd02764128c6904461eec6fc81ab117218cc095824900660ebc457814106e2176c3ca804303221694a4140438086027439741418cc60e740ae812b049200cc1d787d50fae1f4c3e488970406217c34d94db23d2169430d85d5055e181a024c1ab279a4a94aa288ab1882010c1014013877e0122008c01100260126007841480270f2c008d191060e) (ReplayFast.packedGroup 6 0x1ec4b78a7309b2098c53a8715012e57f42878a570dae0c3a04bc07b12de01a442b87e72be6295a035c069007229d438a807b12de01ac539946310ae1f9c16e8a2080d701ac01c8a7507764c445368a790bfe31e40c7406b80f625bc01c8a7500d2221c3f3930314ad01a653b845d0aae01a4058816100d625bc26a8a6f14ba0a8400182d305a219bc1978c51012e1ffc52b42d38cde0f4462884c508210b467048ce285432884034890b00d625bc058832f00da0a841b78a56854301ac4b7806d08ba01a453a847b14ee058426a8a6f0cde29742ab82632bbe54a45268485092a1f2c5388a45054218541d28a78836301ec4b7416188ba02c41978a57188e143c0ce84ae81631a6453b40978a1e5b4414b849507e61ae2035c34500d301a4536969b14ed01a601c890b01d6117423b845114ae1c7c1cc823314ee230c4628a212c1625bc52e80e314de11bc032806900d611cc8aa87ff07661f843f287c90a1a29240d0835d149a059c33493b1268a0b4c0b0820304f60b4452981a7012e1cdc39d81b1228202c4276814d22623c9a239c32f0672521c3388a4c88df29dc075845d08ee23f4b2e445d94ee29cc2378a5d2c26063c22e8a7888df29dc4ec8a7286df242c53a871d14da0dbcb04445f88be25bc03d890b0462063c236c5f325a5117e1168355031e17cc33a445d877229bc01c93170e56242c28f8a5714e20e6438996790d4a1f7431494770bf65a0c53b43b9877229d401c8571262e1cac4858a57040e143c28f967907321c4c53887e50fba1f7c35287db10f2351c53b91b31492117409d85fb0c5111766a38a770a1e197433184cd149a1214251951106da53e452943b9877629b452b80e312de17cc1168da712164c34287851f25a229c2187c22d06aa559c3f2879714e613641878563183e18dc52e8a6d14de0fb424a849685bb0b7452b40e394ae01ec48580e300ca11bc5108a4d19e219ecaef83df14da117469d832f06a629d4a438a7681c7295c22f8a7701c60ee222fca572da61c6433f807b121608c41d587e5101611b41ef83ed08be29b463b8a7488db1c6403d890b04620eac3f2879708da29cc0b7934d2d62038c53a918d0a1e2abcb68446f80f6242c032808514420ce422e8a6d265e0fb437f84cb18ad038ea848a7303424a748d0832f14ae11bc07187fe88df01ec485816f08ee49a453640e3aa12474c0b7850f25be038cb68445f94ee1c6403d890b04620eac3f2880b0f2e11b453983df07da29b422e845f16da019420b850f234211bc3fc96d088df01940d091d301c71c8c1b683d101c511b6a848344877329d4b3e83df00f6242c0b7846d14da0ee452e446d8e3a31dc40684618fce535222ec23101d61174b04916d2cde1b843af8a77100e4bb4b3e445d88a204141b7847708b754245394443840a58ea01fc27b007d099e2d68266826f161c0308136887f2d1cac98b1688770c8caf744379bc2253a14cc2b7053105ae08e80628137026c0b5409d81360272024c09b0091025604d80948853026c8ea442781362efa210c09b0efd107604d878c8837026c3c742038136080a1a4c09b0e810cc604d878a8517026c375413b8136216a078c0450b5603c2043c13b0692106c1458087150e0cc4541441b95022bfc09d834906720a2c57e441982da0972203c6ed0e46366a174ccc3007212ca0e7c5cf0dde1bb414b409b839e026c6428da3080e353401e844308323634246881d100634cc17481e719ce10846b78d7e8833073c20384a31a99101e04d8c85039e368c6cf8ca9080e079c6994407807644fc3f59125083257bc6bf41cf9b46367c6ca81cf1a9a146442287f1227e32a20e7c09b2232321204dcda31b3e106c6ca8ca90d92101c6a68843013635fc36485470a3a211443988a719ce02d42f481cf005e166c44a8cfb28e234ca20dcda31b3e364420d8d4d083a366220dc41b0946363220dc41b2322353220dc031244d026e04d854d0a92210420d441d8a96151c34284db185e37c220dc5490a8e58f2203c5490a8e532c65b4403810a33da1f5c32f07d356ec3248671290d0f8e318864f000601ec54d83e300f6193c001832f0ce230e46b243e38c9e000c03d89ba87c3154c141435180f600e45bb807b00720d4419c89c2878f46548a943bd802a00746f243b3846252f21d8c4852af50e96390966911390e8e0b7916e874303dc1618287054d04de012849f19d102f611c961b017a04dc01243878292003a1bfcac525c22bc21b7c90b14da11e453a431fa7ae0c7a1b2d3d71a590d7e9eb8cb886534f5c2d74081a7ae0202191d3d71ad50c1e9eb86e285074f5c1414137a7ae04da14dd3d705350c0e9eb86ba85c74f5c36942d7a7ae35e208bd3d7022d00269eb800885974f5c6254139a7ae04e2157c47b2b250a760d68ca2852f4d8c24a953c85272c9c0608a66808301041c9428b8ce20d7403d846e851308b46d54285ab762c345b7426d8b6a09b213fc9cf00da2ae2138cd03007258ba132c187052d098e117822314e5097e1688d96844f089411389cf00f624da056d3d7015a2e2212ed3d7046e12f2124c02f153908660b6916e83f719bc9b141e582be1c7c26a951a82374f5c08d419d8022467a05ec0110611020e9c08dc50179003e1948f1b001e3c6478980831cc24c943f7916502c62d6477340838106))))) (q (q (q (ReplayFast.packedGroup 6 0xbac4fa8105261a064c157c51f13e1097e2288227139e02f44fc82eb13ea22ec45e88fb13c203ac2ff870f0732372cb0489fb282e25741d987e50fba16fc2dc85eb017e202c231941b0e920c843ca86a10cbe04ea0fcc32f084d06c693f8068817b02f44ef40f58cde54b205ecd5503f2266c17589f5139e27cc05e88fb1876097c550806901820abc1b79601281902f64f981f905d627d44e7871d017a01a493287e50f2e03d4a0682d51ae648dcb5c89f081eb07e44f989cf05d618248e695930a1e359c0d88c7301ea0b544f740f5939e0bac4fa81f913ee198407a89848363273c17589f5017a01a493287e1104e07e44fb80231b8e323c0d889ee85ab000c6e3960107da1bfc62986110992128c206425f939e0bac29d89f302c223ec4fa81f913ee1c5425d82d50fba50343e8853113e2498c1c7838d136227249a8873904be26f205ec9cf0a7607e44fb83d3071e008c1f58239000603e48b383f101a6033497b80bc87d727cc17589f513da55cc4c241f983f227246be838b07a507e60fc85412cd21b6c1c783d283f335f40fc836b072107e6b5689f10d5e59a4b01850f012e27cc034872105d627d44cd89cf03f2494c9278d23134e23ec6b9828700464e0419f85cd21f9025e3908535012d0f4e8b4806306d20fdc1b042eb87d6273c4a189f30e3e00e447d91550fca1e5c1f9953513da1834aed89df128627cc4e783f3188e143c8aa87e50f2e00e447d871f2a6a27b49c5863505d60db41d242eb8372214c98483d307a246548fa8dff0bc610b41758cc887e7250c4f989cf22aa1f943cb89df0e3e00e447d823128ee503424983f30aca514459043f38a1e18d424a83f308ba0f442524493928651dc4f989cf09261ffc28783c689271c8c01c91771641117631a845d271512462ff80eb18f25aac4fc853b00d112360369608891717cc4cd4285850a2a5a243cde312a502a601080a9181911e603180351c0650dc239c0d119ed03862cc80e088df00dc031445f9eee553485b4427ab76583432440fd81fa00943cf80b30b11073633892b4821b306ca8f962e813b0bf404e40c7821a109a024c63300620ebc17e88810256031c89f882505a631a43f581cd0e1a05fc3dd80491bf1117635c8cda88871c6438a8b168337094c49f40b79d62165c7498d0505ee003c0c4845d1bae00dc8c88ea50066462468f91fd01c2066c8f9862b0fe2071c73881250d8220cc02a834f004a137c2718b5926ba110c25885570a2e02dc64b932d1d5d11760078e9303121a647588d0500ca09f40d0899088b70d3c03d963086330684b1f803519ed022e18c8d8480a7014c045434f806e2de402a834e88774de4600441d856624e452c44119abe0ad45c243b980f6277a1d2ce1f1606388a1b7c9cf13ea23ec6ac89ec847f08fc9e241918322266a1a6c9cf13f24b344f84335939e27e4a6789f0839f147c0e7430f887213f428086bd11650c269438508860f1bb42b743038606078c18342f3a7d616049fb42dd9aea0da216bc1871cc90a661a6861705310836119820c854b030415291a70f650a6648d893b067224c20cdc5992be9058e224806880b33bfc02c91911df1016678480590c423c1a02cc1631cbe016477283bf05ba3c1a02cc19b1bce3c242ed81631cbe00ec1df8ef71e0e04743b89169060a0bcc08d8581225e2de48f280592bf605b48ac8f05087626b4205419b82c6397c01d802d1e0e066c76d919d00023c242ed95fb1dee3c1418281e72bde3bf41be82d71df64bd487e41639e0e3c2499287ef22ca058c772830905322d6476d4309a64a1fbc8b281631dca0efc5ac82f39df218842cc8edb0b560bcc72f917b0fda443c2e380010d0a3c0a179cef91db616ac2cc82dd1dee000477285db1db6091477c83af026a3bc431984d10f210b767848ef90c4202a45ac8edb053204743b8936522d2160c62c83891ded0a666f38a1103350a0e1b98c5901524b1c2c6829905e65344141801902e2045cb5f42d7a84e114cb4287fa804f45a406f839723563ac475686191bae018c16e82d71d4e16a48c8824d1d4a3ad401386850d290b761cb80df235637b456442d7872e46ac06f90fd20920c2c745824d001e3ad401396ca84b3096444c86e706250b4e31982fd2b490b463be9292854316dc03082d684c70c248ce410788ee041a0b0d263071e058419793bf066905862a096290b1d038e00a801d11f24ad2058c721012f59a436b406ba6261072034c069012e02c401c890b01c625bc115806b14de135c510806d25261dec3f0943f14ad038e058806901c601ac53780391216295c0b08a73012e4b8423b8a6d22aa1f844138c470a1e0b1c3f481b187be5b7cac04161aa1202c2071c0b100d629bc03484d308b502c60358a6f00d229d405884d709a625bc539856d14f2295cb15850f0a3e117c3528a70816301a433f8a21199a29d404b806b14de1984348889f0fce295c04b96772cae06c4485409794ae5b4c034406b94ba01a4035890b012e29cc52b80e312de0d5426c884d05aa11dc53a8a6d0162058452640b187da46e410b80b082c301ac485809714e6295c03480e312de213423b8a6d07da57cc3f0877b2732019420940b18cf645d204bcd55016101ae01c806b012e1bc46e38ce3262202c653c83b9031d025e035803924c2338c6e386f900d2) (ReplayFast.packedGroup 6 0x12541844103804650aa080c09b0e0a297204dc55704e2006c04d8c8f0a1e017c0dc86f90bc60d7c080817519a6121466d807b0ab22dec5e894f710561f9c0818bdb075a2e92081c16122aa2e9204dc50f0aae09c402f801b01f203ec2af8559013503ee3cf86f9251d026e01c8bd7047206e400483df04e20d7c217842d08ce03ec080928b17a2178c0b8869f16f60c3c957866916a220a404d410188024c8207dc0f905364c8200dc05f0aae143c60d801b0d6a454a00dc55700be157c2b085590a1e2f6c28b806901f62f4400d810107be0cbc2ab8ba507561f843bd8827255e2dec081835906ba206a081c32f017a587c949410187fe09c200dc271183603ec0dc860d0202510c081801b08e104061388c1b0372183409e8471021a006e104810103d6048c00d413d8b0203ec8c8928b07fa018c63580650372214c09e8035199e49dca3d80bd16f619f45d2413d951a320a091c209042e07b400c830326a5040e9fb806281f71254254405f84ae155c138855f0ac215642878bd30a2601a402f8c1b058e4e046af8411251603ec0bc832f22de058207dc3a515922e9407d860d127a040c175835906ba4944089c0372961040e1d587e10ef601b4b0392930402055c5e88ddb027a0bd417282bf01725aa42c883db095d03ee49e8bd30aae082411b8cbd02c202f425d841728d2581c3f291b703fa05740af87db172a2dec5e886af2292121427a405f84e203e411c807b02c20e9403c81530245017607d805d15e2040c6aa805e8207017493f8af081f70174578968115b9017602e80fb158a017c56e805d0aae03ec3a18af7144e06540c98aec81f72a54089855702ca2cc4579805d144e08a407d850f086649b456e8c2124de105c57184750206246c03d8ae50ace06a442b410381823114916930081f705945798557020603ec0cf41038aae05945988af300ba289c114807b0352215c933856308ea56ac572810315c506a63f392651589044e56e8ab502ca2bcc2ab853d158a4dc408987e512361f6c5698003079606a49b38ae308ea193c0e941a980ba289c2ab8aed08660a7495080b9082e111a089c55702ca2bcc02e8a27045244ac9b8850f08662b740828af302260b349398ae282cb059456e419fa49e2b120b2c039123601745138a950182059457193010eca1f8c9b88ac482cb00e448d805d144e2a540608ac5058e0a749398aec80bb059457980391236017423b8ae30c1a067caed8af6833f059457980391236017423b8ae315a62b7456282350aae4a443f2819f062e223c3cb8ae515da1444351405d82ca2bcc01c891b03522b1411a805d15ee4a443f2924f0ece2b742888aed00c6223c0e441658c320b3c562855700f60594ac995ab2dc62b720e9c07b06fe0b64ad5416580722bcc23a8ad315c62b740018a7a80bb2b14ac98557058e017448d8ac500c601940b2819f15b9059638f855702c256ac572960902c9017603d816106fe0174ad541c980ca45b457141a995ba074c569419f95a6460411b853f25fa067c032808500fe0cbc12e820f158a039405c871f1bb5065601c891b1ab6493c8e6847702122b4c57184b5062e2ba20c9caf10072246c92791cd08ee2b4c571860d0846482c235821107da2b946dc8194832314cc225405f859e017c2708adc80bf2bcc57b8ac5144e2bc43a192b3123601ec8e6924f00be56ac572847505822b8a0b2d60115c505463cb87251b7e1f6c3c382232b3a06b4942818108aa080a081c0f900060fb49359269081a039e6b78c4c817b0bac4fa80bd13f2039c4f989cf020601a495988fb0392277a081c0bd13f20bac4fa848b01ce27cc0818287139e4dc43ef87ad054e266a081c0e713e602f408181510472059428795070c6905960a882390322040c07389cf13e60bac4fa8ba113da03e40b2419185d627d405e848b13f10596091800313bd040e17589f5017a27e424580e70c12273c17589f5020627b46b985ff2b91040e05c80e70c12273c4f980bd13f20bac4fa8103134e46ec47d823901a6033407c899b05524a444e487df0aa621e48818c3713e2522ca59838903ce0f3a081c1030c2a0cfc0a8823901a603341508c8e82a30bac16740e7a4fe01a40a880bd05d623ec07389f513f2266c0c880df0be6030428f8ed482a351fc0c989f681cf1ca4add927f00d202f44fc81510cfe51fc47d80e705ee06a44f8851502c906a60a8851f2b51059605e89f9139e372c3ef88790fca1e1c17589f50e1e27c419a834d0d4a356cb0790f5017e361a073c9b1017a27e493f8069139e372c3f1887b02a251fc47d82eb13ea1c3c07389ed13c212444cd40e7817a27e493f8069139e372c3f287db0f0e277c0a8947f2c4223ec45d8451077656a44f7850f035207d428f89f11ab606b49418165017e039c0a041659b961f943ed8d5b035a4a0c5fc80bf02ca05020fac50f24fe01a405e89f9139e0544a3f962125a20aba0a8c9f724fe01a44ef80bd13f2273c6e587e50fb6064c12f89ed02a215a42b586f1040a08243cf8471082e0fbc94289f103ea0f4405e89f9139e372c3f287db082e4a141f289f082a3277c93f80690326097c4f683bb13de23ec05e89f9139e372c3f287db0f0e089c287851f13e20cd41a68d5b035a4a0c968960f0912193405f9461100a05420c9d27f00d202f44fc89cf1b96)) (q (ReplayFast.packedGroup 6 0x308c14f836b035203c478f8f2925763b7a078c02900ca03c417e825281e3019480490111e9e374c07892008353438c0d490c684a704ac98f87c30f7a1fcc3cc913f0419090e19780752322004471f8c671c9e093c6f5859d054639447188e071846384c04ac2fd012908ee816817913d103760018121063d007600e801700a500f601e80dc846b2e2c19c8bbc844f4d74238421180220da2055c0ab106108261088209060e14220eace3f030a3c7a0e9c77b104e225c0d7c1af285e011c11340438d4a1c4c11681ad0a2a074c6ad820f00860752113c71307325864a70873d0cc2165ca1285a90c8e218c88791230f2a1a8441e86030515083e0e9957b09ce4b42106d0c31eee324c71f4205859e15041e341db868e076c2ac940084031caca3a41fd817649120fac2ab099d072e66a8eb4826f27941ca40b18876251a039c0eb0bfe0832011c2cf00462b0a021c14721ea2122011c1cb261a02c45128aef00e6008cb258af480472bbc03980b1144a01ec9b891cd2b261f84289877b0f92225c57596ad142a01cc03d802306d20e92011c05d15b602c4512851315d6072c35a934300e6010c03d81050046026cb4f80030796051436e86ab155e2ab406a93bb089a04dc20641cb8a1e072c57780732399072e2998ada81632b6cb718ad080e7010c26c805d00e6018c0018ad080e72b440398ae7065e51fc57791550fca2b6c1608ae128fe2bbc03d80790732010c1e580f30162289457a94a702a22baa039c073065e07f43f0877b00f601e4021947f03ea2bbc26a964f188e23c4287870715b501ce19781fd0fc21dec3ee804302be01ec03c822d07320414a3f8aef09aa4b84b278c47252600ac287804700e62b6c3a687071026289424081cb08b20d220fec043045a0eac8aa871315de48f457a41f5865e010c0d7805d28fe0d6c5778aad22aa135461a41af845a1c0ca1f40e1802a007413492b4811b06ac3538428802743ac009834f1f1643a48c890d5000200cc070807920e1004e009807520e200040be8c63035e023417c91ee835f45a418290b4831f06340c5c69900b905e60c58d8e82c330041aa8baa829301ec01c94b881932ccc58b8179168e05841a289a1045e032459f83552be62c9c3f083cb029105865a5818f02f22d1c58b871f0732032459f834513421354117815f087e473487b850f0fca07d45a18511169a0a040b08b0f256e06bc03282030e0e042c49241f5962e032459f8345134205e45a384d5087e063c0af8119124a581c549418f82f22d1c0c781f50a2e144c5a696ad168507d658b80c9167e0d144d084d5239905e65f48b26819303240fe414586aa0574a898c7505124e8c46a8cb481932c9c06482cf2dc62cca064c18f01922d3458b814516160cec0fa8b4702f208020fac51703e905e66e587e50fb6356c28a9285017207d420b8b4703222cca0a2c0c9169a063c58b8dcb0fca1f6c0bc8205169607ec0a2420581922d340c78b171b961f943cb914506aa2d1c0e7914918fe2d0a100c1cf168505168a483b1168503260c780c9162e1c840a28b4701ea5a745a1832f0a2607d20a2d311059d03260648d55168d03265a580c9031e0514585820110ae1f9caf98b1684031364b28932b168505161a1952d1686144c10040c9831e088c0be865d0cf619bc5858b4b073a05741a18b17088603243f087e50ef61f2444b83131aaa2d1c66281f5273259b43478145039600ac2cb8b57040603a450d4201962e07d662381f5167e13540fec345134107d659385570ffe07d46958317124107d600182d908260fb417741d39b96533494241c98a4e4a62058c53d016106f6338835b277906a695d8f8482eb01ec11b83bd02ea083c04882ce833f0bf40074195883e400a0c6d39f1b9e0e9205bceb5016e3ab2052c60f1819024601c803b031a037405293731aa6467400880910ee203142c0827508322c64031419381c64c720c6d19101224674008803b007211cc0318479014f02242054091831a00ec01c80a701222b54a6086ed1b1106368c8803b0072036c0528bef01be25c40c180a70122467400882f70c32098c3b882c7018a084c2c0860f04ea15440078927048605f4031956d2a7240b4258818d032642a483c8d4f2b49064e26f8833105e1fc4433888b235a488c6939080831b429483e80330785060e3068c2c827b00c409e40a9802e02a20bac01108dd05c620482f282cb088c113415793d652920a4c4d708d104f6151818c82470a8c4cf411b823a046a083c8f5020e1cd2081c42306f9040649f84231aa204042c083d5088e040c37c8db70a0a25c4b5d4103884643eca2182110ff1040621181bd2456320c1eb84448137017c00d850f0136108c9a0922b2d3e060c6a881bd0df21254194801519060f54222409b8072006c287855704a62f9c28b87071555017e35a850f0036454c2ab809b00f6008cb4f94d9174e017c1aa91550fc2209c8a186ef052e08ecb6f93ac818701ec1b3409b8d6a24fc9a0914280bf008cb4f852d1369006e02f801b00f6040435a83b9174a026c1a3833b298e2d940818b7a8137006c01c85570a1e017c080809b14ba2e945eb83b90d6a09c42af855901861f8441381230046323c1ef84a9090a1254ae98bd0824700e45eb80c30fca1e1c3f0877b16ca57540a488ed280201945e880b9021b) (q (ReplayFast.packedGroup 6 0x2b643808de3075233945354099806a024492f89430d32503434c80d122ee1bbc04c40d1874a00d434c80a5128600e406d808724be30e4155810701a24ad206dc3a50d32250c01c8701010d02661d28039006e0262052c34f04324792009cfe31db20a8c009408f997a04c2020c2050081020e2a184a6806b020c01c8035011e1ed408d831901b5020e01c8083006e116c6dd80a5058d020e01b8133022600e43da919104a2160c0418aa28227250c01c81310c1a044a099c039091d04c613880868207021c8bb8270811f00e404740c796b20a0c15840b1a6ba031204cc58f11262c640c9408781220b1c30c8079055a4a548c8803f006202c4043801100ea026408186ad16b2101c6fd80c6820701e48c8803f055a02c404380750022026403e836906c605b430795db05561864196810303ae067c728836d2c49040e6fb8bc91e86094c7b54099807e091c30c8e4f00522d5c5ac8f82810f02c48c8803f048e01e4018807d05560ab41e487eb2236040c5ac80991a923e8c7ee868700ba3ecc043813522d247949f0834e8133040c8c8803f048e01e401883c90fda443c3f5911b20ba4eac03c8b591fb602640589191007e091c03e82ab055a186402e85c7038615dc8b491e5069e0a3c0b694ab1bf5040e8c8803f048e01e401880b107921fb4887810321ca41745018f82820746440319169007e091c03c803101620f243f6910f0fd6446c493807d05560ab401c8d4902620a1422784490a1e040c7ee8a031e85040e8b48037056e46d405a8193043a0a6444980c11a721d2c08141319a26417c81583051fd2025402c40b1a32200fc03e82ad00f2438409881330162416a099c011049e0d8c79490e3061644fc3f5911b0f76352445c8fd92022308c84c4131a1c2464401f8247007e0f143f88861082a01d48b490e319a20bdc9ec9099060a4042081c1030182287425b8a228207244c9278918818f2a747d94079803244240c58ecf003201e408180c722d239946348e8d060a3aaa00cc0111d9a01e40818075049e09347328ecf1bbe161400c813118d20c2c1788e8c8263040c89f808b0fd639e43dd86ad11723a3203ccecb00f23a6c0c48e6480f305f416b80791bbd040e8c88eb881f703ec29781b902064b7c66d8495040e1bdc0e0914b232e4e32081d58f0a5e55c493f89e328ee0b3a07dc52f084604c407d40e1aab602c601c8103016233645a082c505c20cbc155929b25560b7c163892701c209ac49a86df174a1094105818282072d0466c816d058a0cbc0818133012206ec6fd413396b21ac2081d5a7151102c65a0832f04be336403d82c50162040c9b6860d17b204cc00a94b100c504ce03d936d0c1a089c00c80211b760c9416f826d14c24564099422780f64db430681830496089c94584050b664a6a125c2e125920df4212855d07f2082e12585908207097c66c807b01622d0416282e104ae082c1978353159e207c564826104c645649648db505be060c2ae837d084a105c0818acd15660fe42c883d9034200d4227850f2542118441f426384c62a9c031426384c22acc9c0951f1532108c566925715110986155860a816302c41a98c2684bf336412f83530dd22b2212fc6e917b1095e48a8353128d031e0638ecc84a70c144d941cd8356080a091c1051fb2048c87041a580f606940e68cd8848f16748b0424380364732106c07b00f2571a0f9c9d12d4507560c38a01269106a632a8b24834b01ec4cc419f8486377a037c06f205505568c8803e825737ac794827d00b1031e74d827d1bbd021e7d18fd904fa381a037ce3104fa4262024cf811c4237dc13c8e4c807f3c7c0959009007e01ec08280492076431c0438f77061a22e43e187bd0e9e1e640378e3f0112430c13c845e810f012481d812b20120be40638eb9005e00fc03d834f1c7e0754043803f018e01ec1a78c4d1c7e431c0958105009240ec861892d04fa165c02e832704c243f485b4087807e01ec024903b010e25ea095c03f018e41dc0248135060a31348618f1f0256055465f8db105764efc1d34155a0ee0c1486180c7007e04d478f812b1c7e447462681051d72012481d8f77008a01bc3a4885903e60bb45c390bf06e604b46208fc0825741dc182804920760554863403f807e0b3a063c03f018e304471f40c78092387a043c27d2185012683b8011049a005c8ce8eb9218e3c7c03a8e3f218a00fc1638049059e03dc7e0807b189a0e9c1bd866505b900fe0488eb9010e431401f82a320ee03c47e0403f810e431c03a8e3f1e3e430c0638f77007e09ec197803912ca5712063c0870022093c2c0824d002a3c7c86380751c7e430c862832f01223ae45ac945d197e3f048048927054601240cf940712c5021e0438091018e1124862903b1d720a8c7e08b590556521c14240c7a18a431c81d80911d7241dc78f802f010e0a8c7e091b516b20dcc7bb9009116e4302043d03b20ee021c18282ab290e1f1c955821c8093012403282c7055a08343d38d488093019405c86ad20120bf4095863305220dac00882c71b620e4c1c882bd063a576c17186f5059d00a61978d9d009a3f6c8708f2b21ca091c04c80291f061ab40249012805344fc3f6910f0fd6442c1d7802904f60114649808b11fe33ac39780e9018d03c616382ad0022093400b824f0b0646440d2824316b2) (ReplayFast.packedGroup 6 0x1e5c533872509aa2fb48a28c0101720e64060894517ae000c01b8c4d17c607ec0a88bf4806f08b438990f70fca1f6c3cb8a67007602e401b80c1128a000c62695c717f645143928c0109aa2fb40fd92b107622fd201dc22d0e261b0487b87e50f0e299c5978cad17f6145c96d852724de2e7201bc451045a1c4c87b87e50fb6299c01b8bfb08fa32b44078bf5224a4a14a30820e806f08b438990f70fbe21e43f2879714ce45143928c0109aa2fb4337803317ea108c9b184950bcd00ce3cb87250fb61e1c1168399035a567402181810212080a018c3cb154500b6003803904a9001e016801d000601ec0a98011232231341638361000e03dc3388c51074d00b6022801c80530574333813b0c720c4200ec0630007383434c9191023a000c22785330039000e0018ac900f6000c01c8bd7017a2f6417d87b7262200768c8800300f600e408e801d058e26dc044858327022a8c4d54007807e0c2c84e8029005a19fc01883151856001c7fd40318d3200b603d83690b1e40aa014c03f000a38c40458f6a8033006401c802302aa00b433f8029006604740378305025600dc1f18351277e00c201bd05f05a63fa2019c039058e05541df807b006604844db801d0112000c18f858327022b045eb40338032018a018c01900720b1c07b802302aa0efc01680310172047c08e87710076160c6b68049225a01bc1ca94c1026e0b6c0df823d081e2cba018c019007203241638023005a01ec0188dfb056a40ac1a8867110b2038c626803700a500c601c8079005203240118155048e00640168305072a00c41a88d1320ba01647f4905f05460252018c07b29e245441a78c4c8053006401c80c9058e008c016824f233a09348b48d6d0b020d2c00a8049250e08e413a82b5277e53046fd40198072032416380f7004605541df802d0706054c00c8011189a4a1c0cf834b04b600c411c8033074e03c41c8872118c200a41b5837701020a8c09181d71e8500ce6fd82b5093900b60198039019201ec0118a1500f6011c108802d0ee201e2023c2c7056a01144db8e20808b01ec10840338072032403d8023142a00ac03c858300f608440168b5920560124a0880dc805b57fc82e402b82a605aa012c01b01ae01ec01c85570392026c4bb94d9070e09ba006c6210f5d001685980cb001e001471c859f2132003417f8195014a40c43568eb11ee2043c0239498801b0efc71c913f0fea1dd42cf9099004a34f40159031014606140068129024e053c428876f038e08940858eb101be02aca6b806a80570efc71c9099005a42c4087826521490016025800f000a42ac197919120fa42c4364902d00ed00168c8907d001e00ac00290a1216241f40078c89200604fc32290990a1e0bfc197913f0fe221842cf8033004a34f48528699205a062403b8657249658d48fe83c30d8618b409481270aae08a403584b103ee03942508c970bf613dc3cf87fc800b00ac85090b11912400c09f83c50fea1d7401b80b9065e0efc012804500e217dc03080050d3240b401a8c3112a60b1c6d28cf880e342c484c83c50fea1dd417f832f006601140a780c1214a40b40d196350af611ec2814061804a0b3a022c189214900ae0158e39008a012e03a9030808b464483e913f0fea1dd401982ff12064292015d191008e00aa016d0b120fa3ac404e8d29200500ae096907d014640c489f87eb0fea1d443ba802b076a56fc0a681950d5a3dc412280450e5e01c405d80a51d6100968c8807b004a00b471c80031c1a3574818402d804a01ec02580bc804b41f408280251ee200b471c804521625a5c025c00f008f061c852402d8006047422790b120fa3ac40188e0d2062048401680251ee201ec01b8089063e007484484ff23161fac891875708a2281c61881a4805b011c012907d00ca42c40588448804b009401680479c720474224402d808e42c2012c02d0006009471c402da16201ec04f834f1c71009683e802d00ca103c858806123161fd43ae8024808f0194050804b288e011a050d07d0b3a220c3fa875d00ca027c2078061004b47e407b80a1019e03542208025023e04e425640a1a1323ac442a882d1f6d027e83e859d2132220c3fa875d00ca011c056882d21563edc22088551d61011e84c907d1c7200b48c587ed10221fd43ae87eb2216448c0829089008e5544b4b80a1013e114423f83e709aa4292050ce39213201ec7b882731b5a40c48488011233a0d84758830b10aa099c2ad8fb6813f38e483e9099005a462c3fa875d013e3ac42248855115a3eda04fd09920fa041471c80472d2e5544016918b0fda20443f888610fd6448c69e80b901aa035c06890ab2bde4244229812f08fe297c1f380a1013e08bc0af806a81a3054c8ce903121660bdc1ab814a815b02b4b1340b18b3a38e40828f71286609cc0a99030815b143c22780d7088a426483e8e39005a462c3f68811020a1144211847f0aae1b7446c40a585fe06546949030808300e4020405780ae45a204cd601058d015e01c809907462c6401b80530c82015c0fa4099806a029401c809901a202b40584133846a0d041a98b72815b021411b91810159041e04896ea81b71a5c90040d18132034411b869923ae2dbc1d240d1806a026411b8699014a4d74201817523ae14ac4a18039010e36a416380c50e16104414a82870ffa)))) (q (q (ReplayFast.packedGroup 6 0x1a00dcba50e3a0e6400d800704820074197807b004a2f6c01580bd17a62f3c11696570d4a17fc3ee87df2b9604ec43c8b1d08da59cc28786812a322f62015c01b00721eda012c01b007200ac3db80248057006c5ed4025800e51fc9408007003a0834a618a51017203e45d2801b04820cbc012802b01a60a846af82c6805701ec5cc92d114c500960e38d5b0db22f1c56686e5248d006e9888007803a0cbc003807b0072006c13894d9174e08b438e95670fca1e5c0158475005a2f9c0198a5f004a5b0c5ee8cb10c6e2f7cb5689b4804b001c1388039005a2f9c0198a5f003a2e9c197800300f6010c5f293a7188e055c2878c21092a017c89d946d250e001c1c88d6f0049010e0038039005a27045f3402d8072001c00e8ba700f609c419780030066297ca748be52d8605cc0168c4d02ee0de2016d2b103f61214a678bde8057001c00d82e9003600ac016800704e2464497f402d800e006c138802b0a7a0074019803915560cbc5d3807b29b208b4ab387e50f0e1f8441380b901aa033c0218641022e069c0e8802d0dba0e2c18080452cd6030a022d6ad02e60712021c00704e2033c05c853d007200cc55586c111be23745f08787174e01eca6c822d17d6057c02282f70dba0e2c1638b9b0356010c0e8845508b203b40778147028653843978bfd11121c841e685750bca016c86b404596d207cc37d8bfc8057006c00e832f0072001c5d3807b29b208b4ab387e50fb61c740d48039000e2e9c5f3807b29b208b413880331556083c5f9802b01724962015c00704e24644542401b803a0cbc001807b00564a1c2a2897300362ea453295670fca1f6c0228bff0352083c5f9804717a90116015801b008a2f540018545003a01ec0f98368808f149c023401b803a004400d40458022007200dc0030056151403d8045003629544e6838716b5006e001802b0a8a011400e807b06d20d8433882c70dbe0124626801b24e6236421293811f4a03e41979155188e1f7c3d6804d076e0fec0b982e5009630b42c883d9089d013603d928b066e2fc42f983a0809710f4212867f0006003462680f9003a001c25883b705ca16442c9800f000a0754310804c8037001c03d8039174a006c12187b7215a55dc6b4404980f65a8c05e8069070e2d92022c0030a8a007403d839707221adc7d282dc80870e6c0e6403ba2d2000c1678011006900368c88e3b1c5600142ca803b001a384462e8043065e054c71e8dd7001e1f644128095153a030409e40439c5600347088e19001e322471e403b9c6200143108e3a801b38d402180051c6238ec310800f1c7a1a140228e2b0076105400682ff003237d470c9477194101168cf80439c760bdc71e80111c320014343803b034205e434c80bd079608ea01dc0051c6218840078e2b0fb23234ad240378a7e04c2019c00301e500661678bab006e2fec0198bf500f6279c01d8b3d0032300c8e6814909aa27045f6403b800e000c01b8bfb00662fd4079823904e20dd4a6180d3019a2c9c01d81b3036e08f45ce8d5f24ae2d4a01dc037000603cc022403780762eac93f803317ea00644f386e917ad006600c803717c500ee6aa8c0280672f5c01d80430066300a021d279007500ce37480330076073c5f6956918021c344f3822b11c2238c5d580e129aa32043f087e700da074a01dcbab00662fec01d9593249e143c021804918062f5c211946d092a2fb426a834513cd0126021803317f608cc38f90f70fca1e5c01d8dbf14ce0a345eb404380662fec119871f21ee1f943b387970076564c5f193010172010c6018dbf14ce03ec5eb4043806604141028bfb006608cc38f90f70fca1d9c5f18293260100ce4a28bab0066300c9888042808f108c285969e8067251403d89e7000e000c01980f303721494022c23900f6279c003800317f609c41ba824306be034c06681ee80872eac022800717f64734121809b02322dac0218a66808b01ec4f38bfb0292135407a8bec808701ec4f3822f0e3e43dc3f287870fc21dec35a8529000e000c0ed81e5017204345f6403b820a331c29381008033299c1118515035a1c4c0198dcb00321f944a2876701d6303c8b6817f17f100de0198019128a08b438990f70fca1d9c53387db0f2e36fc5fd8bd7007604540338037017e1e1c4708451195a2fd4942820f0a2a583c0a18140807703ac0748be316a632b436f827717e900de0198713003225145eb92e5007603ac5f14033845a1c4c36090f70fca1e1c3cb8a6700662cbc01b8bfb228a1c9428b91e3180213540ec92db03fe2fb40c48187173a07ec24a84ab1bb633bc4a2800301cd00de53380331ab61b04597822d0e2643dc3ee87d10fc2225c3e488270ef61f9c47088e3039e147c5f695a91802058464081af0df64eb426b806d090a05149e08821276e2e72019c22d0e2643dc3f287db14ce02e4019803717ea4a1420b819117ad00de01980b9045a1c4c87b8bd7006e2f8c0218945021e0114ab48c00808b32040e78bec8087148427285570fba086c3f2880b0fc2209c082800311a625b44b0848301ca08245a98c01101e121430292e31a3a448c89293ad27ea18bc2324033817208b438990f70fbe21e43f2879714ce2fec8a28725180213545f6804300662fd40fd8045006e306c0018c4c808b066c626893e808708b438990f70fca) (ReplayFast.packedGroup 6 0x464400d839900c601944a1805702c6009400180bd07d200a434b80072b5e017c38c943f0032302c01688e501d630646ed815b02b207f200cc04b0749001e00183e9017a018c4a18057004a019400d8007009a00b4168802a800f000c1f480bd00c6250c02b802500ca006c013803d010e001c8aa84770fc2301c3bd84d52525001e00183e9017a018c4a18057004a007400b919102c6009c01e808700a6006c1cc8c0b1826057c6fe943f0d7e017a001c2ab00c6250c02b8025003a005c8c881630036009c01e80870d7e021403f807900be00a4a1f86970fc21f9441387c90fb6102c1ef83a507821fac3f89125103220cc003858701165594672929b2bb6302c6098003171a30940758167268a12d4a2484c2800f05f4155801b007a021c25891a307ea541426e84850126156401f8477000e533c56a8018807f30240d684ee80730da43938cdd06d1007e0398cf4802f464400b83e527cd005e00f803d0c1a00e4008824f049a0aac6a58583002e084421c82c72702541402d4039807a009e0898062803f44c401e811300c600f430680112d360da4aed801f004d00de00f836880630e5c0064029a322018c011c023007e00ec82090450086250c01e86bf020e027434283a4804700fc01d801d1d2a0b1c4db82b920824114021894300ae352c01e95db0046017c177804900d21a1403380c101024732011c583089202d4018401d8122010a00dc01d176e008c00d95090179007630c80428037008c6aa80371762006c55c8023003a00a45dc87590e622eda014d239004500760be802303f201a400d8047175e03ac55c806d003a228c589401d9776006c0238baf01d600dc5d8815f157201b4115802311ae1d8c3af87670ef61f2440388852ce250bc0208143177200e410081bd176e01ac0da801d16e217fc62286250b7617041ce866900524d142ec808d119d011e5d2803d2b66008c00d803717622ae45d2803d176e1d645dc923900d256a40af806d045605f4b5a841703f2025c28f8bbb176606b4942883b107e1dec03e8041169e00e40de8410806f00dc0119149090a011c034801b039e35545d98ccb177606b4abd883f0f1201ea023d27f004500de01181cf013200dc3b0878324fe2ecc044801a806f008c0d88047017a2ae4324801b16e2057401181cf006e08ac5d9809f169e01bc04d409f873a03a493f8069035a106c21087b90f92096204dc01b022203ac2088bae81333554011408980d2332c0d6807baa4e2c4a023cab900464ecc5dc823f00ca2e94011873300d2059400d950907762edc9148bae8047006c5d28bb50046011a039c0af06c901be0608b1280474f1c01e806e803b006c5db8ab902fa26e4036801d177201cc0da80971769007605e801d003600dcafb8bb6803b599400e848d004500e602180390e56539c5ae403996c22d6c043803908ee11ec5af803d16c5015617e943c808f021c021403393fe00ca020c2231b8500de13f801a803f011c00f838906b21ccc020821f0261007e020801f046e011c01b81e106c6236c399965b0261011e0238037803e1cccb4d8036808f002400f8733008204c41ac82c70a561042020c53f003d002600f853f003e08dc023805503be0024020816902de10142c0858b042a2b7a020c04100ab00ec0f491af0e6604c400f8a4f192207a40238733046e16341f08103102a4a2c158404786c61ccc098860d008e07a4238404782da01063998131003e596c191401f803e2b543998046803f007c1e38040803f0e3c02a801f02362b2c8c3405583e208dc0f581b700220e4a023c041046e4bec1ac832f03e253ec0f68087034e36a416386f1066604c403d809b013e585c06c86a70fba4bdc3e88371050e0b0c02a91a0808308dc0238393036e07ac00f8acb08ae03641c9804106c646546d482c7018e0b9c07f4047812207c2012c04705660094044408f92be2cb4769407180e22ca2041c393001d01f61cf80e9066100f6af180992b7a020c03a860d07e201f40428c2d00420494032950902fa5a6c9ae8057171246e465e90fb007a088420484251b9a0aac163957d25560ccc5c2824d06d60a1c17b808f067a0184152821c811f01649258e95208a460c7f24083ab7a01f4041935d197a015c0479509265a12ba041d5bd011e183403e80852a120fc40cc819701fa596c165825d0272020a047c17107fd01de87e807680fb4644022c0a7082900f66de9162804b08c4012401f803e011402182c70c1e0284051807d06d20d9c1c482ab014a115c18d8077015246d401e8415011d029610b82bb0899028e02182c700fa010c05082c7003e01140ee81e703c6028c46d9251071205d419981308147085c8c340a1808601140f392d48007000c497409f800624ca04ec0030cb500f6001803c8137000c4a44095800605ea045c003090d0226001841c8103000c21b40278006009a03dc003126901e6001870080ef000c0624071800629a2037c003120101ae001889a80cf000c5a4406180060a6202fc0030ff9014e0018916809b000c6e4404b80062c82024c00315b1011e0018938808b000c06f404380060b3a01cc003125100ce001890e805b000c4a7402b8006252a012c0031219007600189508037000c49b401980062552003c94d0007000cade80390032001c00d8533261a001a00dc01b0862)) (q (ReplayFast.packedGroup 4 0x12c43218385222202dc816800f005e027446083c30b9500460028003003a11240be803d150a281c30c802900b20e9434b80db0fe21fbc4199165002a12c426f818d0022023a009c00500120112000c0090002011400240018006001400e8009089200f45428a0706da51dc02e82130c324b2c042807f0816023c0c7800d004210ac00a800100460e9402c80db0fde4594008d17121fd000600291d3086a000c965801d08920db40c7805d011e00f45428a070c320044344868d000248347f18013049100560018005007a0b24a9c4011800a0db400192cb003a11249ae840b007a2a1450382ab010e01dc95581350b9600ca006c005055600f41fa933880170014043803d1722018423b8132801300141e58002800f000c9468005800e00440024007806a018a002c03b00c600140038ad5072d001ea3b8036800b002c8cf8213009e001c01d9477003a186410882c700120ab4018800516ae39c47ba8f6d0d0a01c2005c24d002a467c109804f000e4654043803b002e0c2ca3b801d0d5a2d6465f8ddd07020ab401c808302fa0024006941d0032002c75283dd0129002e00e888300aa1fd475a81cb0015006674587531f1d005ea3b8363000f00ec03140038006067400b807528ee0b1c1088087082a1b7c0284003804e00f40438017003a) (q (ReplayFast.packedGroup 1 0x5a040008003003a00140048449232a0aac0038087007a51dc5428a07002605f4965808500fe102c00680210166007c008800b02da4aac195858723f2) (ReplayFast.packedGroup 0 0x43003a000c00286ab0006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33497 : (runProg 6 (evenMask 217) (s33497,get4 s33497 0) p33497).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.H1 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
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
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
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
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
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
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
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
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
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
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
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
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z925 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1031 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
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
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1238 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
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
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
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
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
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
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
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
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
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
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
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
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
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
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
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
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2392 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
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
  have Z2466 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2468 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2519 := (m.upC 48 0 [52, 32] (by decide))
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
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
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
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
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
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2929 := (m.upC 56 0 [60, 48, 40] (by decide))
  have Z2930 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2980 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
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
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3138 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3139 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3152 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3153 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3183 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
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
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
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
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4009 := (m.poolC true [7, 35] [16] 0 0 (by decide))
  have Z4085 := (m.poolC true [11, 37] [16] 0 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4153 := (m.poolC true [13, 37] [16] 0 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4191 := (m.poolC true [19, 21] [32] 0 0 (by decide))
  have Z4199 := (m.poolC true [19, 25] [32] 0 0 (by decide))
  have Z4209 := (m.poolC true [19, 31] [16] 0 0 (by decide))
  have Z4211 := (m.poolC true [19, 31] [32] 0 0 (by decide))
  have Z4217 := (m.poolC true [19, 37] [16] 0 0 (by decide))
  have Z4273 := (m.poolC true [21, 35] [16] 0 0 (by decide))
  have Z4385 := (m.poolC true [25, 37] [16] 0 0 (by decide))
  have Z4517 := (m.poolC true [31, 37] [16] 0 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4557 := (m.poolC true [35, 38] [16] 0 0 (by decide))
  have Z4565 := (m.poolC true [35, 42] [16] 0 0 (by decide))
  have Z4573 := (m.poolC true [35, 47] [16] 0 0 (by decide))
  have Z4575 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4577 := (m.poolC true [35, 55] [16] 0 0 (by decide))
  have Z4579 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4605 := (m.poolC true [37, 47] [16] 0 0 (by decide))
  have Z4609 := (m.poolC true [37, 55] [16] 0 0 (by decide))
  have Z4611 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4613 := (m.poolC true [37, 59] [16] 0 0 (by decide))
  have Z4617 := (m.poolC true [37, 61] [16] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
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
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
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
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5942 := (m.poolC false [51] [30, 46] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5985 := (m.poolC false [3, 29] [30] 0 0 (by decide))
  have Z5987 := (m.poolC false [3, 29] [46] 0 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z6001 := (m.poolC false [3, 39] [30] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6125 := (m.poolC false [9, 29] [30] 0 0 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6127 := (m.poolC false [9, 29] [46] 0 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6245 := (m.poolC false [18, 27] [30] 0 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6283 := (m.poolC false [18, 51] [46] 0 0 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6301 := (m.poolC false [20, 27] [30] 0 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6308 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6343 := (m.poolC false [20, 53] [46] 0 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6424 := (m.poolC false [24, 39] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6443 := (m.poolC false [24, 53] [46] 0 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6453 := (m.poolC false [27, 33] [30] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6462 := (m.poolC false [27, 36] [30] 1 0 (by decide))
  have Z6465 := (m.poolC false [27, 39] [30] 0 0 (by decide))
  have Z6467 := (m.poolC false [27, 39] [46] 0 0 (by decide))
  have Z6468 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6473 := (m.poolC false [27, 43] [30] 0 0 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6475 := (m.poolC false [27, 43] [46] 0 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6487 := (m.poolC false [27, 53] [46] 0 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6505 := (m.poolC false [29, 39] [30] 0 0 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6515 := (m.poolC false [29, 43] [46] 0 0 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6521 := (m.poolC false [29, 51] [30] 0 0 (by decide))
  have Z6525 := (m.poolC false [29, 53] [30] 0 0 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6561 := (m.poolC false [33, 53] [30] 0 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6635 := (m.poolC false [39, 43] [46] 0 0 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6645 := (m.poolC false [39, 53] [30] 0 0 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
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
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [18, 20, 39] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [18, 24, 39] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [18, 29, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [18, 29, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [20, 24, 39] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [20, 29, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [24, 27, 34] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [24, 27, 40] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [24, 29, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [24, 29, 36] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [24, 29, 40] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [24, 43, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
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
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 36] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 57] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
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
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h30 h36 h38 h74 h82 h84 h86 h88 h96 h104 h106 h108 h116 h118 h122
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u18 := (R u82 Z864 82)
  have u24 := (R u88 Z1182 88)
  have u42 := (R u106 Z2136 106)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u81 := (R u113 (R u82 (R u65 Z847 65) 82) 113)
  have good : Claims4 f s33497 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3663,(R Z7584 u30 30),(R u1 Z3 1)⟩,⟨(R u15 Z735 15),Z5043,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1813,(R Z5786 u36 36),Z1813,Z1813⟩,⟨(R u63 Z2815 63),Z6783,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨Z178,Z3829,(R (R Z7696 u30 30) u122 122),Z178⟩,⟨(R (R Z993 u18 18) u24 24),(R (R Z5194 u84 84) u86 86),(R (R Z993 u18 18) u24 24),(R (R Z993 u18 18) u24 24)⟩,⟨(R (R Z2053 u36 36) u38 38),Z6063,(R (R Z2053 u36 36) u38 38),(R (R Z2053 u36 36) u38 38)⟩,⟨Z3073,(R Z6935 u30 30),Z3073,Z3073⟩⟩,⟨⟨(R u79 Z344 79),Z4749,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1315,(R (R Z5330 u36 36) u86 86),Z1315,Z1315⟩,⟨Z2338,(R Z6440 u116 116),Z2338,Z2338⟩,⟨(R u127 Z3258 127),(R Z7112 u74 74),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨Z569,(R (R Z4926 u84 84) u96 96),Z569,Z569⟩,⟨Z1495,(R Z5614 u36 36),Z1495,Z1495⟩,⟨(R u113 Z2525 113),(R Z6612 u108 108),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3451,(R (R Z7380 u104 104) u116 116),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3704,(R (R Z7631 u116 116) u122 122),(R u65 Z28 65)⟩,⟨Z758,(R (R Z5064 u38 38) u84 84),Z758,Z758⟩,⟨Z1897,(R Z5811 u38 38),Z1897,Z1897⟩,⟨Z2871,(R Z6822 u104 104),Z2871,Z2871⟩⟩,⟨⟨(R u1 Z212 1),Z3866,(R (R Z7720 u30 30) u116 116),(R u1 Z212 1)⟩,⟨(R Z1075 u81 81),(R (R Z5225 u36 36) u84 84),(R Z1075 u81 81),(R Z1075 u81 81)⟩,⟨Z2135,(R (R Z6128 u30 30) u74 74),Z2135,Z2135⟩,⟨(R u63 Z3125 63),(R Z6980 u118 118),(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨(R u88 Z396 88),(R Z4791 u86 86),(R u88 Z396 88),(R u88 Z396 88)⟩,⟨Z1382,(R (R Z5376 u36 36) u86 86),Z1382,Z1382⟩,⟨Z2376,(R Z6476 u108 108),Z2376,Z2376⟩,⟨(R u127 Z3291 127),(R (R Z7135 u74 74) u118 118),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R (R Z615 u74 74) u108 108),(R Z4949 u86 86),(R (R Z615 u74 74) u108 108),(R (R Z615 u74 74) u108 108)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5676 u38 38),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 (R u82 Z2577 82) 113),(R (R Z6648 u104 104) u118 118),(R u113 (R u82 Z2577 82) 113),(R u113 (R u82 Z2577 82) 113)⟩,⟨Z3510,Z7426,Z3510,Z3510⟩⟩⟩,⟨⟨⟨Z88,Z3742,(R Z7649 u116 116),Z88⟩,⟨(R u79 Z793 79),(R Z5087 u86 86),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z1959,Z5856,Z1959,Z1959⟩,⟨(R u113 Z2955 113),(R Z6845 u116 116),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨Z261,Z4116,(R (R Z7749 u104 104) u108 108),Z261⟩,⟨Z1171,(R (R Z5264 u84 84) u96 96),Z1171,Z1171⟩,⟨Z2214,Z6236,Z2214,Z2214⟩,⟨Z3177,(R Z7007 u118 118),Z3177,Z3177⟩⟩,⟨⟨(R Z455 u74 74),(R Z4863 u36 36),(R Z455 u74 74),(R Z455 u74 74)⟩,⟨Z1403,(R Z5406 u86 86),Z1403,Z1403⟩,⟨(R u106 Z2393 106),(R (R Z6527 u30 30) u118 118),(R u106 Z2393 106),(R u106 Z2393 106)⟩,⟨Z3327,Z7299,Z3327,Z3327⟩⟩,⟨⟨(R u79 Z659 79),Z4987,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R (R (R Z1733 u36 36) u38 38) u42 42),(R Z5741 u96 96),(R (R (R Z1733 u36 36) u38 38) u42 42),(R (R (R Z1733 u36 36) u38 38) u42 42)⟩,⟨Z2660,(R Z6691 u116 116),Z2660,Z2660⟩,⟨Z3559,(R Z7446 u104 104),Z3559,Z3559⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3774,(R Z7673 u108 108),(R u65 Z130 65)⟩,⟨Z939,(R Z5151 u36 36),Z939,Z939⟩,⟨Z2001,(R Z5988 u30 30),Z2001,Z2001⟩,⟨(R u63 Z3024 63),(R (R Z6890 u30 30) u74 74),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R Z298 u86 86),(R Z4577 u36 36),(R (R (R Z7830 u104 104) u116 116) u118 118),(R Z298 u86 86)⟩,⟨Z1265,(R Z5289 u84 84),Z1265,Z1265⟩,⟨(R Z2267 u36 36),Z6302,(R Z2267 u36 36),(R Z2267 u36 36)⟩,⟨(R u63 Z3234 63),(R (R Z7066 u74 74) u118 118),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u15 Z524 15),Z4899,(R u15 Z524 15),(R u15 Z524 15)⟩,⟨(R (R Z1441 u84 84) u96 96),(R Z5538 u96 96),(R (R Z1441 u84 84) u96 96),(R (R Z1441 u84 84) u96 96)⟩,⟨Z2469,(R Z6561 u118 118),Z2469,Z2469⟩,⟨Z3393,(R Z7341 u118 118),Z3393,Z3393⟩⟩,⟨⟨Z707,(R Z5013 u36 36),Z707,Z707⟩,⟨Z1782,(R Z5764 u36 36),Z1782,Z1782⟩,⟨(R u113 Z2738 113),(R Z6726 u108 108),(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3616,(R (R Z7486 u116 116) u118 118),Z3616,Z3616⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3684,(R Z7590 u104 104),(R u1 Z7 1)⟩,⟨(R u79 Z744 79),Z5047,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1848,(R Z5791 u38 38),Z1848,Z1848⟩,⟨(R u127 Z2834 127),(R Z6788 u108 108),(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R Z188 u84 84),Z3842,(R (R Z7702 u30 30) u116 116),(R Z188 u84 84)⟩,⟨Z1025,(R (R (R Z5198 u36 36) u84 84) u86 86),Z1025,Z1025⟩,⟨Z2096,(R Z6084 u108 108),Z2096,Z2096⟩,⟨Z3087,Z6959,Z3087,Z3087⟩⟩,⟨⟨Z357,(R Z4758 u36 36),Z357,Z357⟩,⟨(R (R Z1337 u74 74) u122 122),(R (R Z5343 u38 38) u86 86),(R (R Z1337 u74 74) u122 122),(R (R Z1337 u74 74) u122 122)⟩,⟨Z2344,(R Z6452 u30 30),Z2344,Z2344⟩,⟨(R u127 Z3263 127),(R (R Z7116 u74 74) u118 118),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨Z581,(R Z4931 u84 84),Z581,Z581⟩,⟨Z1532,(R Z5623 u38 38),Z1532,Z1532⟩,⟨(R u113 Z2530 113),(R Z6624 u118 118),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3458,(R (R Z7395 u116 116) u118 118),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3722,(R Z7635 u30 30),(R u1 Z36 1)⟩,⟨(R u15 Z762 15),(R Z5073 u86 86),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z1906,(R Z5815 u38 38),Z1906,Z1906⟩,⟨(R (R (R Z2906 u104 104) u116 116) u118 118),(R Z6828 u122 122),(R (R (R Z2906 u104 104) u116 116) u118 118),(R (R (R Z2906 u104 104) u116 116) u118 118)⟩⟩,⟨⟨(R u65 Z226 65),Z3875,(R (R (R Z7726 u30 30) u108 108) u122 122),(R u65 Z226 65)⟩,⟨(R (R Z1100 u24 24) u30 30),(R (R Z5237 u36 36) u84 84),(R (R Z1100 u24 24) u30 30),(R (R Z1100 u24 24) u30 30)⟩,⟨(R (R (R u106 (R Z2185 u74 74) 106) u108 108) u122 122),(R (R Z6143 u74 74) u104 104),(R (R (R u106 (R Z2185 u74 74) 106) u108 108) u122 122),(R (R (R u106 (R Z2185 u74 74) 106) u108 108) u122 122)⟩,⟨(R u63 Z3136 63),(R Z6984 u30 30),(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩,⟨⟨(R u1 Z411 1),(R Z4815 u96 96),(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1390,(R (R Z5380 u36 36) u86 86),Z1390,Z1390⟩,⟨(R u106 Z2380 106),(R Z6488 u118 118),(R u106 Z2380 106),(R u106 Z2380 106)⟩,⟨(R u127 Z3296 127),(R (R (R Z7155 u74 74) u104 104) u116 116),(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨(R u15 Z619 15),Z4964,(R u15 Z619 15),(R u15 Z619 15)⟩,⟨(R (R Z1628 u24 24) u30 30),(R (R Z5713 u36 36) u96 96),(R (R Z1628 u24 24) u30 30),(R (R Z1628 u24 24) u30 30)⟩,⟨(R u49 Z2597 49),Z6660,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3521,(R Z7432 u118 118),Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3756,(R Z7655 u108 108),(R u1 Z100 1)⟩,⟨(R u49 (R u1 Z831 1) 49),(R Z5106 u38 38),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R (R Z1973 u104 104) u118 118),Z5867,(R (R Z1973 u104 104) u118 118),(R (R Z1973 u104 104) u118 118)⟩,⟨Z2972,(R Z6860 u116 116),Z2972,Z2972⟩⟩,⟨⟨(R Z272 u38 38),(R Z4199 u84 84),(R Z7757 u118 118),(R Z272 u38 38)⟩,⟨(R (R u88 (R (R Z1230 u84 84) u86 86) 88) u96 96),(R (R (R Z5268 u36 36) u38 38) u84 84),(R (R u88 (R (R Z1230 u84 84) u86 86) 88) u96 96),(R (R u88 (R (R Z1230 u84 84) u86 86) 88) u96 96)⟩,⟨(R Z2236 u108 108),Z6256,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z3194,(R Z7015 u122 122),Z3194,Z3194⟩⟩,⟨⟨Z471,(R Z4867 u36 36),Z471,Z471⟩,⟨Z1407,(R Z5413 u86 86),Z1407,Z1407⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6536,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3351,(R Z7306 u122 122),Z3351,Z3351⟩⟩,⟨⟨Z676,(R Z4993 u38 38),Z676,Z676⟩,⟨(R (R Z1737 u38 38) u42 42),(R Z5749 u96 96),(R (R Z1737 u38 38) u42 42),(R (R Z1737 u38 38) u42 42)⟩,⟨Z2669,(R (R Z6704 u116 116) u118 118),Z2669,Z2669⟩,⟨Z3575,Z7453,Z3575,Z3575⟩⟩⟩,⟨⟨⟨Z147,Z3799,(R (R Z7680 u108 108) u118 118),Z147⟩,⟨Z960,(R Z5155 u36 36),Z960,Z960⟩,⟨Z2016,(R Z6012 u108 108),Z2016,Z2016⟩,⟨(R u63 Z3037 63),(R (R Z6898 u74 74) u116 116),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u15 Z308 15),(R Z4611 u38 38),(R (R (R Z7848 u108 108) u118 118) u122 122),(R u15 Z308 15)⟩,⟨Z1274,(R Z5301 u84 84),Z1274,Z1274⟩,⟨Z2301,(R Z6332 u108 108),Z2301,Z2301⟩,⟨(R u63 Z3244 63),(R Z7074 u74 74),(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨(R u79 Z539 79),(R Z4905 u86 86),(R u79 Z539 79),(R u79 Z539 79)⟩,⟨(R (R Z1446 u84 84) u96 96),(R Z5547 u36 36),(R (R Z1446 u84 84) u96 96),(R (R Z1446 u84 84) u96 96)⟩,⟨(R (R Z2501 u104 104) u108 108),(R Z6568 u122 122),(R (R Z2501 u104 104) u108 108),(R (R Z2501 u104 104) u108 108)⟩,⟨Z3399,(R Z7345 u30 30),Z3399,Z3399⟩⟩,⟨⟨(R Z718 u74 74),(R Z5019 u36 36),(R Z718 u74 74),(R Z718 u74 74)⟩,⟨(R Z1788 u36 36),(R Z5774 u36 36),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u113 Z2745 113),(R (R Z6737 u30 30) u74 74),(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3620,(R Z7571 u104 104),Z3620,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3690,(R (R Z7615 u104 104) u116 116),(R u1 Z14 1)⟩,⟨(R u79 Z748 79),Z5052,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R (R Z1868 u108 108) u116 116),(R Z5802 u38 38),(R (R Z1868 u108 108) u116 116),(R (R Z1868 u108 108) u116 116)⟩,⟨(R u127 Z2846 127),(R Z6807 u30 30),(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R Z193 u84 84),Z3848,(R (R Z7709 u30 30) u116 116),(R Z193 u84 84)⟩,⟨Z1048,(R (R Z5204 u84 84) u86 86),Z1048,Z1048⟩,⟨(R Z2107 u42 42),(R Z6100 u122 122),(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨Z3096,(R Z6970 u122 122),Z3096,Z3096⟩⟩,⟨⟨(R Z374 u24 24),(R Z4771 u84 84),(R Z374 u24 24),(R Z374 u24 24)⟩,⟨Z1364,(R (R (R Z5363 u36 36) u86 86) u96 96),Z1364,Z1364⟩,⟨Z2351,Z6462,Z2351,Z2351⟩,⟨(R u63 Z3267 63),(R (R Z7120 u30 30) u74 74),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨Z589,(R Z4935 u84 84),Z589,Z589⟩,⟨(R (R Z1547 u86 86) u96 96),Z5648,(R (R Z1547 u86 86) u96 96),(R (R Z1547 u86 86) u96 96)⟩,⟨(R u113 (R Z2540 u81 81) 113),(R (R Z6635 u104 104) u108 108),(R u113 (R Z2540 u81 81) 113),(R u113 (R Z2540 u81 81) 113)⟩,⟨Z3464,Z7413,Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3727,(R (R Z7640 u30 30) u116 116),(R u1 Z42 1)⟩,⟨(R u15 Z766 15),(R (R Z5078 u36 36) u86 86),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z1917,Z5826,Z1917,Z1917⟩,⟨(R u49 Z2920 49),(R (R Z6832 u30 30) u104 104),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u65 Z237 65),Z3881,(R (R (R Z7730 u30 30) u116 116) u118 118),(R u65 Z237 65)⟩,⟨(R Z1153 u24 24),(R (R Z5247 u84 84) u96 96),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2189,(R Z6156 u74 74),Z2189,Z2189⟩,⟨(R u127 Z3151 127),(R (R Z6989 u30 30) u116 116),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u1 Z423 1),Z4836,(R u1 Z423 1),(R u1 Z423 1)⟩,⟨Z1395,(R (R Z5386 u38 38) u86 86),Z1395,Z1395⟩,⟨Z2384,(R (R Z6505 u30 30) u104 104),Z2384,Z2384⟩,⟨Z3318,(R (R (R Z7166 u74 74) u108 108) u122 122),Z3318,Z3318⟩⟩,⟨⟨Z643,(R Z4970 u38 38),Z643,Z643⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5719 u38 38) u96 96),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2633 113),(R Z6672 u122 122),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3531,(R Z7436 u30 30),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3761,(R Z7660 u104 104),(R u65 Z115 65)⟩,⟨(R (R (R u82 (R Z913 u81 81) 82) u84 84) u86 86),(R Z5128 u36 36),(R (R (R u82 (R Z913 u81 81) 82) u84 84) u86 86),(R (R (R u82 (R Z913 u81 81) 82) u84 84) u86 86)⟩,⟨Z1977,Z5871,Z1977,Z1977⟩,⟨(R Z2986 u42 42),(R (R Z6868 u104 104) u122 122),(R Z2986 u42 42),(R Z2986 u42 42)⟩⟩,⟨⟨Z282,(R (R Z4273 u36 36) u86 86),(R (R Z7766 u116 116) u118 118),Z282⟩,⟨Z1235,(R (R Z5274 u36 36) u84 84),Z1235,Z1235⟩,⟨Z2241,Z6272,Z2241,Z2241⟩,⟨(R Z3203 u30 30),(R (R Z7028 u108 108) u116 116),(R Z3203 u30 30),(R Z3203 u30 30)⟩⟩,⟨⟨(R Z483 u42 42),(R Z4873 u38 38),(R Z483 u42 42),(R Z483 u42 42)⟩,⟨Z1411,(R (R Z5464 u36 36) u38 38),Z1411,Z1411⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6547,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3359,(R Z7331 u122 122),Z3359,Z3359⟩⟩,⟨⟨(R Z692 u30 30),(R Z5004 u96 96),(R Z692 u30 30),(R Z692 u30 30)⟩,⟨(R u106 Z1752 106),(R (R Z5755 u36 36) u38 38),(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨(R Z2673 u36 36),Z6715,(R Z2673 u36 36),(R Z2673 u36 36)⟩,⟨Z3589,(R Z7463 u108 108),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3813,(R (R Z7687 u118 118) u122 122),(R Z163 u36 36)⟩,⟨(R (R Z965 u81 81) u84 84),(R Z5160 u38 38),(R (R Z965 u81 81) u84 84),(R (R Z965 u81 81) u84 84)⟩,⟨(R Z2028 u104 104),(R Z6023 u118 118),(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R u127 Z3051 127),(R Z6921 u30 30),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u15 Z320 15),Z4636,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R Z1285 u81 81),(R Z5308 u84 84),(R Z1285 u81 81),(R Z1285 u81 81)⟩,⟨Z2318,(R Z6348 u122 122),Z2318,Z2318⟩,⟨(R u127 Z3250 127),(R Z7095 u74 74),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u79 Z550 79),Z4916,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R Z1471 u30 30),(R (R Z5599 u38 38) u96 96),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R (R Z2505 u104 104) u108 108),Z6588,(R (R Z2505 u104 104) u108 108),(R (R Z2505 u104 104) u108 108)⟩,⟨Z3417,(R (R Z7350 u30 30) u116 116),Z3417,Z3417⟩⟩,⟨⟨(R Z722 u74 74),(R Z5024 u38 38),(R Z722 u74 74),(R Z722 u74 74)⟩,⟨Z1798,(R Z5778 u36 36),Z1798,Z1798⟩,⟨Z2766,Z6764,Z2766,Z2766⟩,⟨Z3637,(R Z7576 u118 118),Z3637,Z3637⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3697,(R (R Z7624 u108 108) u116 116),(R u65 Z21 65)⟩,⟨(R u79 Z753 79),(R (R Z5057 u84 84) u86 86),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R Z1892 u38 38),(R Z5807 u38 38),(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨Z2859,(R Z6818 u30 30),Z2859,Z2859⟩⟩,⟨⟨(R u1 Z200 1),Z3861,(R (R (R Z7715 u30 30) u104 104) u116 116),(R u1 Z200 1)⟩,⟨(R (R Z1070 u81 81) u86 86),(R (R Z5212 u36 36) u84 84),(R (R Z1070 u81 81) u86 86),(R (R Z1070 u81 81) u86 86)⟩,⟨(R u106 Z2113 106),(R Z6124 u74 74),(R u106 Z2113 106),(R u106 Z2113 106)⟩,⟨(R (R (R Z3121 u108 108) u116 116) u122 122),Z6974,(R (R (R Z3121 u108 108) u116 116) u122 122),(R (R (R Z3121 u108 108) u116 116) u122 122)⟩⟩,⟨⟨(R u88 Z385 88),(R Z4780 u84 84),(R u88 Z385 88),(R u88 Z385 88)⟩,⟨Z1371,(R (R Z5371 u86 86) u96 96),Z1371,Z1371⟩,⟨(R (R Z2369 u38 38) u42 42),Z6472,(R (R Z2369 u38 38) u42 42),(R (R Z2369 u38 38) u42 42)⟩,⟨(R u63 Z3271 63),(R (R (R Z7125 u30 30) u74 74) u116 116),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨Z608,(R (R Z4942 u36 36) u86 86),Z608,Z608⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z5667 u36 36),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u49 Z2544 49),(R (R Z6643 u104 104) u116 116),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3500,(R Z7422 u122 122),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3735,Z7644,(R u65 Z65 65)⟩,⟨(R u79 Z786 79),(R Z5083 u86 86),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z1922,Z5837,Z1922,Z1922⟩,⟨(R u49 Z2930 49),(R (R Z6836 u30 30) u116 116),(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨Z247,(R Z4009 u36 36),(R Z7739 u118 118),Z247⟩,⟨(R u88 Z1159 88),(R (R (R Z5259 u38 38) u84 84) u96 96),(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨Z2198,(R (R Z6164 u74 74) u118 118),Z2198,Z2198⟩,⟨(R u127 Z3162 127),(R Z6994 u104 104),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u65 Z447 65),(R Z4855 u96 96),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1399,(R Z5394 u86 86),Z1399,Z1399⟩,⟨Z2388,(R (R Z6516 u30 30) u108 108),Z2388,Z2388⟩,⟨Z3322,Z7295,Z3322,Z3322⟩⟩,⟨⟨(R u79 Z648 79),(R Z4980 u96 96),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5723 u38 38) u96 96),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2652,(R (R Z6683 u108 108) u118 118),Z2652,Z2652⟩,⟨Z3540,(R (R Z7442 u30 30) u118 118),Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3765,(R (R Z7668 u104 104) u108 108),(R u65 Z126 65)⟩,⟨Z922,(R Z5144 u96 96),Z922,Z922⟩,⟨Z1984,Z5968,Z1984,Z1984⟩,⟨(R Z2990 u42 42),(R (R Z6881 u116 116) u118 118),(R Z2990 u42 42),(R Z2990 u42 42)⟩⟩,⟨⟨Z291,(R Z4557 u36 36),(R (R Z7794 u116 116) u118 118),Z291⟩,⟨Z1259,(R (R Z5281 u38 38) u84 84),Z1259,Z1259⟩,⟨Z2261,(R Z6284 u116 116),Z2261,Z2261⟩,⟨(R (R Z3225 u118 118) u122 122),(R (R Z7035 u116 116) u122 122),(R (R Z3225 u118 118) u122 122),(R (R Z3225 u118 118) u122 122)⟩⟩,⟨⟨(R u15 Z513 15),Z4881,(R u15 Z513 15),(R u15 Z513 15)⟩,⟨Z1423,(R Z5510 u96 96),Z1423,Z1423⟩,⟨Z2465,Z6555,Z2465,Z2465⟩,⟨Z3376,Z7335,Z3376,Z3376⟩⟩,⟨⟨(R Z696 u30 30),(R Z5009 u96 96),(R Z696 u30 30),(R Z696 u30 30)⟩,⟨Z1757,(R (R Z5759 u36 36) u38 38),Z1757,Z1757⟩,⟨(R u49 Z2706 49),Z6721,(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3596,(R (R Z7471 u104 104) u116 116),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R Z167 u36 36),Z3820,(R (R Z7692 u30 30) u108 108),(R Z167 u36 36)⟩,⟨Z979,(R Z5164 u38 38),Z979,Z979⟩,⟨Z2040,Z6040,Z2040,Z2040⟩,⟨(R u127 Z3062 127),(R Z6925 u104 104),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u79 Z335 79),(R Z4741 u36 36),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1291,(R (R Z5317 u36 36) u86 86),Z1291,Z1291⟩,⟨Z2327,Z6416,Z2327,Z2327⟩,⟨(R u127 Z3254 127),(R Z7108 u74 74),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u79 Z557 79),(R (R Z4921 u84 84) u86 86),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1481,(R Z5606 u96 96),Z1481,Z1481⟩,⟨(R u49 Z2515 49),(R Z6596 u118 118),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3433,(R Z7359 u116 116),Z3433,Z3433⟩⟩,⟨⟨(R u15 Z728 15),(R Z5028 u38 38),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1808,(R Z5782 u36 36),Z1808,Z1808⟩,⟨(R Z2778 u38 38),(R Z6774 u108 108),(R Z2778 u38 38),(R Z2778 u38 38)⟩,⟨Z3644,(R Z7580 u30 30),Z3644,Z3644⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3665,(R (R Z7585 u30 30) u116 116),(R u1 Z4 1)⟩,⟨(R u15 Z741 15),Z5044,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1814,(R Z5787 u36 36),Z1814,Z1814⟩,⟨(R u63 Z2820 63),Z6784,(R u63 Z2820 63),(R u63 Z2820 63)⟩⟩,⟨⟨Z180,Z3830,(R Z7697 u30 30),Z180⟩,⟨(R Z995 u24 24),(R (R Z5195 u84 84) u86 86),(R Z995 u24 24),(R Z995 u24 24)⟩,⟨(R (R Z2056 u36 36) u38 38),Z6068,(R (R Z2056 u36 36) u38 38),(R (R Z2056 u36 36) u38 38)⟩,⟨Z3082,Z6936,Z3082,Z3082⟩⟩,⟨⟨(R u79 Z346 79),Z4750,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R u82 Z1316 82),(R Z5336 u86 86),(R u82 Z1316 82),(R u82 Z1316 82)⟩,⟨Z2339,(R Z6443 u118 118),Z2339,Z2339⟩,⟨(R u127 Z3259 127),(R (R Z7113 u74 74) u108 108),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨Z576,(R (R Z4927 u36 36) u84 84),Z576,Z576⟩,⟨Z1496,(R Z5615 u36 36),Z1496,Z1496⟩,⟨(R u113 Z2526 113),Z6616,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3452,(R (R Z7381 u104 104) u118 118),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3706,(R (R Z7632 u118 118) u122 122),(R u65 Z30 65)⟩,⟨(R u15 Z759 15),(R Z5069 u84 84),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z1899,(R Z5812 u38 38),Z1899,Z1899⟩,⟨(R Z2881 u24 24),(R Z6824 u108 108),(R Z2881 u24 24),(R Z2881 u24 24)⟩⟩,⟨⟨(R u1 Z213 1),Z3868,(R (R Z7723 u30 30) u108 108),(R u1 Z213 1)⟩,⟨Z1086,(R (R Z5226 u38 38) u84 84),Z1086,Z1086⟩,⟨(R u106 Z2167 106),(R Z6132 u74 74),(R u106 Z2167 106),(R u106 Z2167 106)⟩,⟨(R u63 Z3126 63),(R Z6981 u122 122),(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨(R Z401 u104 104),(R Z4795 u86 86),(R Z401 u104 104),(R Z401 u104 104)⟩,⟨Z1387,(R (R Z5377 u36 36) u86 86),Z1387,Z1387⟩,⟨Z2377,Z6480,Z2377,Z2377⟩,⟨(R u127 Z3292 127),(R (R Z7136 u74 74) u122 122),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R Z616 u108 108),(R Z4950 u86 86),(R Z616 u108 108),(R Z616 u108 108)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5700,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨Z2594,(R (R Z6651 u104 104) u122 122),Z2594,Z2594⟩,⟨Z3512,(R Z7427 u104 104),Z3512,Z3512⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3745,(R Z7650 u118 118),(R u1 Z89 1)⟩,⟨(R Z810 u96 96),(R Z5092 u36 36),(R Z810 u96 96),(R Z810 u96 96)⟩,⟨Z1968,Z5857,Z1968,Z1968⟩,⟨(R u113 Z2956 113),(R Z6846 u118 118),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R Z269 u38 38),(R Z4153 u38 38),(R (R Z7751 u104 104) u116 116),(R Z269 u38 38)⟩,⟨Z1181,(R (R Z5265 u84 84) u96 96),Z1181,Z1181⟩,⟨Z2215,Z6244,Z2215,Z2215⟩,⟨Z3182,(R Z7008 u122 122),Z3182,Z3182⟩⟩,⟨⟨Z460,(R Z4864 u36 36),Z460,Z460⟩,⟨Z1404,(R Z5409 u86 86),Z1404,Z1404⟩,⟨Z2398,(R (R Z6528 u30 30) u118 118),Z2398,Z2398⟩,⟨Z3328,(R Z7300 u104 104),Z3328,Z3328⟩⟩,⟨⟨(R u79 Z660 79),Z4988,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R (R (R Z1734 u36 36) u38 38) u42 42),(R Z5745 u96 96),(R (R (R Z1734 u36 36) u38 38) u42 42),(R (R (R Z1734 u36 36) u38 38) u42 42)⟩,⟨Z2662,(R Z6692 u116 116),Z2662,Z2662⟩,⟨Z3560,(R Z7450 u116 116),Z3560,Z3560⟩⟩⟩,⟨⟨⟨Z139,Z3793,(R Z7677 u122 122),Z139⟩,⟨Z940,(R Z5152 u36 36),Z940,Z940⟩,⟨Z2002,Z5991,Z2002,Z2002⟩,⟨(R u63 Z3025 63),(R Z6891 u74 74),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R Z299 u86 86),(R Z4579 u36 36),(R (R (R Z7831 u104 104) u116 116) u122 122),(R Z299 u86 86)⟩,⟨Z1267,(R Z5290 u84 84),Z1267,Z1267⟩,⟨(R (R Z2268 u36 36) u42 42),Z6304,(R (R Z2268 u36 36) u42 42),(R (R Z2268 u36 36) u42 42)⟩,⟨(R u63 Z3237 63),(R (R Z7067 u74 74) u122 122),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u15 Z525 15),Z4901,(R u15 Z525 15),(R u15 Z525 15)⟩,⟨(R (R Z1442 u84 84) u96 96),(R Z5539 u96 96),(R (R Z1442 u84 84) u96 96),(R (R Z1442 u84 84) u96 96)⟩,⟨Z2477,(R Z6563 u118 118),Z2477,Z2477⟩,⟨Z3394,(R Z7342 u122 122),Z3394,Z3394⟩⟩,⟨⟨Z711,(R Z5015 u36 36),Z711,Z711⟩,⟨Z1783,(R Z5765 u36 36),Z1783,Z1783⟩,⟨(R u113 Z2739 113),(R Z6728 u116 116),(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3617,(R (R Z7487 u116 116) u122 122),Z3617,Z3617⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3686,(R Z7595 u118 118),(R u1 Z8 1)⟩,⟨(R u79 Z745 79),Z5049,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R (R (R Z1865 u104 104) u108 108) u116 116),(R Z5792 u38 38),(R (R (R Z1865 u104 104) u108 108) u116 116),(R (R (R Z1865 u104 104) u108 108) u116 116)⟩,⟨(R u127 Z2837 127),(R Z6790 u116 116),(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R Z190 u84 84),Z3843,(R (R Z7703 u30 30) u118 118),(R Z190 u84 84)⟩,⟨Z1031,(R (R (R Z5199 u38 38) u84 84) u86 86),Z1031,Z1031⟩,⟨Z2102,Z6088,Z2102,Z2102⟩,⟨Z3088,(R Z6960 u30 30),Z3088,Z3088⟩⟩,⟨⟨Z360,(R Z4759 u38 38),Z360,Z360⟩,⟨Z1341,(R Z5349 u86 86),Z1341,Z1341⟩,⟨Z2345,Z6453,Z2345,Z2345⟩,⟨Z3264,(R (R Z7117 u74 74) u122 122),Z3264,Z3264⟩⟩,⟨⟨Z585,(R Z4932 u84 84),Z585,Z585⟩,⟨Z1533,Z5630,Z1533,Z1533⟩,⟨(R u113 Z2531 113),(R Z6628 u122 122),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3460,(R (R Z7397 u118 118) u122 122),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3724,(R (R Z7636 u30 30) u104 104),(R u1 Z37 1)⟩,⟨(R u15 Z763 15),(R Z5074 u86 86),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z1907,(R Z5816 u38 38),Z1907,Z1907⟩,⟨Z2912,(R Z6829 u30 30),Z2912,Z2912⟩⟩,⟨⟨(R u65 Z227 65),Z3878,(R (R Z7727 u30 30) u116 116),(R u65 Z227 65)⟩,⟨(R (R (R Z1102 u18 18) u24 24) u30 30),(R (R Z5238 u38 38) u84 84),(R (R (R Z1102 u18 18) u24 24) u30 30),(R (R (R Z1102 u18 18) u24 24) u30 30)⟩,⟨(R (R (R u106 (R Z2186 u74 74) 106) u108 108) u122 122),(R (R Z6144 u74 74) u104 104),(R (R (R u106 (R Z2186 u74 74) 106) u108 108) u122 122),(R (R (R u106 (R Z2186 u74 74) 106) u108 108) u122 122)⟩,⟨(R u63 Z3138 63),(R (R Z6985 u30 30) u104 104),(R u63 Z3138 63),(R u63 Z3138 63)⟩⟩,⟨⟨(R u1 Z414 1),(R Z4816 u36 36),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1392,(R (R Z5381 u36 36) u86 86),Z1392,Z1392⟩,⟨(R u106 Z2381 106),(R Z6492 u122 122),(R u106 Z2381 106),(R u106 Z2381 106)⟩,⟨(R u127 Z3298 127),(R (R (R Z7156 u74 74) u104 104) u118 118),(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩,⟨⟨(R u15 Z621 15),Z4966,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R Z1629 u30 30),(R (R Z5714 u36 36) u96 96),(R Z1629 u30 30),(R Z1629 u30 30)⟩,⟨(R u49 Z2598 49),(R Z6663 u116 116),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3527,(R Z7433 u122 122),Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3758,(R Z7657 u116 116),(R u1 Z101 1)⟩,⟨(R u82 Z910 82),(R Z5116 u96 96),(R u82 Z910 82),(R u82 Z910 82)⟩,⟨(R (R Z1974 u104 104) u118 118),Z5868,(R (R Z1974 u104 104) u118 118),(R (R Z1974 u104 104) u118 118)⟩,⟨Z2976,(R Z6861 u118 118),Z2976,Z2976⟩⟩,⟨⟨(R Z273 u38 38),(R (R Z4209 u84 84) u96 96),(R (R Z7760 u108 108) u116 116),(R Z273 u38 38)⟩,⟨(R u88 (R (R Z1231 u84 84) u86 86) 88),(R (R Z5269 u36 36) u84 84),(R u88 (R (R Z1231 u84 84) u86 86) 88),(R u88 (R (R Z1231 u84 84) u86 86) 88)⟩,⟨(R Z2237 u108 108),Z6260,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R Z3199 u30 30),(R (R Z7017 u104 104) u108 108),(R Z3199 u30 30),(R Z3199 u30 30)⟩⟩,⟨⟨Z473,(R Z4870 u38 38),Z473,Z473⟩,⟨Z1408,(R Z5415 u86 86),Z1408,Z1408⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6539,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3352,Z7320,Z3352,Z3352⟩⟩,⟨⟨Z678,Z5000,Z678,Z678⟩,⟨(R u106 Z1749 106),(R Z5750 u96 96),(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨(R Z2670 u36 36),(R (R Z6708 u116 116) u122 122),(R Z2670 u36 36),(R Z2670 u36 36)⟩,⟨Z3577,(R Z7458 u116 116),Z3577,Z3577⟩⟩⟩,⟨⟨⟨Z153,Z3800,(R (R Z7681 u108 108) u122 122),Z153⟩,⟨Z961,(R Z5156 u36 36),Z961,Z961⟩,⟨(R Z2024 u104 104),Z6016,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u127 Z3045 127),(R (R Z6900 u74 74) u122 122),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u15 Z309 15),(R Z4613 u38 38),(R (R (R Z7852 u116 116) u118 118) u122 122),(R u15 Z309 15)⟩,⟨Z1277,(R Z5304 u84 84),Z1277,Z1277⟩,⟨Z2303,Z6336,Z2303,Z2303⟩,⟨(R u63 Z3247 63),(R (R Z7077 u74 74) u108 108),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u79 Z543 79),(R Z4910 u96 96),(R u79 Z543 79),(R u79 Z543 79)⟩,⟨Z1447,(R Z5548 u36 36),Z1447,Z1447⟩,⟨(R (R Z2502 u104 104) u108 108),(R Z6576 u104 104),(R (R Z2502 u104 104) u108 108),(R (R Z2502 u104 104) u108 108)⟩,⟨Z3412,(R (R Z7346 u30 30) u104 104),Z3412,Z3412⟩⟩,⟨⟨(R Z719 u74 74),(R Z5020 u36 36),(R Z719 u74 74),(R Z719 u74 74)⟩,⟨(R Z1789 u36 36),(R Z5775 u36 36),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨Z2755,(R (R Z6741 u74 74) u104 104),Z2755,Z2755⟩,⟨Z3632,Z7572,Z3632,Z3632⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3691,(R (R Z7616 u104 104) u118 118),(R u1 Z18 1)⟩,⟨(R u79 Z749 79),Z5053,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R (R (R Z1869 u104 104) u108 108) u116 116),(R Z5803 u38 38),(R (R (R Z1869 u104 104) u108 108) u116 116),(R (R (R Z1869 u104 104) u108 108) u116 116)⟩,⟨(R u127 Z2849 127),(R Z6811 u104 104),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨Z194,Z3854,(R (R Z7710 u30 30) u118 118),Z194⟩,⟨Z1049,(R (R Z5205 u84 84) u86 86),Z1049,Z1049⟩,⟨(R Z2108 u42 42),(R Z6108 u74 74),(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨(R (R (R Z3118 u108 108) u116 116) u122 122),(R Z6971 u30 30),(R (R (R Z3118 u108 108) u116 116) u122 122),(R (R (R Z3118 u108 108) u116 116) u122 122)⟩⟩,⟨⟨(R Z377 u24 24),(R (R Z4773 u84 84) u96 96),(R Z377 u24 24),(R Z377 u24 24)⟩,⟨Z1366,(R (R (R Z5364 u38 38) u86 86) u96 96),Z1366,Z1366⟩,⟨Z2352,(R Z6465 u104 104),Z2352,Z2352⟩,⟨(R u63 Z3268 63),(R (R (R Z7121 u30 30) u74 74) u104 104),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨Z590,(R Z4936 u84 84),Z590,Z590⟩,⟨(R (R Z1548 u86 86) u96 96),(R Z5661 u96 96),(R (R Z1548 u86 86) u96 96),(R (R Z1548 u86 86) u96 96)⟩,⟨Z2541,(R (R Z6636 u104 104) u108 108),Z2541,Z2541⟩,⟨Z3465,Z7415,Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3729,(R (R Z7641 u30 30) u118 118),(R u1 Z44 1)⟩,⟨(R u15 Z767 15),(R (R Z5079 u38 38) u86 86),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z1918,Z5828,Z1918,Z1918⟩,⟨(R u49 Z2921 49),(R Z6833 u30 30),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u65 Z238 65),Z3882,(R (R (R Z7731 u30 30) u116 116) u122 122),(R u65 Z238 65)⟩,⟨(R Z1154 u24 24),(R (R Z5248 u36 36) u84 84),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2191,(R (R Z6159 u74 74) u116 116),Z2191,Z2191⟩,⟨(R u127 Z3152 127),(R (R Z6990 u30 30) u118 118),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u1 Z424 1),(R Z4839 u36 36),(R u1 Z424 1),(R u1 Z424 1)⟩,⟨Z1396,(R (R Z5387 u38 38) u86 86),Z1396,Z1396⟩,⟨(R u106 Z2385 106),(R (R Z6507 u30 30) u104 104),(R u106 Z2385 106),(R u106 Z2385 106)⟩,⟨Z3319,(R (R (R Z7170 u74 74) u116 116) u118 118),Z3319,Z3319⟩⟩,⟨⟨(R u79 Z645 79),Z4974,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5720 u38 38) u96 96),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2634 113),(R Z6675 u108 108),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3533,(R (R Z7437 u30 30) u104 104),Z3533,Z3533⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3762,(R Z7662 u108 108),(R u65 Z116 65)⟩,⟨(R (R u82 (R Z914 u81 81) 82) u84 84),(R Z5129 u38 38),(R (R u82 (R Z914 u81 81) 82) u84 84),(R (R u82 (R Z914 u81 81) 82) u84 84)⟩,⟨Z1978,Z5890,Z1978,Z1978⟩,⟨Z2987,(R (R Z6875 u108 108) u116 116),Z2987,Z2987⟩⟩,⟨⟨Z284,(R Z4385 u38 38),(R (R Z7767 u116 116) u122 122),Z284⟩,⟨Z1236,(R (R Z5275 u36 36) u84 84),Z1236,Z1236⟩,⟨Z2248,(R Z6276 u108 108),Z2248,Z2248⟩,⟨Z3213,(R (R Z7030 u108 108) u122 122),Z3213,Z3213⟩⟩,⟨⟨(R Z484 u42 42),(R Z4874 u38 38),(R Z484 u42 42),(R Z484 u42 42)⟩,⟨Z1412,(R Z5470 u36 36),Z1412,Z1412⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6548,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3372,(R Z7332 u30 30),Z3372,Z3372⟩⟩,⟨⟨Z693,(R Z5006 u96 96),Z693,Z693⟩,⟨(R u106 Z1753 106),(R (R Z5756 u36 36) u38 38),(R u106 Z1753 106),(R u106 Z1753 106)⟩,⟨Z2700,Z6716,Z2700,Z2700⟩,⟨Z3591,(R Z7465 u116 116),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3814,(R Z7688 u30 30),(R Z164 u36 36)⟩,⟨(R (R Z966 u81 81) u84 84),(R Z5161 u38 38),(R (R Z966 u81 81) u84 84),(R (R Z966 u81 81) u84 84)⟩,⟨Z2029,(R Z6027 u122 122),Z2029,Z2029⟩,⟨(R u127 Z3056 127),Z6922,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u79 Z328 79),Z4696,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨(R Z1286 u81 81),(R Z5310 u84 84),(R Z1286 u81 81),(R Z1286 u81 81)⟩,⟨Z2319,Z6404,Z2319,Z2319⟩,⟨(R u127 Z3251 127),(R (R Z7096 u30 30) u74 74),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u79 Z551 79),Z4917,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1478,(R Z5600 u96 96),Z1478,Z1478⟩,⟨(R u49 Z2509 49),(R Z6591 u116 116),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3418,(R (R Z7351 u30 30) u118 118),Z3418,Z3418⟩⟩,⟨⟨(R Z723 u74 74),(R Z5025 u38 38),(R Z723 u74 74),(R Z723 u74 74)⟩,⟨Z1799,(R Z5779 u36 36),Z1799,Z1799⟩,⟨Z2768,Z6767,Z2768,Z2768⟩,⟨Z3639,(R Z7577 u122 122),Z3639,Z3639⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3699,(R (R Z7625 u108 108) u118 118),(R u65 Z23 65)⟩,⟨(R u79 Z754 79),(R Z5060 u84 84),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R Z1893 u38 38),(R Z5808 u38 38),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨Z2860,Z6819,Z2860,Z2860⟩⟩,⟨⟨(R u1 Z201 1),Z3862,(R (R (R Z7716 u30 30) u104 104) u118 118),(R u1 Z201 1)⟩,⟨(R (R Z1071 u81 81) u86 86),(R (R Z5213 u38 38) u84 84),(R (R Z1071 u81 81) u86 86),(R (R Z1071 u81 81) u86 86)⟩,⟨(R u106 Z2115 106),(R (R Z6125 u30 30) u74 74),(R u106 Z2115 106),(R u106 Z2115 106)⟩,⟨(R (R Z3122 u108 108) u116 116),(R Z6975 u104 104),(R (R Z3122 u108 108) u116 116),(R (R Z3122 u108 108) u116 116)⟩⟩,⟨⟨Z390,(R Z4782 u84 84),Z390,Z390⟩,⟨Z1375,(R (R Z5372 u86 86) u96 96),Z1375,Z1375⟩,⟨(R (R Z2370 u38 38) u42 42),(R Z6473 u108 108),(R (R Z2370 u38 38) u42 42),(R (R Z2370 u38 38) u42 42)⟩,⟨(R u63 Z3272 63),(R (R (R Z7126 u30 30) u74 74) u118 118),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R Z612 u74 74),(R (R Z4943 u38 38) u86 86),(R Z612 u74 74),(R Z612 u74 74)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5668 u36 36),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u49 Z2546 49),(R (R Z6644 u104 104) u116 116),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3501,(R Z7423 u30 30),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z67 65) 82),Z3737,(R Z7645 u104 104),(R u82 (R u65 Z67 65) 82)⟩,⟨(R u79 Z788 79),(R Z5084 u86 86),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z1923,Z5853,Z1923,Z1923⟩,⟨(R u49 Z2932 49),(R (R Z6837 u30 30) u118 118),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨Z249,(R Z4085 u38 38),(R Z7745 u116 116),Z249⟩,⟨(R u88 Z1161 88),(R (R Z5260 u84 84) u96 96),(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨Z2210,(R (R Z6166 u74 74) u122 122),Z2210,Z2210⟩,⟨(R u127 Z3163 127),(R Z6998 u116 116),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u65 Z449 65),(R Z4857 u96 96),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1400,(R Z5395 u86 86),Z1400,Z1400⟩,⟨Z2390,(R Z6520 u30 30),Z2390,Z2390⟩,⟨Z3323,(R Z7296 u30 30),Z3323,Z3323⟩⟩,⟨⟨(R u79 Z656 79),(R Z4981 u36 36),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5724 u38 38) u96 96),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2654,(R (R Z6684 u108 108) u118 118),Z2654,Z2654⟩,⟨Z3553,(R (R Z7443 u30 30) u122 122),Z3553,Z3553⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3767,(R (R Z7670 u104 104) u116 116),(R u65 Z127 65)⟩,⟨Z925,(R Z5146 u96 96),Z925,Z925⟩,⟨Z1989,Z5984,Z1989,Z1989⟩,⟨(R Z2991 u42 42),(R (R Z6882 u116 116) u122 122),(R Z2991 u42 42),(R Z2991 u42 42)⟩⟩,⟨⟨(R Z294 u86 86),(R Z4565 u36 36),(R (R (R Z7824 u104 104) u108 108) u116 116),(R Z294 u86 86)⟩,⟨Z1260,(R (R Z5282 u38 38) u84 84),Z1260,Z1260⟩,⟨(R (R Z2263 u36 36) u42 42),(R Z6288 u118 118),(R (R Z2263 u36 36) u42 42),(R (R Z2263 u36 36) u42 42)⟩,⟨(R Z3226 u122 122),(R Z7056 u74 74),(R Z3226 u122 122),(R Z3226 u122 122)⟩⟩,⟨⟨(R u15 Z517 15),Z4890,(R u15 Z517 15),(R u15 Z517 15)⟩,⟨Z1424,(R (R Z5532 u36 36) u96 96),Z1424,Z1424⟩,⟨Z2466,Z6556,Z2466,Z2466⟩,⟨Z3378,(R Z7336 u104 104),Z3378,Z3378⟩⟩,⟨⟨(R Z697 u30 30),(R Z5010 u96 96),(R Z697 u30 30),(R Z697 u30 30)⟩,⟨(R u106 Z1758 106),(R (R Z5760 u36 36) u38 38),(R u106 Z1758 106),(R u106 Z1758 106)⟩,⟨(R u49 Z2707 49),Z6722,(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3613,(R (R Z7472 u104 104) u118 118),Z3613,Z3613⟩⟩⟩,⟨⟨⟨Z172,Z3823,(R Z7693 u30 30),Z172⟩,⟨Z980,Z5191,Z980,Z980⟩,⟨Z2050,Z6054,Z2050,Z2050⟩,⟨(R u127 Z3063 127),(R Z6929 u116 116),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u79 Z340 79),(R Z4742 u38 38),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1292,(R (R Z5318 u38 38) u86 86),Z1292,Z1292⟩,⟨Z2328,(R Z6423 u104 104),Z2328,Z2328⟩,⟨(R u127 Z3255 127),(R Z7109 u74 74),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨Z562,(R Z4923 u84 84),Z562,Z562⟩,⟨Z1482,(R (R Z5608 u36 36) u38 38),Z1482,Z1482⟩,⟨(R u49 Z2518 49),(R Z6599 u122 122),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3434,(R Z7360 u118 118),Z3434,Z3434⟩⟩,⟨⟨(R u15 Z730 15),Z5030,(R u15 Z730 15),(R u15 Z730 15)⟩,⟨Z1809,(R Z5783 u36 36),Z1809,Z1809⟩,⟨Z2806,(R Z6777 u118 118),Z2806,Z2806⟩,⟨Z3645,(R (R Z7581 u30 30) u104 104),Z3645,Z3645⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3670,(R (R Z7586 u30 30) u118 118),(R u1 Z5 1)⟩,⟨(R u79 Z742 79),Z5045,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1815,(R Z5788 u36 36),Z1815,Z1815⟩,⟨(R u63 Z2826 63),Z6785,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨Z182,Z3831,(R (R Z7700 u30 30) u108 108),Z182⟩,⟨(R (R Z996 u18 18) u24 24),(R (R Z5196 u84 84) u86 86),(R (R Z996 u18 18) u24 24),(R (R Z996 u18 18) u24 24)⟩,⟨Z2083,(R Z6075 u104 104),Z2083,Z2083⟩,⟨Z3085,Z6938,Z3085,Z3085⟩⟩,⟨⟨Z353,(R Z4752 u86 86),Z353,Z353⟩,⟨(R u82 Z1319 82),(R (R Z5341 u86 86) u96 96),(R u82 Z1319 82),(R u82 Z1319 82)⟩,⟨Z2342,(R Z6444 u118 118),Z2342,Z2342⟩,⟨(R u127 Z3260 127),(R Z7114 u74 74),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨Z579,(R (R Z4928 u38 38) u84 84),Z579,Z579⟩,⟨Z1497,(R Z5617 u38 38),Z1497,Z1497⟩,⟨(R u113 Z2527 113),(R Z6620 u116 116),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3454,(R (R Z7382 u104 104) u122 122),Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u81 81),Z3716,(R Z7633 u30 30),(R (R u65 Z34 65) u81 81)⟩,⟨(R u15 Z760 15),(R Z5070 u84 84),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1900,(R Z5813 u38 38),Z1900,Z1900⟩,⟨(R Z2883 u24 24),(R Z6826 u116 116),(R Z2883 u24 24),(R Z2883 u24 24)⟩⟩,⟨⟨(R u65 Z221 65),Z3873,(R (R (R Z7724 u30 30) u108 108) u116 116),(R u65 Z221 65)⟩,⟨(R (R (R Z1097 u18 18) u24 24) u30 30),(R Z5232 u84 84),(R (R (R Z1097 u18 18) u24 24) u30 30),(R (R (R Z1097 u18 18) u24 24) u30 30)⟩,⟨(R (R (R u106 Z2183 106) u108 108) u122 122),(R Z6136 u74 74),(R (R (R u106 Z2183 106) u108 108) u122 122),(R (R (R u106 Z2183 106) u108 108) u122 122)⟩,⟨(R u63 Z3127 63),(R Z6982 u30 30),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z406,(R Z4796 u86 86),Z406,Z406⟩,⟨Z1388,(R (R Z5378 u36 36) u86 86),Z1388,Z1388⟩,⟨Z2378,(R Z6484 u116 116),Z2378,Z2378⟩,⟨(R u127 Z3293 127),(R (R Z7144 u74 74) u122 122),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨(R (R Z617 u74 74) u108 108),(R Z4955 u96 96),(R (R Z617 u74 74) u108 108),(R (R Z617 u74 74) u108 108)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R (R (R Z5708 u36 36) u38 38) u96 96),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u49 Z2595 49),(R (R Z6652 u104 104) u122 122),(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3517,(R Z7429 u108 108),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3746,(R Z7651 u122 122),(R u1 Z91 1)⟩,⟨(R u49 (R u1 Z827 1) 49),(R Z5093 u38 38),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R (R Z1971 u104 104) u118 118),Z5859,(R (R Z1971 u104 104) u118 118),(R (R Z1971 u104 104) u118 118)⟩,⟨(R u113 Z2958 113),(R Z6853 u116 116),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R Z270 u38 38),(R Z4155 u38 38),(R (R Z7752 u104 104) u118 118),(R Z270 u38 38)⟩,⟨(R u88 Z1218 88),(R (R Z5266 u84 84) u96 96),(R u88 Z1218 88),(R u88 Z1218 88)⟩,⟨Z2229,Z6245,Z2229,Z2229⟩,⟨Z3183,(R Z7009 u104 104),Z3183,Z3183⟩⟩,⟨⟨Z465,(R Z4865 u36 36),Z465,Z465⟩,⟨Z1405,(R Z5411 u86 86),Z1405,Z1405⟩,⟨Z2401,(R (R Z6532 u30 30) u122 122),Z2401,Z2401⟩,⟨Z3333,(R Z7304 u116 116),Z3333,Z3333⟩⟩,⟨⟨Z669,Z4989,Z669,Z669⟩,⟨(R (R Z1735 u36 36) u38 38),(R Z5747 u96 96),(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨Z2665,(R Z6695 u118 118),Z2665,Z2665⟩,⟨Z3561,(R Z7451 u118 118),Z3561,Z3561⟩⟩⟩,⟨⟨⟨Z141,Z3794,(R Z7678 u108 108),Z141⟩,⟨Z941,(R Z5153 u36 36),Z941,Z941⟩,⟨Z2003,Z5996,Z2003,Z2003⟩,⟨(R u63 Z3030 63),(R (R Z6894 u74 74) u104 104),(R u63 Z3030 63),(R u63 Z3030 63)⟩⟩,⟨⟨Z300,(R Z4605 u38 38),(R (R (R Z7832 u104 104) u118 118) u122 122),Z300⟩,⟨Z1268,(R Z5299 u84 84),Z1268,Z1268⟩,⟨Z2295,(R Z6308 u30 30),Z2295,Z2295⟩,⟨(R u63 Z3238 63),(R Z7070 u74 74),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u15 Z530 15),Z4903,(R u15 Z530 15),(R u15 Z530 15)⟩,⟨(R Z1443 u96 96),(R (R Z5542 u36 36) u38 38),(R Z1443 u96 96),(R Z1443 u96 96)⟩,⟨Z2478,(R Z6564 u118 118),Z2478,Z2478⟩,⟨Z3395,(R Z7343 u30 30),Z3395,Z3395⟩⟩,⟨⟨Z712,(R Z5017 u36 36),Z712,Z712⟩,⟨(R Z1786 u36 36),(R Z5766 u36 36),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u113 Z2743 113),(R Z6729 u118 118),(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3618,Z7568,Z3618,Z3618⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3688,(R Z7596 u122 122),(R u1 Z9 1)⟩,⟨(R u79 Z746 79),Z5050,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R (R Z1866 u104 104) u108 108),(R Z5793 u38 38),(R (R Z1866 u104 104) u108 108),(R (R Z1866 u104 104) u108 108)⟩,⟨(R u127 Z2840 127),(R Z6791 u118 118),(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R Z191 u84 84),Z3845,(R (R Z7704 u30 30) u122 122),(R Z191 u84 84)⟩,⟨Z1032,(R (R Z5200 u84 84) u86 86),Z1032,Z1032⟩,⟨(R Z2104 u42 42),(R Z6092 u116 116),(R Z2104 u42 42),(R Z2104 u42 42)⟩,⟨Z3091,(R Z6964 u104 104),Z3091,Z3091⟩⟩,⟨⟨Z364,Z4764,Z364,Z364⟩,⟨Z1343,(R Z5350 u86 86),Z1343,Z1343⟩,⟨Z2347,Z6456,Z2347,Z2347⟩,⟨(R u63 Z3265 63),(R (R Z7118 u30 30) u74 74),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨Z586,(R Z4933 u84 84),Z586,Z586⟩,⟨Z1536,Z5639,Z1536,Z1536⟩,⟨(R u113 Z2534 113),(R Z6631 u104 104),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3462,Z7411,Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3725,(R (R Z7638 u30 30) u108 108),(R u1 Z39 1)⟩,⟨(R u15 Z764 15),(R Z5075 u86 86),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨Z1911,Z5824,Z1911,Z1911⟩,⟨(R u49 Z2914 49),(R Z6830 u30 30),(R u49 Z2914 49),(R u49 Z2914 49)⟩⟩,⟨⟨(R u65 Z232 65),Z3879,(R (R Z7728 u30 30) u118 118),(R u65 Z232 65)⟩,⟨Z1129,(R Z5244 u84 84),Z1129,Z1129⟩,⟨(R (R u106 (R Z2187 u74 74) 106) u122 122),(R Z6148 u74 74),(R (R u106 (R Z2187 u74 74) 106) u122 122),(R (R u106 (R Z2187 u74 74) 106) u122 122)⟩,⟨(R u63 Z3139 63),(R (R Z6987 u30 30) u108 108),(R u63 Z3139 63),(R u63 Z3139 63)⟩⟩,⟨⟨(R u1 Z415 1),(R Z4827 u96 96),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1393,(R (R Z5382 u38 38) u86 86),Z1393,Z1393⟩,⟨Z2382,(R Z6496 u30 30),Z2382,Z2382⟩,⟨(R Z3316 u96 96),(R (R (R Z7157 u74 74) u104 104) u122 122),(R Z3316 u96 96),(R Z3316 u96 96)⟩⟩,⟨⟨(R u15 Z622 15),(R Z4968 u96 96),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R (R Z1630 u24 24) u30 30),(R (R Z5715 u36 36) u96 96),(R (R Z1630 u24 24) u30 30),(R (R Z1630 u24 24) u30 30)⟩,⟨(R u49 Z2610 49),(R Z6664 u116 116),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3528,(R Z7434 u30 30),Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3759,(R Z7658 u118 118),(R u1 Z103 1)⟩,⟨(R (R (R u82 (R Z911 u81 81) 82) u84 84) u86 86),(R Z5118 u38 38),(R (R (R u82 (R Z911 u81 81) 82) u84 84) u86 86),(R (R (R u82 (R Z911 u81 81) 82) u84 84) u86 86)⟩,⟨(R Z1975 u118 118),Z5869,(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨Z2978,(R (R Z6866 u104 104) u116 116),Z2978,Z2978⟩⟩,⟨⟨Z275,(R (R Z4211 u84 84) u96 96),(R (R Z7761 u108 108) u118 118),Z275⟩,⟨(R (R u88 (R Z1233 u84 84) 88) u96 96),(R (R Z5272 u36 36) u84 84),(R (R u88 (R Z1233 u84 84) 88) u96 96),(R (R u88 (R Z1233 u84 84) 88) u96 96)⟩,⟨(R Z2238 u108 108),Z6264,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R Z3200 u30 30),(R (R Z7019 u104 104) u116 116),(R Z3200 u30 30),(R Z3200 u30 30)⟩⟩,⟨⟨(R Z481 u42 42),(R Z4871 u38 38),(R Z481 u42 42),(R Z481 u42 42)⟩,⟨Z1409,(R Z5416 u86 86),Z1409,Z1409⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z6543 u104 104),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3353,(R Z7321 u30 30),Z3353,Z3353⟩⟩,⟨⟨Z682,(R (R Z5002 u36 36) u96 96),Z682,Z682⟩,⟨Z1750,(R Z5752 u96 96),Z1750,Z1750⟩,⟨(R Z2671 u36 36),(R (R Z6712 u118 118) u122 122),(R Z2671 u36 36),(R Z2671 u36 36)⟩,⟨Z3578,(R Z7459 u118 118),Z3578,Z3578⟩⟩⟩,⟨⟨⟨Z158,Z3810,(R (R Z7685 u116 116) u118 118),Z158⟩,⟨Z963,(R Z5157 u38 38),Z963,Z963⟩,⟨(R Z2025 u104 104),(R Z6019 u116 116),(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R u127 Z3049 127),Z6917,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u15 Z315 15),(R Z4617 u38 38),(R u15 Z315 15),(R u15 Z315 15)⟩,⟨(R Z1282 u81 81),(R Z5305 u84 84),(R Z1282 u81 81),(R Z1282 u81 81)⟩,⟨Z2304,(R Z6340 u116 116),Z2304,Z2304⟩,⟨(R u127 Z3248 127),(R (R Z7079 u74 74) u116 116),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u79 Z544 79),(R Z4911 u36 36),(R u79 Z544 79),(R u79 Z544 79)⟩,⟨Z1464,(R Z5549 u36 36),Z1464,Z1464⟩,⟨(R Z2503 u108 108),Z6580,(R Z2503 u108 108),(R Z2503 u108 108)⟩,⟨Z3413,(R (R Z7348 u30 30) u108 108),Z3413,Z3413⟩⟩,⟨⟨(R Z720 u74 74),(R Z5021 u38 38),(R Z720 u74 74),(R Z720 u74 74)⟩,⟨Z1796,(R Z5776 u36 36),Z1796,Z1796⟩,⟨Z2757,(R (R Z6746 u74 74) u118 118),Z2757,Z2757⟩,⟨Z3633,(R Z7573 u108 108),Z3633,Z3633⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3692,(R (R Z7617 u104 104) u122 122),(R u65 Z19 65)⟩,⟨(R u79 Z750 79),Z5054,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R (R (R Z1870 u104 104) u108 108) u116 116),(R Z5804 u38 38),(R (R (R Z1870 u104 104) u108 108) u116 116),(R (R (R Z1870 u104 104) u108 108) u116 116)⟩,⟨(R u127 Z2852 127),(R Z6816 u118 118),(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u1 Z195 1),Z3858,(R (R Z7711 u30 30) u122 122),(R u1 Z195 1)⟩,⟨Z1063,(R (R Z5206 u84 84) u86 86),Z1063,Z1063⟩,⟨(R u106 Z2110 106),(R Z6112 u74 74),(R u106 Z2110 106),(R u106 Z2110 106)⟩,⟨(R (R Z3119 u116 116) u122 122),Z6972,(R (R Z3119 u116 116) u122 122),(R (R Z3119 u116 116) u122 122)⟩⟩,⟨⟨(R Z378 u24 24),(R (R Z4774 u36 36) u84 84),(R Z378 u24 24),(R Z378 u24 24)⟩,⟨Z1369,(R (R Z5368 u86 86) u96 96),Z1369,Z1369⟩,⟨Z2358,(R Z6467 u104 104),Z2358,Z2358⟩,⟨(R u63 Z3269 63),(R (R (R Z7123 u30 30) u74 74) u108 108),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨Z591,(R Z4938 u86 86),Z591,Z591⟩,⟨(R (R Z1550 u86 86) u96 96),(R (R Z5663 u36 36) u38 38),(R (R Z1550 u86 86) u96 96),(R (R Z1550 u86 86) u96 96)⟩,⟨(R u49 Z2542 49),(R Z6639 u104 104),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3467,(R Z7416 u104 104),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3732,(R (R Z7642 u30 30) u122 122),(R u65 Z62 65)⟩,⟨(R u15 Z768 15),(R Z5080 u86 86),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z1919,Z5833,Z1919,Z1919⟩,⟨(R u49 Z2926 49),(R (R Z6834 u30 30) u108 108),(R u49 Z2926 49),(R u49 Z2926 49)⟩⟩,⟨⟨(R u65 Z239 65),Z3885,(R (R (R Z7732 u30 30) u118 118) u122 122),(R u65 Z239 65)⟩,⟨(R u88 Z1156 88),(R Z5256 u84 84),(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨Z2193,(R (R Z6160 u74 74) u116 116),Z2193,Z2193⟩,⟨(R u127 Z3153 127),(R (R Z6991 u30 30) u122 122),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u1 Z426 1),(R (R Z4849 u36 36) u96 96),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1397,(R (R Z5388 u38 38) u86 86),Z1397,Z1397⟩,⟨(R u106 Z2386 106),(R Z6512 u30 30),(R u106 Z2386 106),(R u106 Z2386 106)⟩,⟨Z3320,(R (R (R Z7171 u74 74) u116 116) u122 122),Z3320,Z3320⟩⟩,⟨⟨(R u79 Z646 79),Z4975,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5721 u38 38) u96 96),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2635 113),(R (R Z6679 u108 108) u116 116),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3536,(R (R Z7439 u30 30) u108 108),Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3763,(R Z7664 u116 116),(R u65 Z117 65)⟩,⟨(R (R u82 (R Z915 u81 81) 82) u86 86),(R (R Z5138 u36 36) u96 96),(R (R u82 (R Z915 u81 81) 82) u86 86),(R (R u82 (R Z915 u81 81) 82) u86 86)⟩,⟨Z1981,(R Z5942 u116 116),Z1981,Z1981⟩,⟨(R Z2988 u42 42),(R (R Z6876 u108 108) u118 118),(R Z2988 u42 42),(R Z2988 u42 42)⟩⟩,⟨⟨Z286,(R (R Z4517 u38 38) u96 96),(R (R Z7768 u118 118) u122 122),Z286⟩,⟨Z1238,(R (R Z5276 u36 36) u84 84),Z1238,Z1238⟩,⟨Z2249,Z6280,Z2249,Z2249⟩,⟨Z3219,(R Z7032 u118 118),Z3219,Z3219⟩⟩,⟨⟨(R Z485 u42 42),(R Z4875 u38 38),(R Z485 u42 42),(R Z485 u42 42)⟩,⟨Z1413,(R Z5471 u36 36),Z1413,Z1413⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z6551 u108 108),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3373,Z7333,Z3373,Z3373⟩⟩,⟨⟨(R Z694 u30 30),(R Z5007 u96 96),(R Z694 u30 30),(R Z694 u30 30)⟩,⟨(R u106 Z1755 106),(R (R Z5757 u36 36) u38 38),(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨(R u49 Z2701 49),Z6719,(R u49 Z2701 49),(R u49 Z2701 49)⟩,⟨Z3593,(R Z7466 u118 118),Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R Z165 u36 36),Z3816,(R Z7689 u30 30),(R Z165 u36 36)⟩,⟨(R (R Z967 u81 81) u84 84),(R Z5162 u38 38),(R (R Z967 u81 81) u84 84),(R (R Z967 u81 81) u84 84)⟩,⟨Z2038,(R Z6028 u122 122),Z2038,Z2038⟩,⟨(R u127 Z3057 127),Z6923,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u79 Z331 79),Z4738,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨(R Z1287 u81 81),(R Z5311 u84 84),(R Z1287 u81 81),(R Z1287 u81 81)⟩,⟨Z2321,(R Z6408 u30 30),Z2321,Z2321⟩,⟨(R u127 Z3252 127),(R (R Z7106 u74 74) u122 122),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u79 Z555 79),Z4919,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1479,(R Z5604 u96 96),Z1479,Z1479⟩,⟨(R u49 Z2511 49),(R Z6592 u116 116),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3420,(R (R Z7352 u30 30) u122 122),Z3420,Z3420⟩⟩,⟨⟨(R u15 Z726 15),(R Z5026 u38 38),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1800,(R Z5780 u36 36),Z1800,Z1800⟩,⟨(R Z2774 u38 38),(R Z6768 u30 30),(R Z2774 u38 38),(R Z2774 u38 38)⟩,⟨Z3641,(R Z7578 u30 30),Z3641,Z3641⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3701,(R (R Z7626 u108 108) u122 122),(R u65 Z24 65)⟩,⟨(R u79 Z755 79),(R (R Z5062 u84 84) u96 96),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R Z1894 u38 38),(R Z5809 u38 38),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨Z2865,Z6820,Z2865,Z2865⟩⟩,⟨⟨(R u1 Z206 1),Z3863,(R (R (R Z7717 u30 30) u104 104) u122 122),(R u1 Z206 1)⟩,⟨(R (R Z1072 u81 81) u86 86),(R Z5222 u84 84),(R (R Z1072 u81 81) u86 86),(R (R Z1072 u81 81) u86 86)⟩,⟨(R u106 Z2116 106),(R (R Z6126 u30 30) u74 74),(R u106 Z2116 106),(R u106 Z2116 106)⟩,⟨(R (R (R Z3123 u108 108) u116 116) u122 122),(R Z6977 u108 108),(R (R (R Z3123 u108 108) u116 116) u122 122),(R (R (R Z3123 u108 108) u116 116) u122 122)⟩⟩,⟨⟨(R u88 Z391 88),(R (R Z4789 u36 36) u86 86),(R u88 Z391 88),(R u88 Z391 88)⟩,⟨Z1376,(R (R (R Z5373 u36 36) u38 38) u86 86),Z1376,Z1376⟩,⟨(R (R Z2374 u38 38) u42 42),(R Z6474 u108 108),(R (R Z2374 u38 38) u42 42),(R (R Z2374 u38 38) u42 42)⟩,⟨(R u63 Z3273 63),(R (R (R Z7127 u30 30) u74 74) u122 122),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R (R Z613 u74 74) u108 108),(R Z4946 u86 86),(R (R Z613 u74 74) u108 108),(R (R Z613 u74 74) u108 108)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5669 u36 36),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u49 Z2547 49),(R (R Z6645 u104 104) u118 118),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3505,Z7424,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3739,Z7646,(R u65 Z68 65)⟩,⟨(R u79 Z789 79),(R Z5085 u86 86),(R u79 Z789 79),(R u79 Z789 79)⟩,⟨Z1955,Z5854,Z1955,Z1955⟩,⟨(R u113 Z2952 113),(R (R Z6838 u30 30) u122 122),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨Z255,(R Z4087 u38 38),(R Z7746 u118 118),Z255⟩,⟨(R u88 Z1162 88),(R (R Z5262 u84 84) u96 96),(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨Z2211,(R (R Z6167 u74 74) u122 122),Z2211,Z2211⟩,⟨(R u127 Z3164 127),(R Z6999 u118 118),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u65 Z450 65),(R (R Z4859 u36 36) u38 38),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1401,(R Z5404 u86 86),Z1401,Z1401⟩,⟨(R u106 Z2391 106),(R (R Z6521 u30 30) u116 116),(R u106 Z2391 106),(R u106 Z2391 106)⟩,⟨Z3324,Z7297,Z3324,Z3324⟩⟩,⟨⟨(R u79 Z657 79),(R Z4982 u38 38),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5730 u96 96),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2656,(R (R Z6687 u108 108) u122 122),Z2656,Z2656⟩,⟨Z3555,Z7444,Z3555,Z3555⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3771,(R (R Z7671 u104 104) u118 118),(R u65 Z128 65)⟩,⟨Z926,(R (R Z5148 u36 36) u38 38),Z926,Z926⟩,⟨Z1990,(R Z5985 u30 30),Z1990,Z1990⟩,⟨Z3018,(R (R Z6883 u118 118) u122 122),Z3018,Z3018⟩⟩,⟨⟨(R Z296 u86 86),(R Z4573 u36 36),(R (R (R Z7826 u104 104) u108 108) u122 122),(R Z296 u86 86)⟩,⟨Z1262,(R (R Z5283 u38 38) u84 84),Z1262,Z1262⟩,⟨(R (R Z2264 u36 36) u42 42),(R Z6292 u122 122),(R (R Z2264 u36 36) u42 42),(R (R Z2264 u36 36) u42 42)⟩,⟨(R (R Z3228 u118 118) u122 122),(R (R Z7057 u30 30) u74 74),(R (R Z3228 u118 118) u122 122),(R (R Z3228 u118 118) u122 122)⟩⟩,⟨⟨(R u15 Z518 15),Z4891,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1430,(R (R Z5533 u38 38) u96 96),Z1430,Z1430⟩,⟨Z2467,(R Z6559 u116 116),Z2467,Z2467⟩,⟨Z3380,(R Z7338 u108 108),Z3380,Z3380⟩⟩,⟨⟨Z705,(R Z5011 u96 96),Z705,Z705⟩,⟨Z1761,(R Z5762 u36 36),Z1761,Z1761⟩,⟨(R u49 Z2713 49),Z6723,(R u49 Z2713 49),(R u49 Z2713 49)⟩,⟨Z3614,(R (R Z7473 u104 104) u122 122),Z3614,Z3614⟩⟩⟩,⟨⟨⟨Z174,Z3826,(R (R Z7694 u30 30) u116 116),Z174⟩,⟨Z990,Z5192,Z990,Z990⟩,⟨(R (R Z2051 u36 36) u38 38),(R Z6059 u30 30),(R (R Z2051 u36 36) u38 38),(R (R Z2051 u36 36) u38 38)⟩,⟨Z3068,(R Z6930 u118 118),Z3068,Z3068⟩⟩,⟨⟨(R u79 Z341 79),Z4747,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1298,(R Z5327 u86 86),Z1298,Z1298⟩,⟨Z2329,(R Z6424 u104 104),Z2329,Z2329⟩,⟨(R u127 Z3256 127),(R Z7110 u74 74),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨Z565,(R Z4924 u84 84),Z565,Z565⟩,⟨Z1492,(R Z5609 u36 36),Z1492,Z1492⟩,⟨(R u49 Z2519 49),(R Z6600 u122 122),(R u49 Z2519 49),(R u49 Z2519 49)⟩,⟨Z3437,(R Z7368 u118 118),Z3437,Z3437⟩⟩,⟨⟨(R u15 Z731 15),Z5034,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1810,(R Z5784 u36 36),Z1810,Z1810⟩,⟨(R u63 Z2811 63),Z6781,(R u63 Z2811 63),(R u63 Z2811 63)⟩,⟨Z3647,(R Z7582 u30 30),Z3647,Z3647⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3680,(R (R Z7587 u30 30) u122 122),(R u1 Z6 1)⟩,⟨(R u79 Z743 79),Z5046,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1817,(R Z5790 u38 38),Z1817,Z1817⟩,⟨Z2829,(R Z6786 u104 104),Z2829,Z2829⟩⟩,⟨⟨Z185,Z3832,(R Z7701 u30 30),Z185⟩,⟨Z1023,(R (R (R Z5197 u84 84) u86 86) u96 96),Z1023,Z1023⟩,⟨Z2095,(R Z6076 u104 104),Z2095,Z2095⟩,⟨Z3086,(R Z6943 u116 116),Z3086,Z3086⟩⟩,⟨⟨Z354,(R Z4757 u96 96),Z354,Z354⟩,⟨(R u82 Z1325 82),(R (R Z5342 u36 36) u86 86),(R u82 Z1325 82),(R u82 Z1325 82)⟩,⟨Z2343,(R Z6446 u122 122),Z2343,Z2343⟩,⟨(R u127 Z3261 127),(R (R Z7115 u74 74) u116 116),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨Z580,(R Z4929 u84 84),Z580,Z580⟩,⟨Z1499,(R Z5621 u38 38),Z1499,Z1499⟩,⟨(R u113 Z2528 113),(R Z6623 u118 118),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3456,(R (R Z7389 u108 108) u116 116),Z3456,Z3456⟩⟩⟩,⟨⟨⟨Z35,Z3719,(R Z7634 u30 30),Z35⟩,⟨(R u15 Z761 15),(R Z5071 u84 84),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z1901,(R Z5814 u38 38),Z1901,Z1901⟩,⟨(R Z2884 u24 24),(R Z6827 u118 118),(R Z2884 u24 24),(R Z2884 u24 24)⟩⟩,⟨⟨(R u65 Z225 65),Z3874,(R (R (R Z7725 u30 30) u108 108) u118 118),(R u65 Z225 65)⟩,⟨(R (R (R Z1098 u18 18) u24 24) u30 30),(R (R Z5236 u84 84) u96 96),(R (R (R Z1098 u18 18) u24 24) u30 30),(R (R (R Z1098 u18 18) u24 24) u30 30)⟩,⟨(R (R u106 (R Z2184 u74 74) 106) u108 108),(R Z6140 u74 74),(R (R u106 (R Z2184 u74 74) 106) u108 108),(R (R u106 (R Z2184 u74 74) 106) u108 108)⟩,⟨(R u63 Z3128 63),(R Z6983 u30 30),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u1 Z408 1),(R Z4797 u86 86),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1389,(R (R Z5379 u36 36) u86 86),Z1389,Z1389⟩,⟨(R u106 Z2379 106),(R Z6487 u118 118),(R u106 Z2379 106),(R u106 Z2379 106)⟩,⟨(R u127 Z3295 127),(R (R Z7149 u74 74) u116 116),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨Z618,(R Z4957 u38 38),Z618,Z618⟩,⟨(R (R Z1627 u24 24) u30 30),(R (R Z5709 u36 36) u96 96),(R (R Z1627 u24 24) u30 30),(R (R Z1627 u24 24) u30 30)⟩,⟨(R u49 Z2596 49),(R Z6655 u108 108),(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3519,(R Z7431 u116 116),Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3747,Z7652,(R u1 Z92 1)⟩,⟨(R u49 (R u1 Z830 1) 49),(R Z5105 u36 36),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R Z1972 u104 104),Z5864,(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨Z2966,(R Z6854 u118 118),Z2966,Z2966⟩⟩,⟨⟨(R Z271 u38 38),(R (R Z4191 u84 84) u86 86),(R (R Z7753 u104 104) u122 122),(R Z271 u38 38)⟩,⟨(R (R u88 (R (R Z1229 u84 84) u86 86) 88) u96 96),(R (R Z5267 u84 84) u96 96),(R (R u88 (R (R Z1229 u84 84) u86 86) 88) u96 96),(R (R u88 (R (R Z1229 u84 84) u86 86) 88) u96 96)⟩,⟨Z2230,Z6248,Z2230,Z2230⟩,⟨Z3188,(R Z7013 u116 116),Z3188,Z3188⟩⟩,⟨⟨Z470,(R Z4866 u36 36),Z470,Z470⟩,⟨Z1406,(R Z5412 u86 86),Z1406,Z1406⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6535,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3341,(R Z7305 u118 118),Z3341,Z3341⟩⟩,⟨⟨Z671,(R Z4991 u96 96),Z671,Z671⟩,⟨(R (R Z1736 u36 36) u42 42),(R Z5748 u96 96),(R (R Z1736 u36 36) u42 42),(R (R Z1736 u36 36) u42 42)⟩,⟨(R Z2668 u36 36),(R Z6700 u122 122),(R Z2668 u36 36),(R Z2668 u36 36)⟩,⟨Z3572,(R Z7452 u122 122),Z3572,Z3572⟩⟩⟩,⟨⟨⟨Z146,Z3797,(R (R Z7679 u108 108) u116 116),Z146⟩,⟨Z943,(R Z5154 u36 36),Z943,Z943⟩,⟨Z2015,(R Z6001 u104 104),Z2015,Z2015⟩,⟨(R u63 Z3031 63),(R (R Z6896 u74 74) u108 108),(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨(R u15 Z305 15),(R Z4609 u38 38),(R (R (R Z7846 u108 108) u116 116) u118 118),(R u15 Z305 15)⟩,⟨Z1273,(R Z5300 u84 84),Z1273,Z1273⟩,⟨Z2300,(R Z6323 u104 104),Z2300,Z2300⟩,⟨(R u63 Z3241 63),(R (R Z7071 u30 30) u74 74),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u15 Z531 15),(R Z4904 u84 84),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R (R Z1445 u84 84) u96 96),(R Z5543 u36 36),(R (R Z1445 u84 84) u96 96),(R (R Z1445 u84 84) u96 96)⟩,⟨Z2479,(R Z6567 u122 122),Z2479,Z2479⟩,⟨Z3397,(R Z7344 u30 30),Z3397,Z3397⟩⟩,⟨⟨Z717,(R Z5018 u36 36),Z717,Z717⟩,⟨(R Z1787 u36 36),(R Z5767 u36 36),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u113 Z2744 113),(R Z6736 u74 74),(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3619,Z7569,Z3619,Z3619⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3689,(R Z7611 u122 122),(R u1 Z12 1)⟩,⟨(R u79 Z747 79),Z5051,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R (R Z1867 u104 104) u116 116),(R Z5794 u38 38),(R (R Z1867 u104 104) u116 116),(R (R Z1867 u104 104) u116 116)⟩,⟨(R u127 Z2841 127),Z6806,(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R Z192 u84 84),Z3847,(R (R Z7705 u30 30) u104 104),(R Z192 u84 84)⟩,⟨Z1046,(R (R Z5202 u84 84) u86 86),Z1046,Z1046⟩,⟨(R Z2105 u42 42),(R Z6095 u118 118),(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨Z3094,(R Z6968 u116 116),Z3094,Z3094⟩⟩,⟨⟨Z366,(R (R Z4768 u84 84) u86 86),Z366,Z366⟩,⟨Z1356,(R Z5360 u86 86),Z1356,Z1356⟩,⟨Z2348,Z6460,Z2348,Z2348⟩,⟨(R u63 Z3266 63),(R (R Z7119 u30 30) u74 74),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨Z588,(R Z4934 u84 84),Z588,Z588⟩,⟨Z1545,Z5640,Z1545,Z1545⟩,⟨(R u113 Z2537 113),(R Z6632 u104 104),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3463,(R Z7412 u30 30),Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3726,(R Z7639 u30 30),(R u1 Z40 1)⟩,⟨(R u15 Z765 15),(R (R Z5077 u86 86) u96 96),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z1912,Z5825,Z1912,Z1912⟩,⟨(R u49 Z2917 49),(R Z6831 u30 30),(R u49 Z2917 49),(R u49 Z2917 49)⟩⟩,⟨⟨(R u65 Z233 65),Z3880,(R (R Z7729 u30 30) u122 122),(R u65 Z233 65)⟩,⟨Z1148,(R Z5245 u84 84),Z1148,Z1148⟩,⟨(R (R (R u106 (R Z2188 u74 74) 106) u108 108) u122 122),(R (R Z6152 u74 74) u108 108),(R (R (R u106 (R Z2188 u74 74) 106) u108 108) u122 122),(R (R (R u106 (R Z2188 u74 74) 106) u108 108) u122 122)⟩,⟨(R u63 Z3140 63),(R Z6988 u30 30),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u1 Z420 1),(R Z4829 u38 38),(R u1 Z420 1),(R u1 Z420 1)⟩,⟨Z1394,(R (R Z5384 u38 38) u86 86),Z1394,Z1394⟩,⟨Z2383,(R Z6504 u30 30),Z2383,Z2383⟩,⟨Z3317,(R (R (R Z7165 u74 74) u108 108) u118 118),Z3317,Z3317⟩⟩,⟨⟨(R u15 Z634 15),(R Z4969 u36 36),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5717 u38 38) u96 96),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2632 113),(R Z6668 u118 118),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3530,(R Z7435 u30 30),Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3760,(R Z7659 u122 122),(R u1 Z104 1)⟩,⟨(R (R (R u82 (R Z912 u81 81) 82) u84 84) u86 86),Z5125,(R (R (R u82 (R Z912 u81 81) 82) u84 84) u86 86),(R (R (R u82 (R Z912 u81 81) 82) u84 84) u86 86)⟩,⟨(R (R Z1976 u104 104) u118 118),Z5870,(R (R Z1976 u104 104) u118 118),(R (R Z1976 u104 104) u118 118)⟩,⟨Z2980,(R (R Z6867 u104 104) u118 118),Z2980,Z2980⟩⟩,⟨⟨Z277,(R (R Z4217 u38 38) u84 84),(R Z7764 u118 118),Z277⟩,⟨(R (R u88 (R (R Z1234 u84 84) u86 86) 88) u96 96),(R (R Z5273 u36 36) u84 84),(R (R u88 (R (R Z1234 u84 84) u86 86) 88) u96 96),(R (R u88 (R (R Z1234 u84 84) u86 86) 88) u96 96)⟩,⟨(R Z2240 u108 108),(R Z6268 u104 104),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R Z3201 u30 30),(R (R Z7021 u104 104) u122 122),(R Z3201 u30 30),(R Z3201 u30 30)⟩⟩,⟨⟨(R Z482 u42 42),(R Z4872 u38 38),(R Z482 u42 42),(R Z482 u42 42)⟩,⟨Z1410,(R (R Z5455 u38 38) u96 96),Z1410,Z1410⟩,⟨(R u127 (R u79 Z2437 79) 127),(R Z6544 u104 104),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨Z3357,(R Z7325 u104 104),Z3357,Z3357⟩⟩,⟨⟨Z689,(R (R Z5003 u38 38) u96 96),Z689,Z689⟩,⟨Z1751,(R (R Z5753 u36 36) u38 38),Z1751,Z1751⟩,⟨(R Z2672 u36 36),(R Z6713 u74 74),(R Z2672 u36 36),(R Z2672 u36 36)⟩,⟨Z3579,(R Z7461 u104 104),Z3579,Z3579⟩⟩⟩,⟨⟨⟨Z162,Z3811,(R (R Z7686 u116 116) u122 122),Z162⟩,⟨(R (R Z964 u81 81) u84 84),(R Z5159 u38 38),(R (R Z964 u81 81) u84 84),(R (R Z964 u81 81) u84 84)⟩,⟨(R Z2027 u104 104),(R Z6020 u116 116),(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R u127 Z3050 127),Z6920,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u15 Z318 15),(R Z4620 u38 38),(R u15 Z318 15),(R u15 Z318 15)⟩,⟨(R Z1283 u81 81),(R Z5307 u84 84),(R Z1283 u81 81),(R Z1283 u81 81)⟩,⟨Z2317,(R Z6343 u118 118),Z2317,Z2317⟩,⟨(R u127 Z3249 127),(R (R Z7081 u74 74) u122 122),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u79 Z545 79),(R Z4912 u38 38),(R u79 Z545 79),(R u79 Z545 79)⟩,⟨(R Z1470 u30 30),(R (R Z5598 u36 36) u96 96),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R Z2504 u104 104),(R Z6584 u108 108),(R Z2504 u104 104),(R Z2504 u104 104)⟩,⟨Z3415,(R Z7349 u30 30),Z3415,Z3415⟩⟩,⟨⟨Z721,(R Z5023 u38 38),Z721,Z721⟩,⟨Z1797,(R Z5777 u36 36),Z1797,Z1797⟩,⟨Z2762,(R (R Z6747 u74 74) u122 122),Z2762,Z2762⟩,⟨Z3635,(R Z7575 u116 116),Z3635,Z3635⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3694,(R Z7621 u118 118),(R u65 Z20 65)⟩,⟨(R u79 Z751 79),Z5056,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1871,(R Z5805 u38 38),Z1871,Z1871⟩,⟨Z2855,(R Z6817 u122 122),Z2855,Z2855⟩⟩,⟨⟨(R u1 Z199 1),Z3860,(R (R (R Z7713 u30 30) u104 104) u108 108),(R u1 Z199 1)⟩,⟨Z1064,(R (R Z5207 u84 84) u86 86),Z1064,Z1064⟩,⟨(R u106 Z2112 106),(R Z6120 u74 74),(R u106 Z2112 106),(R u106 Z2112 106)⟩,⟨(R (R Z3120 u108 108) u122 122),Z6973,(R (R Z3120 u108 108) u122 122),(R (R Z3120 u108 108) u122 122)⟩⟩,⟨⟨(R u88 Z382 88),(R (R Z4775 u38 38) u84 84),(R u88 Z382 88),(R u88 Z382 88)⟩,⟨Z1370,(R (R Z5370 u86 86) u96 96),Z1370,Z1370⟩,⟨Z2364,(R Z6468 u104 104),Z2364,Z2364⟩,⟨(R u63 Z3270 63),(R (R Z7124 u30 30) u74 74),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨Z599,(R (R Z4941 u86 86) u96 96),Z599,Z599⟩,⟨(R (R Z1552 u86 86) u96 96),(R Z5664 u36 36),(R (R Z1552 u86 86) u96 96),(R (R Z1552 u86 86) u96 96)⟩,⟨(R u49 Z2543 49),(R Z6640 u104 104),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3498,(R Z7420 u116 116),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z64 65) 82),Z3733,Z7643,(R u82 (R u65 Z64 65) 82)⟩,⟨(R u79 Z785 79),(R Z5082 u86 86),(R u79 Z785 79),(R u79 Z785 79)⟩,⟨Z1920,Z5835,Z1920,Z1920⟩,⟨(R u49 Z2929 49),(R Z6835 u30 30),(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨Z244,Z3886,(R Z7734 u104 104),Z244⟩,⟨(R u88 Z1158 88),(R (R (R Z5258 u36 36) u84 84) u96 96),(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨Z2197,(R (R Z6163 u74 74) u118 118),Z2197,Z2197⟩,⟨(R u127 Z3154 127),Z6992,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z4850 u38 38) u96 96),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1398,(R Z5393 u86 86),Z1398,Z1398⟩,⟨(R u106 Z2387 106),(R (R Z6515 u30 30) u108 108),(R u106 Z2387 106),(R u106 Z2387 106)⟩,⟨Z3321,(R (R (R Z7172 u74 74) u118 118) u122 122),Z3321,Z3321⟩⟩,⟨⟨(R u79 Z647 79),Z4978,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5722 u38 38) u96 96),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2636 113),(R (R Z6680 u108 108) u116 116),(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3538,(R (R Z7441 u30 30) u116 116),Z3538,Z3538⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3764,(R Z7665 u118 118),(R u65 Z118 65)⟩,⟨Z917,(R (R Z5139 u38 38) u96 96),Z917,Z917⟩,⟨Z1983,(R Z5960 u74 74),Z1983,Z1983⟩,⟨(R Z2989 u42 42),(R Z6878 u116 116),(R Z2989 u42 42),(R Z2989 u42 42)⟩⟩,⟨⟨Z288,(R (R Z4519 u38 38) u96 96),(R Z7775 u122 122),Z288⟩,⟨Z1248,(R (R Z5277 u38 38) u84 84),Z1248,Z1248⟩,⟨Z2252,(R Z6283 u116 116),Z2252,Z2252⟩,⟨(R (R Z3224 u118 118) u122 122),(R (R Z7034 u116 116) u118 118),(R (R Z3224 u118 118) u122 122),(R (R Z3224 u118 118) u122 122)⟩⟩,⟨⟨Z512,Z4877,Z512,Z512⟩,⟨Z1414,(R Z5472 u36 36),Z1414,Z1414⟩,⟨Z2454,(R Z6552 u108 108),Z2454,Z2454⟩,⟨Z3375,Z7334,Z3375,Z3375⟩⟩,⟨⟨(R Z695 u30 30),(R Z5008 u96 96),(R Z695 u30 30),(R Z695 u30 30)⟩,⟨(R u106 Z1756 106),(R (R Z5758 u36 36) u38 38),(R u106 Z1756 106),(R u106 Z1756 106)⟩,⟨(R u49 Z2705 49),(R Z6720 u30 30),(R u49 Z2705 49),(R u49 Z2705 49)⟩,⟨Z3595,(R Z7467 u122 122),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R Z166 u36 36),Z3817,(R (R Z7690 u30 30) u104 104),(R Z166 u36 36)⟩,⟨Z978,(R Z5163 u38 38),Z978,Z978⟩,⟨Z2039,(R Z6032 u74 74),Z2039,Z2039⟩,⟨(R u127 Z3061 127),Z6924,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u79 Z334 79),(R Z4740 u96 96),(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1288,(R Z5312 u84 84),Z1288,Z1288⟩,⟨Z2326,Z6412,Z2326,Z2326⟩,⟨(R u127 Z3253 127),(R (R Z7107 u30 30) u74 74),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u79 Z556 79),Z4920,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1480,(R Z5605 u96 96),Z1480,Z1480⟩,⟨(R u49 Z2514 49),(R Z6595 u118 118),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3432,(R Z7355 u104 104),Z3432,Z3432⟩⟩,⟨⟨(R u15 Z727 15),(R Z5027 u38 38),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1801,(R Z5781 u36 36),Z1801,Z1801⟩,⟨(R Z2776 u38 38),(R Z6772 u104 104),(R Z2776 u38 38),(R Z2776 u38 38)⟩,⟨Z3642,(R Z7579 u30 30),Z3642,Z3642⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3703,(R (R Z7630 u116 116) u118 118),(R u65 Z25 65)⟩,⟨(R u79 Z757 79),(R (R Z5063 u36 36) u84 84),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R Z1896 u38 38),(R Z5810 u38 38),(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨Z2870,Z6821,Z2870,Z2870⟩⟩,⟨⟨(R u1 Z207 1),Z3864,(R (R Z7718 u30 30) u108 108),(R u1 Z207 1)⟩,⟨(R (R Z1074 u81 81) u86 86),(R (R Z5224 u84 84) u96 96),(R (R Z1074 u81 81) u86 86),(R (R Z1074 u81 81) u86 86)⟩,⟨Z2122,(R (R Z6127 u30 30) u74 74),Z2122,Z2122⟩,⟨Z3124,(R Z6979 u116 116),Z3124,Z3124⟩⟩,⟨⟨(R u88 Z393 88),(R (R Z4790 u38 38) u86 86),(R u88 Z393 88),(R u88 Z393 88)⟩,⟨Z1381,(R (R Z5374 u36 36) u86 86),Z1381,Z1381⟩,⟨(R u106 Z2375 106),(R Z6475 u108 108),(R u106 Z2375 106),(R u106 Z2375 106)⟩,⟨(R u63 Z3274 63),(R (R Z7130 u74 74) u104 104),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R (R Z614 u74 74) u108 108),(R Z4948 u86 86),(R (R Z614 u74 74) u108 108),(R (R Z614 u74 74) u108 108)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5670 u36 36),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u49 Z2549 49),(R (R Z6647 u104 104) u118 118),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3506,Z7425,Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z71 65) 82),Z3741,(R Z7647 u108 108),(R u82 (R u65 Z71 65) 82)⟩,⟨(R u79 Z791 79),(R Z5086 u86 86),(R u79 Z791 79),(R u79 Z791 79)⟩,⟨Z1957,Z5855,Z1957,Z1957⟩,⟨(R u113 Z2953 113),(R Z6841 u104 104),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨Z258,Z4108,(R Z7748 u104 104),Z258⟩,⟨(R u88 Z1165 88),(R (R Z5263 u84 84) u96 96),(R u88 Z1165 88),(R u88 Z1165 88)⟩,⟨Z2212,(R (R Z6168 u74 74) u122 122),Z2212,Z2212⟩,⟨(R u127 Z3166 127),(R Z7006 u116 116),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u65 Z452 65),(R Z4860 u36 36),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1402,(R Z5405 u86 86),Z1402,Z1402⟩,⟨(R u106 Z2392 106),(R (R Z6525 u30 30) u118 118),(R u106 Z2392 106),(R u106 Z2392 106)⟩,⟨Z3325,Z7298,Z3325,Z3325⟩⟩,⟨⟨(R u79 Z658 79),Z4983,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1712,(R Z5738 u96 96),Z1712,Z1712⟩,⟨Z2658,(R (R Z6688 u108 108) u122 122),Z2658,Z2658⟩,⟨Z3557,Z7445,Z3557,Z3557⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3773,(R (R Z7672 u104 104) u122 122),(R u65 Z129 65)⟩,⟨Z937,(R Z5149 u36 36),Z937,Z937⟩,⟨Z1999,(R Z5987 u30 30),Z1999,Z1999⟩,⟨(R u63 Z3019 63),(R Z6889 u74 74),(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨(R Z297 u86 86),(R Z4575 u36 36),(R (R Z7829 u104 104) u122 122),(R Z297 u86 86)⟩,⟨Z1264,(R (R Z5284 u38 38) u84 84),Z1264,Z1264⟩,⟨(R (R Z2266 u36 36) u42 42),Z6301,(R (R Z2266 u36 36) u42 42),(R (R Z2266 u36 36) u42 42)⟩,⟨(R (R Z3229 u118 118) u122 122),(R (R Z7061 u74 74) u104 104),(R (R Z3229 u118 118) u122 122),(R (R Z3229 u118 118) u122 122)⟩⟩,⟨⟨(R u15 Z519 15),Z4892,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1436,(R Z5534 u96 96),Z1436,Z1436⟩,⟨Z2468,(R Z6560 u116 116),Z2468,Z2468⟩,⟨Z3392,(R Z7340 u116 116),Z3392,Z3392⟩⟩,⟨⟨Z706,(R (R Z5012 u36 36) u38 38),Z706,Z706⟩,⟨Z1765,(R Z5763 u36 36),Z1765,Z1765⟩,⟨(R u49 Z2719 49),(R Z6724 u104 104),(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3615,(R (R Z7480 u108 108) u116 116),Z3615,Z3615⟩⟩⟩,⟨⟨⟨Z176,Z3828,(R (R Z7695 u30 30) u118 118),Z176⟩,⟨(R (R Z991 u18 18) u24 24),(R (R Z5193 u84 84) u86 86),(R (R Z991 u18 18) u24 24),(R (R Z991 u18 18) u24 24)⟩,⟨(R (R Z2052 u36 36) u38 38),(R Z6060 u30 30),(R (R Z2052 u36 36) u38 38),(R (R Z2052 u36 36) u38 38)⟩,⟨Z3071,Z6934,Z3071,Z3071⟩⟩,⟨⟨(R u79 Z343 79),Z4748,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1304,(R (R Z5329 u86 86) u96 96),Z1304,Z1304⟩,⟨Z2330,Z6436,Z2330,Z2330⟩,⟨(R u127 Z3257 127),(R (R Z7111 u74 74) u104 104),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z567,(R Z4925 u84 84),Z567,Z567⟩,⟨Z1494,(R Z5613 u36 36),Z1494,Z1494⟩,⟨(R u49 Z2524 49),(R Z6603 u104 104),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3445,(R Z7374 u116 116),Z3445,Z3445⟩⟩,⟨⟨(R u15 Z732 15),Z5035,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1812,(R Z5785 u36 36),Z1812,Z1812⟩,⟨(R u63 Z2814 63),(R Z6782 u30 30),(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3661,(R (R Z7583 u30 30) u108 108),Z3661,Z3661⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33497 ok33497)
