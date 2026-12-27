import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H4_R1_H1_R1_H4_R1_H1_R1_H1_R1_H1_R1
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
private def s30739 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3178857) (lf 846770192461004842) (lf 57349)) (node (lf 1826967) (lf 819738699897421848) (lf 1826967) (lf 1826967)) (node (lf 13893197967) (lf 122606686879752) (lf 13893197967) (lf 13893197967)) (node (lf 16846315699) (lf 1062964968028889170) (lf 16846315699) (lf 16846315699))) (node (node (lf 2885902347) (lf 927848735823216664) (lf 1062977062656868408) (lf 2885902347)) (node (lf 61026049810471) (lf 8265069172313467502620) (lf 61026049810471) (lf 61026049810471)) (node (lf 1117015867454570648) (lf 1062926485121916940) (lf 1117015867454570648) (lf 1117015867454570648)) (node (lf 14020088513050138345532) (lf 103358120001544) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 12013723795) (lf 927848737299611694) (lf 12013723795) (lf 12013723795)) (node (lf 1405189058732695606) (lf 16107044948) (lf 1405189058732695606) (lf 1405189058732695606)) (node (lf 1876163) (lf 127558314950692) (lf 1876163) (lf 1876163)) (node (lf 3293449) (lf 7231925394598193938444) (lf 3293449) (lf 3293449))) (node (node (lf 1269787) (lf 1135039060579942512) (lf 1269787) (lf 1269787)) (node (lf 1613893) (lf 1135012667535720512) (lf 1613893) (lf 1613893)) (node (lf 16040943819) (lf 882808887433527356) (lf 16040943819) (lf 16040943819)) (node (lf 3350935) (lf 8560172037099036901396) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1597575) (lf 3424633) (lf 909820589391822890) (lf 1597575)) (node (lf 10805813393) (lf 1116976278525247512) (lf 10805813393) (lf 10805813393)) (node (lf 47834460741651) (lf 122609640030216) (lf 47834460741651) (lf 47834460741651)) (node (lf 7986667575) (lf 1062977070374420584) (lf 7986667575) (lf 7986667575))) (node (node (lf 1206973497100812292) (lf 927848736091652124) (lf 1062952873400959036) (lf 1206973497100812292)) (node (lf 12953444497) (lf 131953073193006) (lf 12953444497) (lf 12953444497)) (node (lf 999919527894007962) (lf 891794096455729172) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 974943) (lf 1062952873400696840) (lf 974943) (lf 974943))) (node (node (lf 10182981046451145187332) (lf 864793393975787578) (lf 10182981046451145187332) (lf 10182981046451145187332)) (node (lf 9224227824150620029098) (lf 7084369475098456277038) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 7315693637) (lf 945860936248999974) (lf 7315693637) (lf 7315693637)) (node (lf 3375385) (lf 8560172032700990390284) (lf 3375385) (lf 3375385))) (node (node (lf 8043618171440365453450) (lf 117657408552976) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 98531217821735768159698950) (lf 9298239982621621616704) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 16980484325) (lf 118760409915460) (lf 16980484325) (lf 16980484325)) (node (lf 3227975) (lf 118757188665364) (lf 3227975) (lf 3227975)))) (node (node (node (lf 4630683653) (lf 3473791) (lf 882803389674061874) (lf 4630683653)) (node (lf 160531180961796) (lf 100066027552796) (lf 160531180961796) (lf 160531180961796)) (node (lf 8929206034056095482002) (lf 105012755988492) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 1693419988264484920) (lf 891794094777597960) (lf 1693419988264484920) (lf 1693419988264484920))) (node (node (lf 11745239183) (lf 12482797626) (lf 8707809066472044118084) (lf 11745239183)) (node (lf 12550824083) (lf 12482936890) (lf 12550824083) (lf 12550824083)) (node (lf 12839492374438441861148) (lf 1062954525352886292) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 1958079) (lf 1062960569982205960) (lf 1958079) (lf 1958079))) (node (node (lf 5838659591) (lf 13086916680) (lf 5838659591) (lf 5838659591)) (node (lf 12953559197) (lf 864791188845625398) (lf 12953559197) (lf 12953559197)) (node (lf 16577798375) (lf 118760074985514) (lf 16577798375) (lf 16577798375)) (node (lf 3195173) (lf 846758097832935444) (lf 3195173) (lf 3195173))) (node (node (lf 88521223348365) (lf 8265123208911926280208) (lf 88521223348365) (lf 88521223348365)) (node (lf 1663051) (lf 963883575726997582) (lf 1663051) (lf 1663051)) (node (lf 1974385) (lf 118760544919622) (lf 1974385) (lf 1974385)) (node (lf 3277139) (lf 127550328602660) (lf 3277139) (lf 3277139)))) (node (node (node (lf 13356032135) (lf 927848735286345744) (lf 107758314094648) (lf 13356032135)) (node (lf 1900710) (lf 7600896313666168111132) (lf 1900710) (lf 1900710)) (node (lf 135804250415315) (lf 1004411577950584844) (lf 135804250415315) (lf 135804250415315)) (node (lf 16980599019) (lf 945847186716147720) (lf 16980599019) (lf 16980599019))) (node (node (lf 1187983) (lf 14362894422) (lf 1062958370959097926) (lf 1187983)) (node (lf 93694038668630720082395158) (lf 14362001480) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 1585337444088922144) (lf 108858027065380) (lf 1585337444088922144) (lf 1585337444088922144)) (node (lf 17249018097) (lf 8559955859918876213260) (lf 17249018097) (lf 17249018097))) (node (node (lf 18143619751945) (lf 131954482479188) (lf 18143619751945) (lf 18143619751945)) (node (lf 11806492703664705601592) (lf 8855446061760190873654) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 16175145191) (lf 122607492628530) (lf 16175145191) (lf 16175145191)) (node (lf 3457327) (lf 118757188370452) (lf 3457327) (lf 3457327))) (node (node (lf 778267) (lf 105563317338136) (lf 778267) (lf 778267)) (node (lf 1941707) (lf 9298167939321234718810) (lf 1941707) (lf 1941707)) (node (lf 1974509) (lf 122610043666506) (lf 1974509) (lf 1974509)) (node (lf 3244381) (lf 1044946171204288548) (lf 3244381) (lf 3244381))))) (node (node (node (node (lf 155655) (lf 3244397) (lf 118758664765482) (lf 155655)) (node (lf 1318945) (lf 7084387477402337886232) (lf 1318945) (lf 1318945)) (node (lf 1843407) (lf 107756703440904) (lf 1843407) (lf 1843407)) (node (lf 2072819) (lf 14967046236) (lf 2072819) (lf 2072819))) (node (node (lf 10403029131) (lf 981891931351760920) (lf 882808887232200764) (lf 10403029131)) (node (lf 11142328850567594819598) (lf 1134992876326518812) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 1794139) (lf 860278798225293332) (lf 1794139) (lf 1794139)) (node (lf 17249050861) (lf 115454224302088) (lf 17249050861) (lf 17249050861))) (node (node (lf 14161436819) (lf 1008913530592428078) (lf 14161436819) (lf 14161436819)) (node (lf 33539064487979) (lf 131955757547606) (lf 33539064487979) (lf 33539064487979)) (node (lf 1892547) (lf 860280998456541222) (lf 1892547) (lf 1892547)) (node (lf 3244301) (lf 118756651499532) (lf 3244301) (lf 3244301))) (node (node (lf 3959644179) (lf 8264825971336519286800) (lf 3959644179) (lf 3959644179)) (node (lf 11953868501719538221060) (lf 9150512907644345892928) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 15772246187) (lf 118760075132988) (lf 15772246187) (lf 15772246187)) (node (lf 3473729) (lf 972886381095862292) (lf 3473729) (lf 3473729)))) (node (node (node (lf 1335443) (lf 3187075) (lf 118758665060394) (lf 1335443)) (node (lf 12953329817) (lf 8265069170114444247064) (lf 12953329817) (lf 12953329817)) (node (lf 63228026216531) (lf 12818546696) (lf 63228026216531) (lf 63228026216531)) (node (lf 16712130743) (lf 846753699786227720) (lf 16712130743) (lf 16712130743))) (node (node (lf 10537246859) (lf 1008913529384468508) (lf 972886384317087812) (lf 10537246859)) (node (lf 1974417) (lf 105565330604086) (lf 1974417) (lf 1974417)) (node (lf 53332555817045) (lf 945860935041040404) (lf 53332555817045) (lf 53332555817045)) (node (lf 2105591) (lf 118760409694216) (lf 2105591) (lf 2105591))) (node (node (lf 86321931657349) (lf 963872585778118714) (lf 86321931657349) (lf 86321931657349)) (node (lf 1548349) (lf 864786790799114286) (lf 1548349) (lf 1548349)) (node (lf 1908965) (lf 105014501277734) (lf 1908965) (lf 1908965)) (node (lf 3244315) (lf 8560181039900245147660) (lf 3244315) (lf 3244315))) (node (node (lf 33537051025421) (lf 136349106503696) (lf 33537051025421) (lf 33537051025421)) (node (lf 1035945575865442498) (lf 1117005965339246664) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 7584210991) (lf 122608700588100) (lf 7584210991) (lf 7584210991)) (node (lf 3195211) (lf 1062930883168403476) (lf 3195211) (lf 3195211)))) (node (node (node (lf 13221666949) (lf 1335363) (lf 8560181060790966075442) (lf 13221666949)) (node (lf 1315106069256880132) (lf 113260167282716) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 51132995510293) (lf 747674510333100044) (lf 51132995510293) (lf 51132995510293)) (node (lf 16712130777) (lf 1044916484389896200) (lf 16712130777) (lf 16712130777))) (node (node (lf 11745222791) (lf 12885450816) (lf 1044942872669552708) (lf 11745222791)) (node (lf 1548467) (lf 138550948364346) (lf 1548467) (lf 1548467)) (node (lf 778331) (lf 105014769303588) (lf 778331) (lf 778331)) (node (lf 8658067553) (lf 14496268296) (lf 8658067553) (lf 8658067553))) (node (node (lf 12282175639) (lf 131954482479176) (lf 12282175639) (lf 12282175639)) (node (lf 1135012671898730652) (lf 8265006136212335362102) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 16040911015) (lf 1044940128319766570) (lf 16040911015) (lf 16040911015)) (node (lf 3326245) (lf 118757188206612) (lf 3326245) (lf 3326245))) (node (node (lf 6936696433977169445004) (lf 6715317487938654404632) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 12175256455500754599946) (lf 9298122896727891165262) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 1657386792662171752) (lf 108858027245638) (lf 1657386792662171752) (lf 1657386792662171752)) (node (lf 3424597) (lf 1044938474622779428) (lf 3424597) (lf 3424597)))) (node (node (node (lf 13745036271621) (lf 1080971122617221136) (lf 108857825738808) (lf 13745036271621)) (node (lf 10994736881380318601250) (lf 7600923335263932383260) (lf 10994736881380318601250) (lf 10994736881380318601250)) (node (lf 118211661586583) (lf 945832893937762316) (lf 118211661586583) (lf 118211661586583)) (node (lf 16846315707) (lf 891806189405683720) (lf 16846315707) (lf 16846315707))) (node (node (lf 1204243) (lf 15033983072) (lf 1044953874362597450) (lf 1204243)) (node (lf 135801968418983) (lf 16643981384) (lf 135801968418983) (lf 135801968418983)) (node (lf 843877) (lf 122609103093796) (lf 843877) (lf 843877)) (node (lf 17248821441) (lf 118756651335692) (lf 17248821441) (lf 17248821441))) (node (node (lf 84626873552489231146975240) (lf 1080981569252753494) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 12953559201) (lf 8043645209526441345082) (lf 12953559201) (lf 12953559201)) (node (lf 16712081641) (lf 103360468844600) (lf 16712081641) (lf 16712081641)) (node (lf 3227955) (lf 7231970434992514236436) (lf 3227955) (lf 3227955))) (node (node (lf 86441664369572614215221262) (lf 117657945423896) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 1941701) (lf 107764958093380) (lf 1941701) (lf 1941701)) (node (lf 1990771) (lf 1044946177043005514) (lf 1990771) (lf 1990771)) (node (lf 3318163) (lf 127557845188644) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 1106053) (lf 3408241) (lf 7453367404769078444074) (lf 1106053)) (node (lf 6509830173) (lf 7600923333064909127704) (lf 6509830173) (lf 6509830173)) (node (lf 15101190289) (lf 108864469516296) (lf 15101190289) (lf 15101190289)) (node (lf 2072805) (lf 129756868477023) (lf 2072805) (lf 2072805))) (node (node (lf 11476885643) (lf 10940022812) (lf 891816086486958140) (lf 11476885643)) (node (lf 11745419407) (lf 100067235512366) (lf 11745419407) (lf 11745419407)) (node (lf 104576584825608357357961290) (lf 1004396185324437524) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 1056891) (lf 129749620293640) (lf 1056891) (lf 1056891))) (node (node (lf 46731190509587) (lf 878304194132918326) (lf 46731190509587) (lf 46731190509587)) (node (lf 94905178124558541550665754) (lf 131956025983066) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1925283) (lf 122606687027238) (lf 1925283) (lf 1925283)) (node (lf 3440913) (lf 7231970430594467725324) (lf 3440913) (lf 3440913))) (node (node (lf 10537361547) (lf 8264843985735028801552) (lf 10537361547) (lf 10537361547)) (node (lf 125357547602052) (lf 8265105220901695832128) (lf 125357547602052) (lf 125357547602052)) (node (lf 13429788193594314408036) (lf 891820484734795844) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3178821) (lf 972888580119150612) (lf 3178821) (lf 3178821)))) (node (node (node (lf 872488965) (lf 3416479) (lf 1062942977796309034) (lf 872488965)) (node (lf 8265006124671490523280) (lf 1008889885857841176) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 102158438020455122562727954) (lf 127550328922120) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 16577781943) (lf 118756651139080) (lf 16577781943) (lf 16577781943))) (node (node (lf 1171471) (lf 11677319203) (lf 7748542345840383574084) (lf 1171471)) (node (lf 32439284424723) (lf 117659958689846) (lf 32439284424723) (lf 32439284424723)) (node (lf 51133398294557) (lf 118757188689940) (lf 51133398294557) (lf 51133398294557)) (node (lf 2056439) (lf 909835981346619400) (lf 2056439) (lf 2056439))) (node (node (lf 702645114753925252) (lf 1080971125435793466) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 68723839311901) (lf 9298023799943902789678) (lf 68723839311901) (lf 68723839311901)) (node (lf 1892455) (lf 1062954526560845862) (lf 1892455) (lf 1892455)) (node (lf 3490077) (lf 8560235083095773691916) (lf 3490077) (lf 3490077))) (node (node (lf 51131384569877) (lf 864770298124697616) (lf 51131384569877) (lf 51131384569877)) (node (lf 8486466157489704943750) (lf 123151745450056) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16175194319) (lf 1062957271447273535) (lf 16175194319) (lf 16175194319)) (node (lf 3342667) (lf 118758664650788) (lf 3342667) (lf 3342667)))) (node (node (node (lf 2617319431) (lf 878287698908119056) (lf 882808885621522488) (lf 2617319431)) (node (lf 10847144912192639614982) (lf 123155772080156) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 1761367) (lf 801717705861644300) (lf 1761367) (lf 1761367)) (node (lf 16712016089) (lf 107756703219720) (lf 16712016089) (lf 16712016089))) (node (node (lf 1187857) (lf 589891) (lf 8707773038774536716358) (lf 1187857)) (node (lf 1499191) (lf 117660629778496) (lf 1499191) (lf 1499191)) (node (lf 1827035) (lf 12818251812) (lf 1827035) (lf 1827035)) (node (lf 8658034753) (lf 129749620588552) (lf 8658034753) (lf 8658034753))) (node (node (lf 12282159239) (lf 981897981551394894) (lf 12282159239) (lf 12282159239)) (node (lf 516151) (lf 8265069186607118663734) (lf 516151) (lf 516151)) (node (lf 9076870068535266164902) (lf 1004410480989077554) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3309863) (lf 7231889370199221420052) (lf 3309863) (lf 3309863))) (node (node (lf 846763051944411276) (lf 702645110390882328) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 14698537163) (lf 1080983764853276756) (lf 14698537163) (lf 14698537163)) (node (lf 132507192107241) (lf 1044957722384859206) (lf 132507192107241) (lf 132507192107241)) (node (lf 3473751) (lf 118760409694244) (lf 3473751) (lf 3473751)))) (node (node (node (lf 9739988966106397196292) (lf 10201096216) (lf 1062960569982206008) (lf 9739988966106397196292)) (node (lf 129205167055019) (lf 9150449837458353291292) (lf 129205167055019) (lf 129205167055019)) (node (lf 9076798002144061472918) (lf 122610043158540) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 9298289549712696230074) (lf 1044928579017981960) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 3422740499) (lf 16107724912) (lf 118761349414994) (lf 3422740499)) (node (lf 1107989974220161174) (lf 119860592590926) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 827427) (lf 14497079332) (lf 827427) (lf 827427)) (node (lf 3219847) (lf 972868788372684812) (lf 3219847) (lf 3219847))) (node (node (lf 119307280507029) (lf 1008926176385433690) (lf 119307280507029) (lf 119307280507029)) (node (lf 565315) (lf 9298086856935755857978) (lf 565315) (lf 565315)) (node (lf 7315742795) (lf 14497079352) (lf 7315742795) (lf 7315742795)) (node (lf 3522871) (lf 846758099980615700) (lf 3522871) (lf 3522871))) (node (node (lf 1564833) (lf 136349643374616) (lf 1564833) (lf 1564833)) (node (lf 129755929673868) (lf 122604941836296) (lf 129755929673868) (lf 129755929673868)) (node (lf 7718199347) (lf 1062972121162809418) (lf 7718199347) (lf 7718199347)) (node (lf 3473761) (lf 1062977062656868388) (lf 3473761) (lf 3473761))))) (node (node (node (node (lf 1597573) (lf 3506545) (lf 8707746001783609655338) (lf 1597573)) (node (lf 4362346513) (lf 9298023787849274884120) (lf 4362346513) (lf 4362346513)) (node (lf 131956429406352) (lf 111057050353672) (lf 131956429406352) (lf 131956429406352)) (node (lf 8121147495) (lf 129749620613212) (lf 8121147495) (lf 8121147495))) (node (node (lf 1155085) (lf 878301993364799516) (lf 8560235109484052758588) (lf 1155085)) (node (lf 8781505959233624260750) (lf 113261375242286) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 138003407855819) (lf 882810540257738772) (lf 138003407855819) (lf 138003407855819)) (node (lf 1007735) (lf 945859281344233480) (lf 1007735) (lf 1007735))) (node (node (lf 10182728842672787832836) (lf 963877534855512118) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 102816351084699) (lf 138553498501216) (lf 102816351084699) (lf 102816351084699)) (node (lf 1876069) (lf 891817740720455718) (lf 1876069) (lf 1876069)) (node (lf 3178773) (lf 7305793435686459179020) (lf 3178773) (lf 3178773))) (node (node (lf 14698111123) (lf 105562780467216) (lf 14698111123) (lf 14698111123)) (node (lf 98531217821735768226848834) (lf 9298140903429819285568) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 1639378441600868452) (lf 1004413780731969604) (lf 1639378441600868452) (lf 1639378441600868452)) (node (lf 3293509) (lf 972892978165727252) (lf 3293509) (lf 3293509)))) (node (node (node (lf 1409392645) (lf 3539325) (lf 8707709977384637136946) (lf 1409392645)) (node (lf 417827) (lf 8855446045267516456984) (lf 417827) (lf 417827)) (node (lf 1089990970954113218) (lf 129757338238984) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 66528440295481) (lf 81366276538376) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 5301739535) (lf 12215148598) (lf 8707773037675025088580) (lf 5301739535)) (node (lf 11289920815357025861650) (lf 138550679928886) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 68725987057693) (lf 122605479362580) (lf 68725987057693) (lf 68725987057693)) (node (lf 2023663) (lf 1062958370958917640) (lf 2023663) (lf 2023663))) (node (node (lf 3691192343) (lf 963875884313002048) (lf 3691192343) (lf 3691192343)) (node (lf 139101174472891) (lf 9150593962542034059310) (lf 139101174472891) (lf 139101174472891)) (node (lf 7047274535) (lf 1004410480452206634) (lf 7047274535) (lf 7047274535)) (node (lf 3473695) (lf 1044912086343974924) (lf 3473695) (lf 3473695))) (node (node (lf 85837127663781805736280076) (lf 8043708236831480463376) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 57729259970569) (lf 1135026961187029064) (lf 57729259970569) (lf 57729259970569)) (node (lf 16040911055) (lf 909835989198389318) (lf 16040911055) (lf 16040911055)) (node (lf 3490127) (lf 107756703383588) (lf 3490127) (lf 3490127)))) (node (node (node (lf 11208351879) (lf 878301992559493136) (lf 891820483057057848) (lf 11208351879)) (node (lf 12282290311) (lf 7084369465202851627036) (lf 12282290311) (lf 12282290311)) (node (lf 12617996332616565440534) (lf 882782499154460684) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 8389615707) (lf 14495809544) (lf 8389615707) (lf 8389615707))) (node (node (lf 1224996691971784716) (lf 13826023502) (lf 118760544108614) (lf 1224996691971784716)) (node (lf 30239992635415) (lf 136352327729216) (lf 30239992635415) (lf 30239992635415)) (node (lf 1585337444088922204) (lf 107764957872164) (lf 1585337444088922204) (lf 1585337444088922204)) (node (lf 17249050873) (lf 6936642381429482881036) (lf 17249050873) (lf 17249050873))) (node (node (lf 1253401) (lf 117660831105108) (lf 1253401) (lf 1253401)) (node (lf 1564855) (lf 1116992771199762486) (lf 1564855) (lf 1564855)) (node (lf 62129454227529) (lf 909832140035276850) (lf 62129454227529) (lf 62129454227529)) (node (lf 3309867) (lf 846758097833099284) (lf 3309867) (lf 3309867))) (node (node (lf 270351) (lf 9297861658262689251352) (lf 270351) (lf 270351)) (node (lf 14698504331) (lf 8265123247394833252438) (lf 14698504331) (lf 14698504331)) (node (lf 1974511) (lf 945866978798223434) (lf 1974511) (lf 1974511)) (node (lf 3391835) (lf 945864778902454308) (lf 3391835) (lf 3391835)))) (node (node (node (lf 1138699) (lf 837759151089598488) (lf 127557845188664) (lf 1138699)) (node (lf 1053944578863022218) (lf 1008892084880998428) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 136903762043033) (lf 1044940126306500620) (lf 136903762043033) (lf 136903762043033)) (node (lf 14020102025499227553884) (lf 118759201587208) (lf 14020102025499227553884) (lf 14020102025499227553884))) (node (node (lf 10134659219) (lf 16913031292) (lf 127557845188700) (lf 10134659219)) (node (lf 66524816023607) (lf 138552290541646) (lf 66524816023607) (lf 66524816023607)) (node (lf 106994141370981130044981282) (lf 6376095780) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3318163) (lf 8560054939110678544396) (lf 3318163) (lf 3318163))) (node (node (lf 972865490711134356) (lf 1080987068958376032) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 1614019) (lf 105558754000960) (lf 1614019) (lf 1614019)) (node (lf 16040960235) (lf 127550328922168) (lf 16040960235) (lf 16040960235)) (node (lf 3391803) (lf 7453367392674450538516) (lf 3391803) (lf 3391803))) (node (node (lf 1564827) (lf 783709902878392344) (lf 1564827) (lf 1564827)) (node (lf 12322920488879339945998) (lf 6375637000) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 1990835) (lf 115455097012306) (lf 1990835) (lf 1990835)) (node (lf 3162467) (lf 846767995585265702) (lf 3162467) (lf 3162467)))))) (node (node (node (node (node (lf 90117) (lf 3211625) (lf 882798990016839722) (lf 90117)) (node (lf 1564815) (lf 7600878297068635340824) (lf 1564815) (lf 1564815)) (node (lf 16040714439) (lf 105015306240008) (lf 16040714439) (lf 16040714439)) (node (lf 16309182643) (lf 1062972121699680338) (lf 16309182643) (lf 16309182643))) (node (node (lf 5033385995) (lf 107212584943640) (lf 7305793462074738245692) (lf 5033385995)) (node (lf 11142112669538808283150) (lf 9298086840443081441308) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 136354006220952) (lf 105013292859412) (lf 136354006220952) (lf 136354006220952)) (node (lf 14020102025498287898684) (lf 107756703383560) (lf 14020102025498287898684) (lf 14020102025498287898684))) (node (node (lf 14161207443) (lf 107214061338670) (lf 14161207443) (lf 14161207443)) (node (lf 1405189058262908952) (lf 16643981396) (lf 1405189058262908952) (lf 1405189058262908952)) (node (lf 1876131) (lf 129755190755364) (lf 1876131) (lf 1876131)) (node (lf 3326217) (lf 8560090967907697573900) (lf 3326217) (lf 3326217))) (node (node (lf 1946378259) (lf 83572547584016) (lf 1946378259) (lf 1946378259)) (node (lf 55531042054213) (lf 927847081992372288) (lf 55531042054213) (lf 55531042054213)) (node (lf 16040943787) (lf 1004410481660166204) (lf 16040943787) (lf 16040943787)) (node (lf 3375425) (lf 8707745989688981749780) (lf 3375425) (lf 3375425)))) (node (node (node (lf 1204363) (lf 3449251) (lf 8560199070791429079082) (lf 1204363)) (node (lf 12953329821) (lf 927825091759816728) (lf 12953329821) (lf 12953329821)) (node (lf 63228026200147) (lf 14497079304) (lf 63228026200147) (lf 63228026200147)) (node (lf 16712130803) (lf 666609712007053320) (lf 16712130803) (lf 16712130803))) (node (node (lf 1206980094371930122) (lf 107212853379100) (lf 8707908141265799938108) (lf 1206980094371930122)) (node (lf 16174817455) (lf 136351119769646) (lf 16174817455) (lf 16174817455)) (node (lf 1126021967331868826) (lf 909832138022010900) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 909407) (lf 891820483057057800) (lf 909407) (lf 909407))) (node (node (lf 86321931657363) (lf 107214866546746) (lf 86321931657363) (lf 86321931657363)) (node (lf 9224227824150620029082) (lf 819750794525327406) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 7315693605) (lf 1004418176765280294) (lf 7315693605) (lf 7315693605)) (node (lf 3424537) (lf 8707745985290935238668) (lf 3424537) (lf 3424537))) (node (node (lf 1286173) (lf 119856431841296) (lf 1286173) (lf 1286173)) (node (lf 127008023109831) (lf 113255335444552) (lf 127008023109831) (lf 127008023109831)) (node (lf 1135039063399416036) (lf 122610043617348) (lf 1135039063399416036) (lf 1135039063399416036)) (node (lf 3342663) (lf 1044953870738718740) (lf 3342663) (lf 3342663)))) (node (node (node (lf 4630814725) (lf 3506559) (lf 8560172053591711318066) (lf 4630814725)) (node (lf 160535408844834) (lf 102265050841116) (lf 160535408844834) (lf 160535408844834)) (node (lf 51132995625029) (lf 76972189581324) (lf 51132995625029) (lf 51132995625029)) (node (lf 13872528070710259417144) (lf 945837291111350280) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 13892722831) (lf 13087752250) (lf 118760409890884) (lf 13892722831)) (node (lf 16308986035) (lf 123157785346106) (lf 16308986035) (lf 16308986035)) (node (lf 12839492372788973043740) (lf 1062930883168428052) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 9445859000902036996286) (lf 118761349333000) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 5838921751) (lf 117660831105096) (lf 5838921751) (lf 5838921751)) (node (lf 16980123837) (lf 7600923349557583544374) (lf 16980123837) (lf 16980123837)) (node (lf 15638257863) (lf 105014769713194) (lf 15638257863) (lf 15638257863)) (node (lf 3227941) (lf 882786895388770324) (lf 3227941) (lf 3227941))) (node (node (lf 103914654638229) (lf 9298140877041540218896) (lf 103914654638229) (lf 103914654638229)) (node (lf 58829979639883) (lf 1008919572671791182) (lf 58829979639883) (lf 58829979639883)) (node (lf 62129856946281) (lf 118760544133190) (lf 62129856946281) (lf 62129856946281)) (node (lf 3342675) (lf 129749620293668) (lf 3342675) (lf 3342675)))) (node (node (node (lf 891803995751956615) (lf 107212048072720) (lf 1044942872669356088) (lf 891803995751956615)) (node (lf 1400875) (lf 837755298235498524) (lf 1400875) (lf 1400875)) (node (lf 119311441748119) (lf 909832137485139980) (lf 119311441748119) (lf 119311441748119)) (node (lf 16980599003) (lf 118758396182536) (lf 16980599003) (lf 16980599003))) (node (node (lf 10805715085) (lf 14631067738) (lf 8707908146763358076998) (lf 10805715085)) (node (lf 93696104730989123407855638) (lf 14630469704) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 17248821465) (lf 122608834625572) (lf 17248821465) (lf 17248821465)) (node (lf 17249018081) (lf 8707529812508821061644) (lf 17249018081) (lf 17249018081))) (node (node (lf 31338296188949) (lf 138551552344148) (lf 31338296188949) (lf 31338296188949)) (node (lf 96718788228421268288241696) (lf 9150593966940080570422) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 16712016103) (lf 1044932977064927282) (lf 16712016103) (lf 16712016103)) (node (lf 3506479) (lf 81370034929684) (lf 3506479) (lf 3506479))) (node (node (lf 188431) (lf 10201137176) (lf 188431) (lf 188431)) (node (lf 1663117) (lf 9298240000213807661152) (lf 1663117) (lf 1663117)) (node (lf 17248952553) (lf 111063492952138) (lf 17248952553) (lf 17248952553)) (node (lf 3277149) (lf 118761349333028) (lf 3277149) (lf 3277149))))) (node (node (node (node (lf 548871) (lf 3342701) (lf 93464662835242) (lf 548871)) (node (lf 2214830105) (lf 8043618169236979400728) (lf 2214830105) (lf 2214830105)) (node (lf 1974479) (lf 107764957872136) (lf 1974479) (lf 1974479)) (node (lf 16980582629) (lf 127557845188703) (lf 16980582629) (lf 16980582629))) (node (node (lf 11476770955) (lf 1080953530968047640) (lf 8560172059089269456956) (lf 11476770955)) (node (lf 11745452199) (lf 8265123215508996046876) (lf 11745452199) (lf 11745452199)) (node (lf 51133398278219) (lf 747678908379611156) (lf 51133398278219) (lf 51133398278219)) (node (lf 17249050813) (lf 14495973384) (lf 17249050813) (lf 17249050813))) (node (node (lf 7748434236364146507923) (lf 1080971124630487086) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 33539064422427) (lf 136353804124246) (lf 33539064422427) (lf 33539064422427)) (node (lf 1892515) (lf 860285396503117862) (lf 1892515) (lf 1892515)) (node (lf 3293453) (lf 76971988418572) (lf 3293453) (lf 3293453))) (node (node (lf 6107389979) (lf 9150269686876188377104) (lf 6107389979) (lf 6107389979)) (node (lf 11953940559313576148996) (lf 9298086860234290741312) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 9224444023324234301610) (lf 103360469106748) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3506497) (lf 891794096254402580) (lf 3506497) (lf 3506497)))) (node (node (node (lf 1597587) (lf 3219847) (lf 1044953872215113770) (lf 1597587)) (node (lf 15100813465) (lf 9150512885654113337368) (lf 15100813465) (lf 15100813465)) (node (lf 63227757748243) (lf 6376095752) (lf 63227757748243) (lf 63227757748243)) (node (lf 16577880279) (lf 882782497342062600) (lf 16577880279) (lf 16577880279))) (node (node (lf 10537279629) (lf 1080953531236483100) (lf 891820484533469252) (lf 10537279629)) (node (lf 16174817425) (lf 12214403126) (lf 16174817425) (lf 16174817425)) (node (lf 68725987057755) (lf 945837291984273428) (lf 68725987057755) (lf 68725987057755)) (node (lf 2105583) (lf 107758314094600) (lf 2105583) (lf 2105583))) (node (node (lf 10537345173) (lf 963877535123947578) (lf 10537345173) (lf 10537345173)) (node (lf 35738222026781) (lf 7600923345159537033262) (lf 35738222026781) (lf 35738222026781)) (node (lf 15638241477) (lf 122606687322150) (lf 15638241477) (lf 15638241477)) (node (lf 3375389) (lf 8707754992490189996044) (lf 3375389) (lf 3375389))) (node (node (lf 51129505521677) (lf 138548129792016) (lf 51129505521677) (lf 51129505521677)) (node (lf 963883583311200390) (lf 1135020364117164104) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 7449731119) (lf 1044942878508122180) (lf 7449731119) (lf 7449731119)) (node (lf 3244363) (lf 8707908119275567382548) (lf 3244363) (lf 3244363)))) (node (node (node (lf 107762072780933) (lf 107214597963811) (lf 1044953872751984690) (lf 107762072780933)) (node (lf 1368103) (lf 10469670940) (lf 1368103) (lf 1368103)) (node (lf 12544200348022960848916) (lf 1004393985764278284) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 136905775456473) (lf 1062930883167813640) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 13892706439) (lf 13087801408) (lf 1062957271447470148) (lf 13892706439)) (node (lf 1466517) (lf 12885491776) (lf 1466517) (lf 1466517)) (node (lf 778327) (lf 122606955348004) (lf 778327) (lf 778327)) (node (lf 8658067521) (lf 127557845188616) (lf 8658067521) (lf 8658067521))) (node (node (lf 14429659287) (lf 138551552344136) (lf 14429659287) (lf 14429659287)) (node (lf 1564735) (lf 9298023804341949300790) (lf 1564735) (lf 1564735)) (node (lf 16577781959) (lf 1062972119015325738) (lf 16577781959) (lf 16577781959)) (node (lf 3162407) (lf 81370034765844) (lf 3162407) (lf 3162407))) (node (node (lf 720662262378037388) (lf 6862891440528599253016) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 12175328513094792527882) (lf 8265123242996786741326) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 1657395039200723052) (lf 122608834805830) (lf 1657395039200723052) (lf 1657395039200723052)) (node (lf 3359063) (lf 1062952873400696868) (lf 3359063) (lf 3359063)))) (node (node (node (lf 40133315338245) (lf 1135014318145765392) (lf 1044943972181000248) (lf 40133315338245)) (node (lf 10994736874783047434250) (lf 864776895999770652) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 9076798002144061571270) (lf 1004418175020449804) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 16846250203) (lf 909820588183601160) (lf 16846250203) (lf 16846250203))) (node (node (lf 1812111379) (lf 16107044899) (lf 1044946171204436042) (lf 1812111379)) (node (lf 135801968320663) (lf 16912449608) (lf 135801968320663) (lf 135801968320663)) (node (lf 876645) (lf 115461539381284) (lf 876645) (lf 876645)) (node (lf 9482761497348356702400) (lf 76971988254732) (lf 9482761497348356702400) (lf 9482761497348356702400))) (node (node (lf 10330320810210796666888) (lf 1080981571400237142) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 17248559293) (lf 8265006138411358617658) (lf 17248559293) (lf 17248559293)) (node (lf 1117024664621465828) (lf 107764957872184) (lf 1117024664621465828) (lf 1117024664621465828)) (node (lf 3277107) (lf 7305757411287486660628) (lf 3277107) (lf 3277107))) (node (node (lf 1319067) (lf 119856968712216) (lf 1319067) (lf 1319067)) (node (lf 1613965) (lf 14497079391) (lf 1613965) (lf 1613965)) (node (lf 7986896947) (lf 1044946171204460618) (lf 7986896947) (lf 7986896947)) (node (lf 3375457) (lf 129756868476964) (lf 3375457) (lf 3375457))))) (node (node (node (node (lf 1138821) (lf 3441009) (lf 972885283060613162) (lf 1138821)) (node (lf 2214797329) (lf 8043645190834743672856) (lf 2214797329) (lf 2214797329)) (node (lf 1974497) (lf 108858027065352) (lf 1974497) (lf 1974497)) (node (lf 138555110080740) (lf 127556167467100) (lf 138555110080740) (lf 138555110080740))) (node (node (lf 13624369291) (lf 10469531676) (lf 8560181066288524214332) (lf 13624369291)) (node (lf 16040452263) (lf 102266258800686) (lf 16040452263) (lf 16040452263)) (node (lf 104575551798932480008470554) (lf 860285395295158292) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 1056887) (lf 882808885621522440) (lf 1056887) (lf 1056887))) (node (node (lf 46731190542357) (lf 107214598111286) (lf 46731190542357) (lf 46731190542357)) (node (lf 94905178124558541550600218) (lf 138553095848026) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1990851) (lf 882810541465698342) (lf 1990851) (lf 1990851)) (node (lf 3457297) (lf 972880883000770572) (lf 3457297) (lf 3457297))) (node (node (lf 12550643867) (lf 95667175669776) (lf 12550643867) (lf 12550643867)) (node (lf 1630279) (lf 9298122889031309770816) (lf 1630279) (lf 1630279)) (node (lf 1639371844329750628) (lf 1004411581708681284) (lf 1639371844329750628) (lf 1639371844329750628)) (node (lf 3195205) (lf 909808494763917332) (lf 3195205) (lf 3195205)))) (node (node (node (lf 1409359877) (lf 3441021) (lf 8707908131370195288106) (lf 1409359877)) (node (lf 303139) (lf 1134990677303263256) (lf 303139) (lf 303139)) (node (lf 102158438020456222074355730) (lf 127558314950664) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 16577650871) (lf 76971988058120) (lf 16577650871) (lf 16577650871))) (node (node (lf 1140973579) (lf 11678277678) (lf 972888583340376132) (lf 1140973579)) (node (lf 11289668611578869858322) (lf 123157516910646) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 68725718605853) (lf 122610043224084) (lf 68725718605853) (lf 68725718605853)) (node (lf 2056431) (lf 945864778902454280) (lf 2056431) (lf 2056431))) (node (node (lf 1237015) (lf 1116994973108994106) (lf 1237015) (lf 1237015)) (node (lf 1423205656265465914) (lf 1008901980485648430) (lf 1423205656265465914) (lf 1423205656265465914)) (node (lf 7449944167) (lf 860285396771553322) (lf 7449944167) (lf 7449944167)) (node (lf 3522845) (lf 118756651794444) (lf 3522845) (lf 3522845))) (node (node (lf 51131384569869) (lf 8265006115321614434320) (lf 51131384569869) (lf 51131384569869)) (node (lf 57729259987013) (lf 136347495596104) (lf 57729259987013) (lf 57729259987013)) (node (lf 16175194287) (lf 1062957277017636932) (lf 16175194287) (lf 16175194287)) (node (lf 3359055) (lf 846774590507466788) (lf 3359055) (lf 3359055)))) (node (node (node (lf 4764803079) (lf 10939924496) (lf 891816085010481208) (lf 4764803079)) (node (lf 12282355879) (lf 131951865233436) (lf 12282355879) (lf 12282355879)) (node (lf 65426781003847) (lf 105012756152332) (lf 65426781003847) (lf 65426781003847)) (node (lf 141303956185305) (lf 108856349065224) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 9346855575561) (lf 1597512) (lf 972892981521170502) (lf 9346855575561)) (node (lf 31339772796967) (lf 119859653066816) (lf 31339772796967) (lf 31339772796967)) (node (lf 1827031) (lf 105015977410596) (lf 1827031) (lf 1827031)) (node (lf 8657969249) (lf 1062977062656868360) (lf 8657969249) (lf 8657969249))) (node (node (lf 14429642887) (lf 1008919579315667022) (lf 14429642887) (lf 14429642887)) (node (lf 516143) (lf 9150512902146787754038) (lf 516143) (lf 516143)) (node (lf 1908841) (lf 891817741525762098) (lf 1908841) (lf 1908841)) (node (lf 3162411) (lf 7453250299084138692628) (lf 3162411) (lf 3162411))) (node (node (lf 846764701413179532) (lf 8043483061248158040088) (lf 846764701413179532) (lf 846764701413179532)) (node (lf 15772278987) (lf 1135026961187029076) (lf 15772278987) (lf 15772278987)) (node (lf 16175194349) (lf 1062958376529264710) (lf 16175194349) (lf 16175194349)) (node (lf 3490135) (lf 107758314094628) (lf 3490135) (lf 3490135)))) (node (node (node (lf 9740205138888510980100) (lf 13087473688) (lf 118761349333048) (lf 9740205138888510980100)) (node (lf 837765199679471754) (lf 9298023790048298139676) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 9076798001593970114710) (lf 105012756447244) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2072701) (lf 1062942977795899400) (lf 2072701) (lf 2072701))) (node (node (lf 3422773267) (lf 16644333688) (lf 1062968273408983122) (lf 3422773267)) (node (lf 1107989974220062870) (lf 123159127523406) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 876647) (lf 14496292900) (lf 876647) (lf 876647)) (node (lf 3227907) (lf 7231889365801174908940) (lf 3227907) (lf 3227907))) (node (node (lf 119307817394325) (lf 1080983768276009050) (lf 119307817394325) (lf 119307817394325)) (node (lf 581699) (lf 1135009369000935482) (lf 581699) (lf 581699)) (node (lf 7315742763) (lf 14496292920) (lf 7315742763) (lf 7315742763)) (node (lf 3211577) (lf 8560136008302017871892) (lf 3211577) (lf 3211577))) (node (node (lf 1826977) (lf 138548666662936) (lf 1826977) (lf 1826977)) (node (lf 1695823) (lf 81370235961352) (lf 1695823) (lf 1695823)) (node (lf 2023667) (lf 118761350226002) (lf 2023667) (lf 2023667)) (node (lf 3490145) (lf 7453250308979743342630) (lf 3490145) (lf 3490145))))) (node (node (node (node (lf 1138823) (lf 3539313) (lf 7453376411968333201450) (lf 1138823)) (node (lf 6509830161) (lf 927825091357114392) (lf 6509830161) (lf 6509830161)) (node (lf 1728595) (lf 122609103093768) (lf 1728595) (lf 1728595)) (node (lf 8121147479) (lf 1062977062656868415) (lf 8121147479) (lf 8121147479))) (node (node (lf 15944059559947) (lf 878304192388087836) (lf 118759873019964) (lf 15944059559947)) (node (lf 1581231) (lf 11677630510) (lf 1581231) (lf 1581231)) (node (lf 120410684874907) (lf 882786897200971796) (lf 120410684874907) (lf 120410684874907)) (node (lf 1007727) (lf 118759872757768) (lf 1007727) (lf 1007727))) (node (node (lf 10182981046451145187346) (lf 981891933365026870) (lf 10182981046451145187346) (lf 10182981046451145187346)) (node (lf 138001260109995) (lf 136355548954736) (lf 138001260109995) (lf 138001260109995)) (node (lf 7315726437) (lf 1004411579695415334) (lf 7315726437) (lf 7315726437)) (node (lf 3277077) (lf 7453367388276404027404) (lf 3277077) (lf 3277077))) (node (node (lf 12550627467) (lf 9664266256) (lf 12550627467) (lf 12550627467)) (node (lf 98530627489893313900199942) (lf 8855446067257749012544) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 139104396091627) (lf 945863686705791044) (lf 139104396091627) (lf 139104396091627)) (node (lf 3342661) (lf 945837291782946836) (lf 3342661) (lf 3342661)))) (node (node (node (lf 2483134469) (lf 3359103) (lf 7305793456577180106802) (lf 2483134469)) (node (lf 1368227) (lf 9150593950447406153752) (lf 1368227) (lf 1368227)) (node (lf 981902380672499858) (lf 860268902083624972) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 70926621024313) (lf 81367618715656) (lf 70926621024313) (lf 70926621024313))) (node (node (lf 3154239499) (lf 12214362166) (lf 972892981386952772) (lf 3154239499)) (node (lf 12550856883) (lf 105565599039546) (lf 12550856883) (lf 12550856883)) (node (lf 68725718556701) (lf 1044940126843371540) (lf 68725718556701) (lf 68725718556701)) (node (lf 2023647) (lf 118760812396552) (lf 2023647) (lf 2023647))) (node (node (lf 5838675991) (lf 981890282822516800) (lf 5838675991) (lf 5838675991)) (node (lf 12685107357) (lf 837769591886659638) (lf 12685107357) (lf 12685107357)) (node (lf 7986798631) (lf 909832139498405930) (lf 7986798631) (lf 7986798631)) (node (lf 3490079) (lf 1062926485121892364) (lf 3490079) (lf 3490079))) (node (node (lf 86322065875085) (lf 981863889644453904) (lf 86322065875085) (lf 86322065875085)) (node (lf 1477220814650114056) (lf 1080987063388209224) (lf 1477220814650114056) (lf 1477220814650114056)) (node (lf 16040911023) (lf 909835982755938374) (lf 16040911023) (lf 16040911023)) (node (lf 3539279) (lf 108856349229092) (lf 3539279) (lf 3539279)))) (node (node (node (lf 13355835527) (lf 837759150552727568) (lf 909834881834975288) (lf 13355835527)) (node (lf 15503646887) (lf 7600878299267658596380) (lf 15503646887) (lf 15503646887)) (node (lf 12618104422856248672278) (lf 1004410478438940684) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 8389615675) (lf 6174310408) (lf 8389615675) (lf 8389615675))) (node (node (lf 1224996691971784712) (lf 1335380) (lf 1044953874094161990) (lf 1224996691971784712)) (node (lf 65424633258023) (lf 138551351017536) (lf 65424633258023) (lf 65424633258023)) (node (lf 1585320401457348640) (lf 107758515421220) (lf 1585320401457348640) (lf 1585320401457348640)) (node (lf 17249050865) (lf 7231790286609372577804) (lf 17249050865) (lf 17249050865))) (node (node (lf 13745439023113) (lf 119859854393428) (lf 13745439023113) (lf 13745439023113)) (node (lf 1564847) (lf 1135007169977679926) (lf 1564847) (lf 1564847)) (node (lf 66528037642313) (lf 1004413779524010034) (lf 66528037642313) (lf 66528037642313)) (node (lf 3359023) (lf 882786895388934164) (lf 3359023) (lf 3359023))) (node (node (lf 778273) (lf 95667712540696) (lf 778273) (lf 778273)) (node (lf 129207314800843) (lf 9150666042126304673878) (lf 129207314800843) (lf 129207314800843)) (node (lf 16175177961) (lf 1004418179181199434) (lf 16175177961) (lf 16175177961)) (node (lf 3473755) (lf 118760543928356) (lf 3473755) (lf 3473755)))) (node (node (node (lf 1812045835) (lf 878304192119652376) (lf 129756868476984) (lf 1812045835)) (node (lf 8633913991695749628042) (lf 1134992876326420508) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 136904298930329) (lf 1044912086343999500) (lf 136904298930329) (lf 136904298930329)) (node (lf 14020102025499227553852) (lf 97862709297160) (lf 14020102025499227553852) (lf 14020102025499227553852))) (node (node (lf 10403094675) (lf 878301994572759086) (lf 129756868477020) (lf 10403094675)) (node (lf 66524279136281) (lf 14362001492) (lf 66524279136281) (lf 66524279136281)) (node (lf 1892581) (lf 14966030372) (lf 1892581) (lf 1892581)) (node (lf 3326211) (lf 8707628891700623392780) (lf 3326211) (lf 3326211))) (node (node (lf 118757524684948) (lf 1117015865977405536) (lf 118757524684948) (lf 118757524684948)) (node (lf 1630403) (lf 981890277923422272) (lf 1630403) (lf 1630403)) (node (lf 16846266603) (lf 127558314950712) (lf 16846266603) (lf 16846266603)) (node (lf 3473723) (lf 7748515297854340235284) (lf 3473723) (lf 3473723))) (node (node (lf 1826971) (lf 7600842268271616311320) (lf 1826971) (lf 1826971)) (node (lf 12322920488879339913230) (lf 14965571592) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 16577880275) (lf 122609640112210) (lf 16577880275) (lf 16577880275)) (node (lf 3228003) (lf 8707709970787567370278) (lf 3228003) (lf 3228003)))))) (node (node (node (node (node (lf 155653) (lf 3309929) (lf 909820588183715882) (lf 155653)) (node (lf 1826959) (lf 819738700702728216) (lf 1826959) (lf 1826959)) (node (lf 13893165199) (lf 97862910623752) (lf 13893165199) (lf 13893165199)) (node (lf 16980582643) (lf 14497079388) (lf 16980582643) (lf 16980582643))) (node (node (lf 5033517067) (lf 963859940656201752) (lf 7748515319844572790844) (lf 5033517067)) (node (lf 11142328850567594852390) (lf 981870486714220572) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 1117015867454570648) (lf 81370236092436) (lf 1117015867454570648) (lf 1117015867454570648)) (node (lf 16980599021) (lf 108856349229064) (lf 16980599021) (lf 16980599021))) (node (node (lf 12013756563) (lf 963877534318641198) (lf 12013756563) (lf 12013756563)) (node (lf 1405189058732695576) (lf 16912449620) (lf 1405189058732695576) (lf 1405189058732695576)) (node (lf 1925351) (lf 129749620613156) (lf 1925351) (lf 1925351)) (node (lf 3178765) (lf 846753699786588172) (lf 3178765) (lf 3178765))) (node (node (lf 3959660571) (lf 6715299469142098378768) (lf 3959660571) (lf 3959660571)) (node (lf 46734143692805) (lf 7896134310629814681664) (lf 46734143692805) (lf 46734143692805)) (node (lf 16846250187) (lf 909830485197799484) (lf 16846250187) (lf 16846250187)) (node (lf 3408193) (lf 7453376399873705295892) (lf 3408193) (lf 3408193)))) (node (node (node (lf 1335435) (lf 3506553) (lf 8707773023381373927466) (lf 1335435)) (node (lf 15100813469) (lf 7896134288639582126104) (lf 15100813469) (lf 15100813469)) (node (lf 50033483997203) (lf 14496292872) (lf 50033483997203) (lf 50033483997203)) (node (lf 16712130791) (lf 76968229961736) (lf 16712130791) (lf 16712130791))) (node (node (lf 1206980094170578948) (lf 963877533110681628) (lf 7453376426261984362564) (lf 1206980094170578948)) (node (lf 1581201) (lf 138550143057966) (lf 1581201) (lf 1581201)) (node (lf 1126021967331803290) (lf 909808494965243924) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 115457138689183988937637950) (lf 909834881834975240) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 10268876947) (lf 927848738104918074) (lf 10268876947) (lf 10268876947)) (node (lf 9224227824150619963546) (lf 8855256906177794457646) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 6778560549) (lf 118760074952742) (lf 6778560549) (lf 6778560549)) (node (lf 3473689) (lf 972886380558991372) (lf 3473689) (lf 3473689))) (node (node (lf 33537051025429) (lf 123154966773776) (lf 33537051025429) (lf 33537051025429)) (node (lf 118211393151111) (lf 981897974504865864) (lf 118211393151111) (lf 118211393151111)) (node (lf 1957999) (lf 107764958068804) (lf 1957999) (lf 1957999)) (node (lf 3424585) (lf 1062968269248233492) (lf 3424585) (lf 3424585)))) (node (node (node (lf 10000375941) (lf 3539327) (lf 8707746006181656166450) (lf 10000375941)) (node (lf 1315106069256880132) (lf 105563585773596) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 51132995624981) (lf 122604942032908) (lf 51132995624981) (lf 51132995624981)) (node (lf 1693423836756508728) (lf 118757188075528) (lf 1693423836756508728) (lf 1693423836756508728))) (node (node (lf 11745222795) (lf 12885426211) (lf 1044953873959944260) (lf 11745222795)) (node (lf 8929061901273685835922) (lf 131953878499386) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 1826911) (lf 105014500835364) (lf 1826911) (lf 1826911)) (node (lf 8658067577) (lf 115454895603720) (lf 8658067577) (lf 8658067577))) (node (node (lf 10268893331) (lf 119859854393416) (lf 10268893331) (lf 10268893331)) (node (lf 139101174472861) (lf 864791189650931766) (lf 139101174472861) (lf 139101174472861)) (node (lf 15638257831) (lf 93464864456746) (lf 15638257831) (lf 15638257831)) (node (lf 3260709) (lf 891794094777729044) (lf 3260709) (lf 3260709))) (node (node (lf 103914654638221) (lf 9298167898639304491024) (lf 103914654638221) (lf 103914654638221)) (node (lf 50033081278475) (lf 8043744299713359953998) (lf 50033081278475) (lf 50033081278475)) (node (lf 70926084186217) (lf 122610043633734) (lf 70926084186217) (lf 70926084186217)) (node (lf 3375445) (lf 118759872757796) (lf 3375445) (lf 3375445)))) (node (node (node (lf 13745036271623) (lf 963877532305375248) (lf 1062957271447273528) (lf 13745036271623)) (node (lf 32438747488267) (lf 8264979100320919928860) (lf 32438747488267) (lf 32438747488267)) (node (lf 135804250415303) (lf 909804096918732812) (lf 135804250415303) (lf 135804250415303)) (node (lf 16980598971) (lf 93462246801416) (lf 16980598971) (lf 16980598971))) (node (node (lf 1187981) (lf 14631329882) (lf 8560235117180634153034) (lf 1187981)) (node (lf 93696104730989123407757334) (lf 15033172040) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 15101272225) (lf 111063492804644) (lf 15101272225) (lf 15101272225)) (node (lf 17249018049) (lf 76969572335628) (lf 17249018049) (lf 17249018049))) (node (node (lf 31337759285257) (lf 981902379597906006) (lf 31337759285257) (lf 31337759285257)) (node (lf 11806492703664705601568) (lf 7600923351756606799930) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 16175145189) (lf 1044957721042681906) (lf 16175145189) (lf 16175145189)) (node (lf 3522863) (lf 1044916484390191124) (lf 3522863) (lf 3522863))) (node (node (lf 778263) (lf 113259898847256) (lf 778263) (lf 778263)) (node (lf 15906463941) (lf 14965792804) (lf 15906463941) (lf 15906463941)) (node (lf 1974505) (lf 111057050501194) (lf 1974505) (lf 1974505)) (node (lf 3293533) (lf 115454895603748) (lf 3293533) (lf 3293533))))) (node (node (node (node (lf 155659) (lf 3285391) (lf 7231970447087142141994) (lf 155659)) (node (lf 2214830097) (lf 9297996766251510611992) (lf 2214830097) (lf 2214830097)) (node (lf 1695889) (lf 107758515421192) (lf 1695889) (lf 1695889)) (node (lf 2072825) (lf 127558315868264) (lf 2072825) (lf 2072825))) (node (node (lf 13624254603) (lf 1080971123154092056) (lf 8707746011679214305340) (lf 13624254603)) (node (lf 11745452175) (lf 9298140883638609985564) (lf 11745452175) (lf 11745452175)) (node (lf 51133398212635) (lf 860280997248581652) (lf 51133398212635) (lf 51133398212635)) (node (lf 16980484285) (lf 6174474248) (lf 16980484285) (lf 16980484285))) (node (node (lf 1220629) (lf 1135014320159031342) (lf 1220629) (lf 1220629)) (node (lf 32439015923739) (lf 138552827412566) (lf 32439015923739) (lf 32439015923739)) (node (lf 1990891) (lf 1004400584578973734) (lf 1990891) (lf 1990891)) (node (lf 3326221) (lf 1044912086343680012) (lf 3326221) (lf 3326221))) (node (node (lf 85232590957988797898440714) (lf 85771570872336) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 97926681115941660810297348) (lf 1116998268757901376) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1941613) (lf 1044957721713770556) (lf 1941613) (lf 1941613)) (node (lf 3522881) (lf 8560181044298291658772) (lf 3522881) (lf 3522881)))) (node (node (node (lf 7158066364012550996100) (lf 3375485) (lf 1062968270724628522) (lf 7158066364012550996100)) (node (lf 12953329809) (lf 9298086838244058185752) (lf 12953329809) (lf 12953329809)) (node (lf 63228026183699) (lf 14966030344) (lf 63228026183699) (lf 63228026183699)) (node (lf 16577880247) (lf 891789696731021320) (lf 16577880247) (lf 16577880247))) (node (node (lf 10537246853) (lf 1080971123422527516) (lf 8560181070686570725444) (lf 10537246853)) (node (lf 131954281660560) (lf 113261912113206) (lf 131954281660560) (lf 131954281660560)) (node (lf 53332555816989) (lf 1004418175557320724) (lf 53332555816989) (lf 53332555816989)) (node (lf 2105567) (lf 1044942872669356040) (lf 2105567) (lf 2105567))) (node (node (lf 10268876933) (lf 981891933633462330) (lf 10268876933) (lf 10268876933)) (node (lf 68723839311931) (lf 8265006131814288850990) (lf 68723839311931) (lf 68723839311931)) (node (lf 1941733) (lf 1044926379995160614) (lf 1941733) (lf 1941733)) (node (lf 3391773) (lf 972888579582279692) (lf 3391773) (lf 3391773))) (node (node (lf 33537050976269) (lf 7084369458605781860368) (lf 33537050976269) (lf 33537050976269)) (node (lf 1035941177349128326) (lf 117653516222536) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 16175194347) (lf 1044942872669577284) (lf 16175194347) (lf 16175194347)) (node (lf 3260747) (lf 846767993437601828) (lf 3260747) (lf 3260747)))) (node (node (node (lf 1105927) (lf 117660831105059) (lf 1062968271261499442) (lf 1105927)) (node (lf 30239724199943) (lf 117658213859356) (lf 30239724199943) (lf 30239724199943)) (node (lf 1531270608053633044) (lf 860280996711710732) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 17249018089) (lf 3758391304) (lf 17249018089) (lf 17249018089))) (node (node (lf 13892968591) (lf 589859) (lf 8707908145663846449220) (lf 13892968591)) (node (lf 1548437) (lf 113262583201856) (lf 1548437) (lf 1548437)) (node (lf 778319) (lf 105015306240036) (lf 778319) (lf 778319)) (node (lf 8658034801) (lf 129756868476936) (lf 8658034801) (lf 8658034801))) (node (node (lf 12282159251) (lf 113262784577614) (lf 12282159251) (lf 12282159251)) (node (lf 532543) (lf 1116992771199664182) (lf 532543) (lf 532543)) (node (lf 16577781927) (lf 882810542271004722) (lf 16577781927) (lf 16577781927)) (node (lf 3211559) (lf 1044916484390027284) (lf 3211559) (lf 3211559))) (node (node (lf 846764701413228692) (lf 7084252369413516525592) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 12175328519691862294538) (lf 9298167932724164952142) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 1657395039200723048) (lf 1044943978019749958) (lf 1657395039200723048) (lf 1657395039200723048)) (node (lf 3408215) (lf 891820483057057828) (lf 3408215) (lf 3408215)))) (node (node (node (lf 40133852209157) (lf 878287699444989976) (lf 945866977925742648) (lf 40133852209157)) (node (lf 10994736881380117200906) (lf 8043645193033766928412) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 8191327264458147414166) (lf 118760074739724) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 16846250171) (lf 118758664650760) (lf 16846250171) (lf 16846250171))) (node (node (lf 3422724115) (lf 16107462768) (lf 1062960569982353482) (lf 3422724115)) (node (lf 855784546461073558) (lf 13825114190) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 942181) (lf 115455096930340) (lf 942181) (lf 942181)) (node (lf 3162371) (lf 1044912086343516172) (lf 3162371) (lf 3162371))) (node (node (lf 10330428900450345598996) (lf 1135024766928781398) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 1153027620231151776) (lf 7896134307331279798330) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 1925227) (lf 107758515421240) (lf 1925227) (lf 1925227)) (node (lf 3359031) (lf 7453331363877431509012) (lf 3359031) (lf 3359031))) (node (node (lf 1319063) (lf 123155503644696) (lf 1319063) (lf 1319063)) (node (lf 1941645) (lf 105012755791880) (lf 1941645) (lf 1941645)) (node (lf 8255332435) (lf 1044957722653294666) (lf 8255332435) (lf 8255332435)) (node (lf 3408225) (lf 127550328897572) (lf 3408225) (lf 3408225))))) (node (node (node (node (lf 1204357) (lf 3457393) (lf 882798991627550762) (lf 1204357)) (node (lf 4362346521) (lf 8265006119719660945432) (lf 4362346521) (lf 4362346521)) (node (lf 1843345) (lf 122608834625544) (lf 1843345) (lf 1843345)) (node (lf 2023543) (lf 127550328922204) (lf 2023543) (lf 2023543))) (node (node (lf 13624500363) (lf 13087506460) (lf 8560199080687033729084) (lf 13624500363)) (node (lf 96218744414351) (lf 105564793733166) (lf 96218744414351) (lf 96218744414351)) (node (lf 104576584825608357357961242) (lf 846758100181942292) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 1056879) (lf 891816085010481160) (lf 1056879) (lf 1056879))) (node (node (lf 46730922074117) (lf 927848737836482614) (lf 46730922074117) (lf 46730922074117)) (node (lf 103916399583387) (lf 131956428636256) (lf 103916399583387) (lf 103916399583387)) (node (lf 1990819) (lf 882796792805621798) (lf 1990819) (lf 1990819)) (node (lf 3490065) (lf 8560136003903971360780) (lf 3490065) (lf 3490065))) (node (node (lf 14698127515) (lf 100065222246416) (lf 14698127515) (lf 14698127515)) (node (lf 47834058006599) (lf 8265123235300205346880) (lf 47834058006599) (lf 47834058006599)) (node (lf 1639378441600868458) (lf 909834889686761540) (lf 1639378441600868458) (lf 1639378441600868458)) (node (lf 3227973) (lf 8560199058696801173524) (lf 3227973) (lf 3227973)))) (node (node (node (lf 2483101701) (lf 3473789) (lf 846774590507515954) (lf 2483101701)) (node (lf 319523) (lf 8265123213309972791320) (lf 319523) (lf 319523)) (node (lf 133605361377491) (lf 129755190755336) (lf 133605361377491) (lf 133605361377491)) (node (lf 9150697582724241866934) (lf 1044912086343319560) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 1140973575) (lf 11677491246) (lf 909834883042984004) (lf 1140973575)) (node (lf 11289920815357227327522) (lf 131953610063926) (lf 11289920815357227327522) (lf 11289920815357227327522)) (node (lf 68725987057749) (lf 105013293318164) (lf 68725987057749) (lf 68725987057749)) (node (lf 2056415) (lf 118760543928328) (lf 2056415) (lf 2056415))) (node (node (lf 1677910035) (lf 105564055699520) (lf 1677910035) (lf 1677910035)) (node (lf 12953559227) (lf 1116988373153153070) (lf 12953559227) (lf 12953559227)) (node (lf 7986815079) (lf 882810541734133802) (lf 7986815079) (lf 7986815079)) (node (lf 3359007) (lf 1044953870201847820) (lf 3359007) (lf 3359007))) (node (node (lf 85837127537679366701088780) (lf 9150449830861283524624) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 40136939708425) (lf 138546787287112) (lf 40136939708425) (lf 40136939708425)) (node (lf 16040943823) (lf 1062957271447494724) (lf 16040943823) (lf 16040943823)) (node (lf 3440975) (lf 1044932977064558628) (lf 3440975) (lf 3440975)))) (node (node (node (lf 2617434119) (lf 13087408144) (lf 118759872757816) (lf 2617434119)) (node (lf 11745419399) (lf 136349911810076) (lf 11745419399) (lf 11745419399)) (node (lf 47834326425623) (lf 122604942196748) (lf 47834326425623) (lf 47834326425623)) (node (lf 1153058410315186392) (lf 111055640756232) (lf 1153058410315186392) (lf 1153058410315186392))) (node (node (lf 18143082815497) (lf 13825761358) (lf 945864779573641286) (lf 18143082815497)) (node (lf 31339772698647) (lf 123158187999296) (lf 31339772698647) (lf 31339772698647)) (node (lf 1827023) (lf 103360468844580) (lf 1827023) (lf 1827023)) (node (lf 8657969217) (lf 666609713080860684) (lf 8657969217) (lf 8657969217))) (node (node (lf 14429905047) (lf 1080977173353726030) (lf 14429905047) (lf 14429905047)) (node (lf 1581247) (lf 9298086854736732602422) (lf 1581247) (lf 1581247)) (node (lf 62129454243913) (lf 891810589130145842) (lf 62129454243913) (lf 62129454243913)) (node (lf 3195179) (lf 7231925398996240449556) (lf 3195179) (lf 3195179))) (node (node (lf 270363) (lf 8264843990133075312664) (lf 270363) (lf 270363)) (node (lf 13893197963) (lf 1117015860944044116) (lf 13893197963) (lf 13893197963)) (node (lf 16175194345) (lf 1062958370959122502) (lf 16175194345) (lf 16175194345)) (node (lf 3539287) (lf 1044942872669356068) (lf 3539287) (lf 3539287)))) (node (node (node (lf 9740205143286557491204) (lf 878297595049787416) (lf 115454895603768) (lf 9740205143286557491204)) (node (lf 1053944579064422562) (lf 927827290380369948) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 136904298930391) (lf 76972190040076) (lf 136904298930391) (lf 136904298930391)) (node (lf 68727732019261) (lf 882803388063301640) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 5570256915) (lf 16644595832) (lf 1044950569250947154) (lf 5570256915)) (node (lf 9076653868811560468630) (lf 131955220676686) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 942183) (lf 14967046180) (lf 942183) (lf 942183)) (node (lf 3285391) (lf 7453250294686092181516) (lf 3285391) (lf 3285391))) (node (node (lf 87971199107220) (lf 1080983770423492698) (lf 87971199107220) (lf 87971199107220)) (node (lf 614467) (lf 9298167921729048674362) (lf 614467) (lf 614467)) (node (lf 7449960523) (lf 14967046200) (lf 7449960523) (lf 7449960523)) (node (lf 3277113) (lf 8707709960891962720276) (lf 3277113) (lf 3277113))) (node (node (lf 1269911) (lf 6715398552731947221016) (lf 1269911) (lf 1269911)) (node (lf 61028197556295) (lf 122605478772744) (lf 61028197556295) (lf 61028197556295)) (node (lf 2056435) (lf 122610043732050) (lf 2056435) (lf 2056435)) (node (lf 3514795) (lf 846767993437749286) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 1204359) (lf 3252619) (lf 8560181056392919564330) (lf 1204359)) (node (lf 6510092321) (lf 83568521445400) (lf 6510092321) (lf 6510092321)) (node (lf 50033618231379) (lf 115461539381256) (lf 50033618231379) (lf 50033618231379)) (node (lf 8121147447) (lf 1062977068226936936) (lf 8121147447) (lf 8121147447))) (node (node (lf 15944059559941) (lf 864780749122306076) (lf 1044953873423073340) (lf 15944059559941)) (node (lf 1433745) (lf 117659421818926) (lf 1433745) (lf 1433745)) (node (lf 138003407855771) (lf 1004410478975811604) (lf 138003407855771) (lf 138003407855771)) (node (lf 1007711) (lf 103360267517960) (lf 1007711) (lf 1007711))) (node (node (lf 10182981044251920580612) (lf 1008913531129298998) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 138001260044443) (lf 138554572243056) (lf 138001260044443) (lf 138001260044443)) (node (lf 7047258181) (lf 909832139229970470) (lf 7047258181) (lf 7047258181)) (node (lf 3293461) (lf 972885281047347212) (lf 3293461) (lf 3293461))) (node (node (lf 14698111115) (lf 113259361976336) (lf 14698111115) (lf 14698111115)) (node (lf 98531217785703672605851654) (lf 9150593972437638709312) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16980484331) (lf 945863680263340100) (lf 16980484331) (lf 16980484331)) (node (lf 3162439) (lf 8560235087493820203028) (lf 3162439) (lf 3162439)))) (node (node (node (lf 4630618117) (lf 3383707) (lf 7748515314347014651954) (lf 4630618117)) (node (lf 1400995) (lf 9298167903037351002136) (lf 1400995) (lf 1400995)) (node (lf 1089988771729391762) (lf 666609717040283660) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 1693423836756623464) (lf 846758097832804360) (lf 1693423836756623464) (lf 1693423836756623464))) (node (node (lf 5301985295) (lf 13087719478) (lf 945863680062013508) (lf 5301985295)) (node (lf 12282388627) (lf 12482838586) (lf 12282388627) (lf 12282388627)) (node (lf 12839492374438441861204) (lf 1044916484390510612) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 2023615) (lf 111056849027080) (lf 2023615) (lf 2023615))) (node (node (lf 3691175955) (lf 113262784528456) (lf 3691175955) (lf 3691175955)) (node (lf 16980091067) (lf 9150422830154240180278) (lf 16980091067) (lf 16980091067)) (node (lf 6912794663) (lf 909820589593149482) (lf 6912794663) (lf 6912794663)) (node (lf 3522847) (lf 8707908114877520871436) (lf 3522847) (lf 3522847))) (node (node (lf 103914386186389) (lf 1008885487811330064) (lf 103914386186389) (lf 103914386186389)) (node (lf 1477237857281687560) (lf 1117015860944044104) (lf 1477237857281687560) (lf 1477237857281687560)) (node (lf 16040714415) (lf 945864779774967878) (lf 16040714415) (lf 16040714415)) (node (lf 3162451) (lf 14495973412) (lf 3162451) (lf 3162451)))) (node (node (node (lf 11208417415) (lf 878304191582781456) (lf 945863679390810168) (lf 11208417415)) (node (lf 8486322024707295297670) (lf 819740899725983772) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 12618104422856248573974) (lf 891817738975625228) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 8255135803) (lf 127550328438792) (lf 8255135803) (lf 8255135803))) (node (node (lf 1224996691971768328) (lf 1597524) (lf 1062968272603676742) (lf 1224996691971768328)) (node (lf 65424633258007) (lf 13825065032) (lf 65424633258007) (lf 65424633258007)) (node (lf 12987084341976450695200) (lf 122608700391460) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 17249050849) (lf 7305577262904345001996) (lf 17249050849) (lf 17249050849))) (node (node (lf 31337759301653) (lf 123158389325908) (lf 31337759301653) (lf 31337759301653)) (node (lf 1581121) (lf 8265105215404137693238) (lf 1581121) (lf 1581121)) (node (lf 13282160193960349040712) (lf 118760075051058) (lf 13282160193960349040712) (lf 13282160193960349040712)) (node (lf 3408175) (lf 891794094777892884) (lf 3408175) (lf 3408175))) (node (node (lf 221207) (lf 100065759117336) (lf 221207) (lf 221207)) (node (lf 8634058124478159274122) (lf 8855446081551400173658) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16175177961) (lf 118760813355082) (lf 16175177961) (lf 16175177961)) (node (lf 3539291) (lf 108857825738788) (lf 3539291) (lf 3539291)))) (node (node (node (lf 2885787659) (lf 864780748853870616) (lf 127550328897592) (lf 2885787659)) (node (lf 1433647) (lf 927827290783072284) (lf 1433647) (lf 1433647)) (node (lf 136354476007638) (lf 1044957718492545036) (lf 136354476007638) (lf 136354476007638)) (node (lf 14020102025499227422780) (lf 1044932977064558600) (lf 14020102025499227422780) (lf 14020102025499227422780))) (node (node (lf 12013707411) (lf 878304193596047406) (lf 1062977069904658536) (lf 12013707411)) (node (lf 66524816023577) (lf 14630469716) (lf 66524816023577) (lf 66524816023577)) (node (lf 1925349) (lf 127556167467044) (lf 1925349) (lf 1925349)) (node (lf 3178761) (lf 801717703244398604) (lf 3178761) (lf 3178761))) (node (node (lf 118757994471574) (lf 1135030264486920288) (lf 118757994471574) (lf 118757994471574)) (node (lf 1663171) (lf 1008911876090298432) (lf 1663171) (lf 1663171)) (node (lf 15906726091) (lf 129755190755384) (lf 15906726091) (lf 15906726091)) (node (lf 3506491) (lf 972885281584218132) (lf 3506491) (lf 3506491))) (node (node (lf 1237135) (lf 9150368770466037219352) (lf 1237135) (lf 1237135)) (node (lf 13893198023) (lf 105014500835336) (lf 13893198023) (lf 13893198023)) (node (lf 16577880243) (lf 1044950569250971730) (lf 16577880243) (lf 16577880243)) (node (lf 3309923) (lf 972885282792177702) (lf 3309923) (lf 3309923)))))) (node (node (node (node (node (lf 90119) (lf 3178861) (lf 945849385739550762) (lf 90119)) (node (lf 8191210140627507527822) (lf 8264961083723387158552) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 8781650092016033906830) (lf 122607492284424) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 2040051) (lf 14496292956) (lf 2040051) (lf 2040051))) (node (node (lf 9597722763) (lf 963877532842246168) (lf 972885284268572732) (lf 9597722763)) (node (lf 11142328850567594852366) (lf 1008892084881096732) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 136354476007576) (lf 122605478903828) (lf 136354476007576) (lf 136354476007576)) (node (lf 16980598973) (lf 111055640920072) (lf 16980598973) (lf 16980598973))) (node (node (lf 14161240211) (lf 981891932828155950) (lf 14161240211) (lf 14161240211)) (node (lf 1531963) (lf 123159664394326) (lf 1531963) (lf 1531963)) (node (lf 1990887) (lf 129757338239012) (lf 1990887) (lf 1990887)) (node (lf 3195149) (lf 891789696731381772) (lf 3195149) (lf 3195149))) (node (node (lf 6107144219) (lf 7084234350616960499728) (lf 6107144219) (lf 6107144219)) (node (lf 11953940565910847266882) (lf 8265069192104676802624) (lf 11953940565910847266882) (lf 11953940565910847266882)) (node (lf 16846250155) (lf 1004418178241675324) (lf 16846250155) (lf 16846250155)) (node (lf 3440961) (lf 7748524305053594992660) (lf 3440961) (lf 3440961)))) (node (node (node (lf 1597579) (lf 3539321) (lf 8560235099588448108586) (lf 1597579)) (node (lf 10805780625) (lf 8043708241229526974488) (lf 10805780625) (lf 10805780625)) (node (lf 63227623530515) (lf 14967046152) (lf 63227623530515) (lf 63227623530515)) (node (lf 16712130775) (lf 76969572139016) (lf 16712130775) (lf 16712130775))) (node (node (lf 1206980094371930116) (lf 981891931620196380) (lf 7748524331441874059332) (lf 1206980094371930116)) (node (lf 1974465) (lf 102266795671606) (lf 1974465) (lf 1974465)) (node (lf 9224371956382669815962) (lf 1004413777510744084) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 2105595) (lf 945863679390810120) (lf 2105595) (lf 2105595))) (node (node (lf 10537312403) (lf 107214866645050) (lf 10537312403) (lf 10537312403)) (node (lf 9224227823600260169882) (lf 9150404811357684154414) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 15906709733) (lf 122610043371558) (lf 15906709733) (lf 15906709733)) (node (lf 3490073) (lf 891789698207891468) (lf 3490073) (lf 3490073))) (node (node (lf 51129237069845) (lf 131951059927056) (lf 51129237069845) (lf 51129237069845)) (node (lf 127008023044231) (lf 1008919572671742024) (lf 127008023044231) (lf 127008023044231)) (node (lf 7584211023) (lf 107758515617860) (lf 7584211023) (lf 7584211023)) (node (lf 3162443) (lf 1044916484390486036) (lf 3162443) (lf 3162443)))) (node (node (node (lf 13221601413) (lf 1597475) (lf 972886383109128242) (lf 13221601413)) (node (lf 1315106069256880132) (lf 10469572636) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 46734814781461) (lf 860278797688422412) (lf 46734814781461) (lf 46734814781461)) (node (lf 16712130793) (lf 81370034634760) (lf 16712130793) (lf 16712130793))) (node (node (lf 13892706443) (lf 12886237248) (lf 1062968272469459012) (lf 13892706443)) (node (lf 12685041813) (lf 136351925076026) (lf 12685041813) (lf 12685041813)) (node (lf 794719) (lf 122606686879780) (lf 794719) (lf 794719)) (node (lf 8658067569) (lf 1044950569250865160) (lf 8658067569) (lf 8658067569))) (node (node (lf 10268893319) (lf 123158389325896) (lf 10268893319) (lf 10268893319)) (node (lf 16980091037) (lf 8043645207327418089526) (lf 16980091037) (lf 16980091037)) (node (lf 16040911047) (lf 122606955757610) (lf 16040911047) (lf 16040911047)) (node (lf 3309861) (lf 945837291111481364) (lf 3309861) (lf 3309861))) (node (node (lf 103914386137229) (lf 85772107743256) (lf 103914386137229) (lf 103914386137229)) (node (lf 12175328519692063694914) (lf 8265105228598277226574) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 13577380161132323242088) (lf 108864469696582) (lf 13577380161132323242088) (lf 13577380161132323242088)) (node (lf 3391829) (lf 103360267517988) (lf 3391829) (lf 3391829)))) (node (node (node (lf 40133315338247) (lf 981891930814890000) (lf 118760543928376) (lf 40133315338247)) (node (lf 58827831894059) (lf 864776895194464284) (lf 58827831894059) (lf 58827831894059)) (node (lf 119311441649815) (lf 945860934504169484) (lf 119311441649815) (lf 119311441649815)) (node (lf 16846315739) (lf 882798990016725000) (lf 16846315739) (lf 16846315739))) (node (node (lf 1319057) (lf 15033720928) (lf 118760812544074) (lf 1319057)) (node (lf 93696104730988573316399126) (lf 16107044936) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 1153045214564909216) (lf 111057050353700) (lf 1153045214564909216) (lf 1153045214564909216)) (node (lf 17248952513) (lf 882782497342259212) (lf 17248952513) (lf 17248952513))) (node (node (lf 31338296188937) (lf 1008923977362178134) (lf 31338296188937) (lf 31338296188937)) (node (lf 11806492703664705568800) (lf 864793388674187322) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 16712016101) (lf 1062954527366152242) (lf 16712016101) (lf 16712016101)) (node (lf 3162419) (lf 1062930883168108564) (lf 3162419) (lf 3162419))) (node (node (lf 778255) (lf 10201235480) (lf 778255) (lf 778255)) (node (lf 15906463885) (lf 122608700391487) (lf 15906463885) (lf 15906463885)) (node (lf 2105585) (lf 122609103241290) (lf 2105585) (lf 2105585)) (node (lf 3342685) (lf 14496268324) (lf 3342685) (lf 3342685))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3375473) (lf 7305793452179133595690) (lf 77978150488493595035746308)) (node (lf 4362346525) (lf 864774696171208728) (lf 4362346525) (lf 4362346525)) (node (lf 16175079631) (lf 122608700391432) (lf 16175079631) (lf 16175079631)) (node (lf 2040037) (lf 129756869156972) (lf 2040037) (lf 2040037))) (node (node (lf 11476787339) (lf 10469269532) (lf 972886383780216892) (lf 11476787339)) (node (lf 16040452267) (lf 9298167905236374257692) (lf 16040452267) (lf 16040452267)) (node (lf 67626072694811) (lf 765693306889125908) (lf 67626072694811) (lf 67626072694811)) (node (lf 1153060609606910140) (lf 127550328602632) (lf 1153060609606910140) (lf 1153060609606910140))) (node (node (lf 46730922074131) (lf 837769597188259894) (lf 46730922074131) (lf 46730922074131)) (node (lf 67623924949035) (lf 123159932829786) (lf 67623924949035) (lf 67623924949035)) (node (lf 1925315) (lf 105014500982822) (lf 1925315) (lf 1925315)) (node (lf 3375377) (lf 1062926485121597452) (lf 3375377) (lf 3375377))) (node (node (lf 10537361555) (lf 7084252365015470014480) (lf 10537361555) (lf 10537361555)) (node (lf 11953940565910645915652) (lf 1135012667535818816) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 68727060930661) (lf 891820491177246788) (lf 68727060930661) (lf 68727060930661)) (node (lf 3547567) (lf 8707754996888236507156) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1089541) (lf 3391869) (lf 1044928579018391594) (lf 1089541)) (node (lf 15101075617) (lf 981868287690965016) (lf 15101075617) (lf 15101075617)) (node (lf 102157552558725185994768402) (lf 127556167467016) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 16577781975) (lf 945832893064773640) (lf 16577781975) (lf 16577781975))) (node (node (lf 702640716170477700) (lf 1135014318951071772) (lf 8707755023276515573828) (lf 702640716170477700)) (node (lf 1466419) (lf 12214501430) (lf 1466419) (lf 1466419)) (node (lf 68725718605909) (lf 118760074805268) (lf 68725718605909) (lf 68725718605909)) (node (lf 2105535) (lf 1062957271447273480) (lf 2105535) (lf 2105535))) (node (node (lf 10537312389) (lf 1008913531397734458) (lf 10537312389) (lf 10537312389)) (node (lf 68723570860061) (lf 9150449847353957941294) (lf 68723570860061) (lf 68723570860061)) (node (lf 1876165) (lf 1044957720237375526) (lf 1876165) (lf 1876165)) (node (lf 3473693) (lf 8560199054298754662412) (lf 3473693) (lf 3473693))) (node (node (lf 51129237020685) (lf 9150404794865009737744) (lf 51129237020685) (lf 51129237020685)) (node (lf 1035945575395639430) (lf 119852807913544) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 16175194343) (lf 1044957722250641476) (lf 16175194343) (lf 16175194343)) (node (lf 3293515) (lf 909820588183601188) (lf 3293515) (lf 3293515)))) (node (node (node (lf 1006706695) (lf 878285499884830736) (lf 8707908135768241799218) (lf 1006706695)) (node (lf 10847144907794593103878) (lf 119857237147676) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 1531274456545656852) (lf 860285394758287372) (lf 1531274456545656852) (lf 1531274456545656852)) (node (lf 17249018073) (lf 103358119837704) (lf 17249018073) (lf 17249018073))) (node (node (lf 7600842263877932630150) (lf 1335368) (lf 972888583474593862) (lf 7600842263877932630150)) (node (lf 12617924756) (lf 12885590080) (lf 12617924756) (lf 12617924756)) (node (lf 1843423) (lf 122607492284452) (lf 1843423) (lf 1843423)) (node (lf 8658034785) (lf 127550328897544) (lf 8658034785) (lf 8658034785))) (node (node (lf 14429642899) (lf 963883583041880142) (lf 14429642899) (lf 14429642899)) (node (lf 516155) (lf 927841584434233398) (lf 516155) (lf 516155)) (node (lf 15503777959) (lf 882803389875388466) (lf 15503777959) (lf 15503777959)) (node (lf 3227943) (lf 765693304271880212) (lf 3227943) (lf 3227943))) (node (node (lf 846764701413228684) (lf 7600761203478323494936) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 99740291233317385788735498) (lf 1008926169741606996) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1657395039200706664) (lf 1044943972181205062) (lf 1657395039200706664) (lf 1657395039200706664)) (node (lf 3424599) (lf 945863679390810148) (lf 3424599) (lf 3424599)))) (node (node (node (lf 40133852274697) (lf 10939990040) (lf 118760812396600) (lf 40133852274697)) (node (lf 102816082649227) (lf 8265006121918684200988) (lf 102816082649227) (lf 102816082649227)) (node (lf 9076798002144061571222) (lf 118756651819020) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 16846119099) (lf 93464662720520) (lf 16846119099) (lf 16846119099))) (node (node (lf 5570207763) (lf 16107044931) (lf 8707908148962381332554) (lf 5570207763)) (node (lf 1107989974220161190) (lf 117661569302606) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 827459) (lf 122609640030244) (lf 827459) (lf 827459)) (node (lf 3187075) (lf 6936723446222775697420) (lf 3187075) (lf 3187075))) (node (node (lf 10330428900450345598984) (lf 1008926174237950042) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 1597507) (lf 8265069188806141919290) (lf 1597507) (lf 1597507)) (node (lf 8255283307) (lf 122608834625592) (lf 8255283307) (lf 8255283307)) (node (lf 3424567) (lf 972880883537641492) (lf 3424567) (lf 3424567))) (node (node (lf 1319055) (lf 131951596797976) (lf 1319055) (lf 1319055)) (node (lf 15906414733) (lf 76972189384712) (lf 15906414733) (lf 15906414733)) (node (lf 8255332403) (lf 1062960569982378058) (lf 8255332403) (lf 8255332403)) (node (lf 3440993) (lf 129749620588580) (lf 3440993) (lf 3440993))))) (node (node (node (node (lf 1335429) (lf 3482023) (lf 8560172049193664806954) (lf 1335429)) (node (lf 6509830169) (lf 8855301930079440338968) (lf 6509830169) (lf 6509830169)) (node (lf 1974417) (lf 111063492804616) (lf 1974417) (lf 1974417)) (node (lf 8121147507) (lf 127558314950748) (lf 8121147507) (lf 8121147507))) (node (node (lf 7453250302387237781643) (lf 878297595318222876) (lf 945859282015502396) (lf 7453250302387237781643)) (node (lf 131403384971431) (lf 11677532206) (lf 131403384971431) (lf 131403384971431)) (node (lf 104576584825608357357895706) (lf 882786895388991508) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 1056863) (lf 909830483788398600) (lf 1056863) (lf 1056863))) (node (node (lf 46731190509573) (lf 107214598209590) (lf 46731190509573) (lf 46731190509573)) (node (lf 138001394393259) (lf 136354475212896) (lf 138001394393259) (lf 138001394393259)) (node (lf 8929278100447367282850) (lf 1004410480183771174) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3522833) (lf 8707709956493916209164) (lf 3522833) (lf 3522833))) (node (node (lf 12550627475) (lf 102264245534736) (lf 12550627475) (lf 12550627475)) (node (lf 43435608825863) (lf 8855419045659984740416) (lf 43435608825863) (lf 43435608825863)) (node (lf 1639378441399517284) (lf 909834883244310596) (lf 1639378441399517284) (lf 1639378441399517284)) (node (lf 3260741) (lf 8707773011286746021908) (lf 3260741) (lf 3260741)))) (node (node (node (lf 4630585349) (lf 3506557) (lf 882803388063350834) (lf 4630585349)) (node (lf 352291) (lf 9298140881439586730008) (lf 352291) (lf 352291)) (node (lf 120410953375891) (lf 129749620613128) (lf 120410953375891) (lf 120410953375891)) (node (lf 2039929) (lf 1062926485121237000) (lf 2039929) (lf 2039929))) (node (node (lf 3154255887) (lf 13087653934) (lf 8560199085085080240196) (lf 3154255887)) (node (lf 11289920813158002606098) (lf 136351656640566) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 53332555767837) (lf 81370236551188) (lf 53332555767837) (lf 53332555767837)) (node (lf 2056383) (lf 108857825738760) (lf 2056383) (lf 2056383))) (node (node (lf 1677910023) (lf 107215269298240) (lf 1677910023) (lf 1677910023)) (node (lf 106115557187741) (lf 8265069182209072152622) (lf 106115557187741) (lf 106115557187741)) (node (lf 7047274567) (lf 882798991828877354) (lf 7047274567) (lf 7047274567)) (node (lf 3440927) (lf 1062968268711362572) (lf 3440927) (lf 3440927))) (node (node (lf 85837127663781805736280084) (lf 79170474934288) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 57729259986953) (lf 1008926169741606984) (lf 57729259986953) (lf 57729259986953)) (node (lf 16040943791) (lf 1062972120760156228) (lf 16040943791) (lf 16040943791)) (node (lf 3457359) (lf 103358120001572) (lf 3457359) (lf 3457359)))) (node (node (node (lf 4765048839) (lf 878297594512916496) (lf 103360267518008) (lf 4765048839)) (node (lf 15503581351) (lf 138548935098396) (lf 15503581351) (lf 15503581351)) (node (lf 12618104422856248672326) (lf 882810539720867852) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 2056315) (lf 115454224138248) (lf 2056315) (lf 2056315))) (node (node (lf 1224988445433233416) (lf 13825065027) (lf 8560235114981610897478) (lf 1224988445433233416)) (node (lf 65424767508503) (lf 131954281152576) (lf 65424767508503) (lf 65424767508503)) (node (lf 1843297) (lf 122608163455012) (lf 1843297) (lf 1843297)) (node (lf 8657838145) (lf 666609714423037964) (lf 8657838145) (lf 8657838145))) (node (node (lf 7896026202252887867526) (lf 1135020368882270286) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 1564859) (lf 981884780365381686) (lf 1564859) (lf 1564859)) (node (lf 66528037642341) (lf 1004411580500721714) (lf 66528037642341) (lf 66528037642341)) (node (lf 3244331) (lf 8707664924895688933396) (lf 3244331) (lf 3244331))) (node (node (lf 270359) (lf 9150287705672744402968) (lf 270359) (lf 270359)) (node (lf 15772377291) (lf 1135030259721961556) (lf 15772377291) (lf 15772377291)) (node (lf 16175194345) (lf 1062972120894373958) (lf 16175194345) (lf 16175194345)) (node (lf 3359067) (lf 1062957271447273508) (lf 3359067) (lf 3359067)))) (node (node (node (lf 9740205143287027277828) (lf 878301993096364056) (lf 14496268344) (lf 9740205143287027277828)) (node (lf 1053937981793255562) (lf 85767544700956) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 123709622509721) (lf 122604942491660) (lf 123709622509721) (lf 123709622509721)) (node (lf 68726792364093) (lf 891810587452260360) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 5570453523) (lf 16912769148) (lf 8707908153360427843666) (lf 5570453523)) (node (lf 35737953558553) (lf 136353267253326) (lf 35737953558553) (lf 35737953558553)) (node (lf 942187) (lf 12818546724) (lf 942187) (lf 942187)) (node (lf 3293443) (lf 972870987395973132) (lf 3293443) (lf 3293443))) (node (node (lf 972865490711134356) (lf 1135026965952036954) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 680003) (lf 927847081589669952) (lf 680003) (lf 680003)) (node (lf 7181262891) (lf 12818546744) (lf 7181262891) (lf 7181262891)) (node (lf 3359035) (lf 7305793440084505690132) (lf 3359035) (lf 3359035))) (node (node (lf 1269903) (lf 7084333434206809341976) (lf 1269903) (lf 1269903)) (node (lf 43435743043599) (lf 12818087944) (lf 43435743043599) (lf 43435743043599)) (node (lf 1990867) (lf 115461539463250) (lf 1990867) (lf 1990867)) (node (lf 3539297) (lf 118758396330022) (lf 3539297) (lf 3539297))))) (node (node (node (node (lf 1335431) (lf 3375481) (lf 972888581595545642) (lf 1335431)) (node (lf 10805813401) (lf 1008889885857742872) (lf 10805813401) (lf 10805813401)) (node (lf 63227757764691) (lf 115455096930312) (lf 63227757764691) (lf 63227757764691)) (node (lf 7986896951) (lf 1062977062656868447) (lf 7986896951) (lf 7986896951))) (node (node (lf 9887580933094851559428) (lf 107212853280796) (lf 1044938474623041596) (lf 9887580933094851559428)) (node (lf 1974447) (lf 123156980039726) (lf 1974447) (lf 1974447)) (node (lf 1126021967331868874) (lf 891817739512496148) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 974959) (lf 1044938474622779400) (lf 974959) (lf 974959))) (node (node (lf 10182981046450943836164) (lf 1080971125167358006) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 7010609527555859234970) (lf 138555109113976) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 7047258149) (lf 909818390569893926) (lf 7047258149) (lf 7047258149)) (node (lf 3326229) (lf 882782498953134092) (lf 3326229) (lf 3326229))) (node (node (lf 14698373275) (lf 9664364560) (lf 14698373275) (lf 14698373275)) (node (lf 98531217821732469624815622) (lf 9298167925027583557696) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16980517101) (lf 1004418178778546244) (lf 16980517101) (lf 16980517101)) (node (lf 3211591) (lf 8707809040083765051412) (lf 3211591) (lf 3211591)))) (node (node (node (lf 2483200005) (lf 3408255) (lf 972885283597484082) (lf 2483200005)) (node (lf 1466531) (lf 95667980976156) (lf 1466531) (lf 1466531)) (node (lf 1089990970752647314) (lf 1004384090159480844) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 1693423836756623416) (lf 882786895388639240) (lf 1693423836756623416) (lf 1693423836756623416))) (node (node (lf 9731956871) (lf 12483584058) (lf 8560235113882099269700) (lf 9731956871)) (node (lf 16308953267) (lf 113262180548666) (lf 16308953267) (lf 16308953267)) (node (lf 12839366271999406669852) (lf 1044957719029415956) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 1958111) (lf 1044946171204288520) (lf 1958111) (lf 1958111))) (node (node (lf 5838659603) (lf 10939433032) (lf 5838659603) (lf 5838659603)) (node (lf 139100906021021) (lf 9297996782744185028662) (lf 139100906021021) (lf 139100906021021)) (node (lf 16040927463) (lf 1004418177033715754) (lf 16040927463) (lf 16040927463)) (node (lf 3178789) (lf 81367618846740) (lf 3178789) (lf 3178789))) (node (node (lf 103914386186381) (lf 1134986279256752144) (lf 103914386186381) (lf 103914386186381)) (node (lf 1477237857281671176) (lf 1135030259721961544) (lf 1477237857281671176) (lf 1477237857281671176)) (node (lf 8855513644349823500462) (lf 1004418178912763974) (lf 8855513644349823500462) (lf 8855513644349823500462)) (node (lf 3227987) (lf 6174474276) (lf 3227987) (lf 3227987)))) (node (node (node (lf 13355901063) (lf 107212047974416) (lf 118760409694264) (lf 13355901063)) (node (lf 1908903) (lf 9150404801462079504412) (lf 1908903) (lf 1908903)) (node (lf 119311441748167) (lf 891789698409218060) (lf 119311441748167) (lf 119311441748167)) (node (lf 16980599027) (lf 91263223513096) (lf 16980599027) (lf 16980599027))) (node (node (lf 9731956877) (lf 14362632278) (lf 1044943972181180486) (lf 9731956877)) (node (lf 65424633159703) (lf 688200) (lf 65424633159703) (lf 65424633159703)) (node (lf 12987084341976450695200) (lf 108864469516324) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 17249050817) (lf 972858892767887372) (lf 17249050817) (lf 17249050817))) (node (node (lf 31337759301641) (lf 131952334995540) (lf 31337759301641) (lf 31337759301641)) (node (lf 11806208975238779568160) (lf 8265123229802647207990) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 13282196222757368004680) (lf 105015306584114) (lf 13282196222757368004680) (lf 13282196222757368004680)) (node (lf 3440943) (lf 909808493555810324) (lf 3440943) (lf 3440943))) (node (node (lf 221199) (lf 102264782405656) (lf 221199) (lf 221199)) (node (lf 1663173) (lf 9150593986731289870426) (lf 1663173) (lf 1663173)) (node (lf 17248952557) (lf 118760812568650) (lf 17248952557) (lf 17248952557)) (node (lf 3178845) (lf 1044943972181000228) (lf 3178845) (lf 3178845)))) (node (node (node (lf 5033271307) (lf 107212584845336) (lf 129749620588600) (lf 5033271307)) (node (lf 25841409253391) (lf 7896134290838605381660) (lf 25841409253391) (lf 25841409253391)) (node (lf 123159866687640) (lf 1062954524816015372) (lf 123159866687640) (lf 123159866687640)) (node (lf 114852675792889672121417788) (lf 1062947375842476040) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 14161191059) (lf 107214061240366) (lf 1062977062656868444) (lf 14161191059)) (node (lf 1405158271937331224) (lf 15033172052) (lf 1405158271937331224) (lf 1405158271937331224)) (node (lf 1990885) (lf 127550328922148) (lf 1990885) (lf 1990885)) (node (lf 3211529) (lf 6936777489418304241676) (lf 3211529) (lf 3211529))) (node (node (lf 118757994471572) (lf 1117024662070427760) (lf 118757994471572) (lf 118757994471572)) (node (lf 1728707) (lf 1116998268757803072) (lf 1728707) (lf 1728707)) (node (lf 15906726059) (lf 882810542942093372) (lf 15906726059) (lf 15906726059)) (node (lf 3277117) (lf 882786896999645204) (lf 3277117) (lf 3277117))) (node (node (lf 1564823) (lf 9297942723055982067736) (lf 1564823) (lf 1564823)) (node (lf 16040714443) (lf 91265840758792) (lf 16040714443) (lf 16040714443)) (node (lf 16846315731) (lf 1044957723190165586) (lf 16846315731) (lf 16846315731)) (node (lf 3342691) (lf 972886382303821862) (lf 3342691) (lf 3342691)))))))
set_option maxRecDepth 524288 in
private def p30739 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x86c26f516b8dae45aa8ccc5772331461e3019186a407148c1245165869e4592900c52b072144d61ab913485330d6c14c440789aa101a139c23d04e509de11e827684eb08f413a449f89a2127a1eec37d07b90bbe1ac82ee85e70d6417942f586b20bd221cc37f08710c9e1ab832686430d5c190431f86ae0c7a12ec23b04b909e611e8278852b023c14a444186fe110221dc37f08750ebe1bd83ae88e7134c239447189a611c2237c4d308dd0bb61ac82ec85e30d6417842c5847e0b1213dc23d04f50eb61bd83ac87530dec1d443ab86f60eaa21fc37f087d11ae269846a88db134c236436d86aa0db2273c4cf09cd129e26884a68947134425144a189a21282252c4d109490ec61bd83b0a3970dfc8e551b1847a46c28a0c4d3228145261ac9148a3170adc8c5811ea3ff05b48fec7ef0e47208c39151fb896a47ba8fcc04107191f4e3fa87d28edf208c3b743b180c2153c1d840c9847e199432f82c4818b0324062802c871b0dc41c651f786b218a40a482f0a3eb131c36b84dca3e70cac8f9443d86fe10f28f9c4b723dd47c60c281b683af1b3c2658fd3083a1f5c3ec883d10621fac3e684dd03ae116a399c78f0e6547be10e91da9fa7062c32e841d09293f3e33283209e8f3d1c7e78f43088a3f4a270c4c709c147b626984cf08f947ae8628fa3089243e28f4c35902920bb28f3c211096e479626386cf09ba18f48f1c7ef1043208c41051e1898e084425b84dca3bf477c8f081b10366388a8f0ce47035a38ca8efce3d1c5206bc74e51dd851609d221ec603021210f28edc4c70dae13748b683648927061c20e8492a3b30df42c485168c970114325432386ae0c8a8ebc1eb03ea05d28eac1f3040205d28e9d1c5043e07d40e651d181fe10fa8e7c4d3099e12028e6c6ab0af21a3a8e5c4d109a610e28e4c54d0a921b0a15bc239056d471e2238ea8a38b087c0ba51c386fe03fc21e5097888e425a7f2c66506453d1e7f28f4708863d2a7f2c449088e3f920e9c6db03a5470636f836ca37f0dfc21e51bd8a6e014c2af8075100b2014380c7e90e0146ee113817ca3730d54114834306d944a62e6875ba2521d6a8dbc0b7051146d6110833f23650c961ab8324a367064c0e751b18b12025413c51a7a34e46aa8d7c51d0abd46b62dd85b70a2d0e261b88388a35708dc03e826ca1b7436c86283b72151436e1dc83b521b546a61dc851d0719469e3a98704a34b1ac43538654a3471b1c33e51a1829611ba8cfc03d232d46760f5919b83ea05da8ccc237010a09b28cbc521071d1e663f48798a32b07ac0fa817c8e3b1fa438e45e38bc6175c361471f8f021c7a8c9c5050a0e19c23fdc3550dd208bc1b6475789961ecc3db883d102e1c3c3e880d903ae1172389c6df0d1d187e10d86d3098e16a41a980b7060e1fac3f8883d102e1cd43ad883b0e2620548c8828901b2036c2e585cd04c614e4028807d006215cc28d826d0eb21d5c3f4881d0dee1fec3a7800f09f2094409e861f03d21a940c08657064946462d48353016e0a1a8c7c6cb06c5137e26386d309bd46362918573046e01f4124826b0ea61cfa8c5c17f0e3146268bb86d90d851d9e042826a82ff20a43b3417b82f607b40bf518782121102171c35105c5461637f8792a2d70d348b55183806e0e2a8c0c83d0eb545fe26384df036a1fb4396c8310e5945f6114917b829605f28bcd1290f6545de330865f0a2d45d62c085bea2e7077c06c51718cc61a3a8b7c5a90b9945b63c587f38fea1fca8b5c21d06cd45a60a49167845205f28b2c65d03160c420e9c5ad0d8507460e881eb03a5455627c91550b2d091e28f8246a2c7440c8b0c07322bf1d0437fc82b0dfd1be637c852920f145761ef905ea2b720243a151598dde1e428abc4f922ab201c41487f8848708cc1214249846600ec12451538ae2164a8a8c5730b25452e05781bb0382081a404c81d10111be628c852f1f7a417c1b8804322a2452c3a386f90f320e2a8a5cfbd0a5e417c021914aa2a314bc82f83b91d15453e3cc86f9229b1d1c881514b8a32440a8a4c63302aa0bc28a3c73f22051e9e3d388290f2145160d780a4a2871e9c414873e848b00f411b852504894506319815508dd44fe10881e909ba1cd441e87eaa27b1d1438dc80d0e3544ee3d388290e0944e6323864d0d85209632186538e4e1fd4412464b811602ba2ccc56b0c96194c36145958b3213ac2ca51378ae2165a89ac66d064144ce045828b04ed44c607d80f9040d44be26a85bd080d44b60a48174a2571a942e6883b225320f4407479d90521e9a377c6ef0f3944863ce882910011d4e41487529007052c10347c18ae615c480846f58dea1f02378c6f110051dae37a876a8f3f1bc43cf402f806e00d4018802f22423b9c1c8c3790721449e3d38829100d449636385cc8e9b20ac3a647af8df21eba3aac74d10561d52891c6cd0c7d4486773852b1dd91d2e414874a8ed31da488fc81d0ead447606e911b8fe2446640b8712a22f053c0a9802ca22b05440a6802ca227051c0a2802ca223198c0ca84a2a21f02dc06d510d8eee20f44164365869a0d9214ac23b052a09ca885d05f088641ca884c1ed03ea073a883c1ef03ee073a882c3b307723ad2881c2330489440602c805d040d3b568809103006200d476a5103a20238e401d8e22a20300cc01c803f1c49) (ReplayFast.packedGroup 6 0x6c40d98edea61f4c3458984ad14ad4c3625584b9149d4c2e0aa8472a61312ac4ec53078cb2463a982c61b0c7d49de09c9276a607041c0818206a4ef1b3c10b9276a60312cc1e652ff86ae064c10352fd832a0f5c25252b380de4aca97dc22323814be61298298a5ef15ac13052f581164bce2bf8276a447087491152f1844a46ca954c73d25514bbe88d80d8a5db4aac06c526d843649b406d52eb80a20942974c06f02dd4b9e2c382789083084442052d3a5a606da972c3f925c71edc3f852e19032172a96fc15508e14b760a58470a4af495c902518f8d92463a96dc37f06fa128296cc19d094949fe93f87b4a5af1cd43dd52d5828618847e95209a412036a0dcc73303714b4e398877ca5a3092c40e52cf8e461ca2966c7330cf94b2e02280aea5931c343cd52c784da01443acc6f70eb14b163788792a5871adc347529b86ae4a6a960c7230f0e0d9a91ec6632479493613b82730b1249320dac11303694afe3ec87ec8923107424852bd86ca06e495dc7310f154ae605c80d8a56f49c41c6528b830a4a2a95ac18f032200b2945c32f25154ace09c816ea56306540e752af839a4ab62fb91c2a557446439b52a9901e172a953c21b09c14a9635486b10d1d4a8e2cb92a18e1a202a94fc62b0d854a762d583f8a53719a419185fd8bfa1b0a94cc5ab050d4a5e2af92958de21d02949c66d064949161989244a4b30834420832f24b14a4605b80d8a51f1b24902528d8662498a945c65b06254a262bf8274a50f14bc1c8480389a6200a942c6cb06ca19fc941c80d0f094a060948123005949fe3e7845ca4fb11dc8bd527b80de036a383c6f10e0d484690885caa4f3086c037927789c247f40b752758b52493e36a924ea4e71c8c38852718e921e6a937c06f01ba49b688d84e0a4d74604387526983fa05d2933c22b09cd499605e83faa4c7083c25c91daa4c319bc253525f822605b292ec39524b718840a1845ca4b3196c25c86c924af1fb4406867ca4ab0524178521f8b4e487a929c0b907f60edc2e6525186ca48a406c524fa45e484c2e5524d833e1292399c733107148ae8c0877724560a1a8dec1b9237a0362925c14905e549261e884a0a48f09dc19352458d960d92921c195094949062a783aea47f196424b523d87a2129291dc5232473480c91bd15b0b2d48d68c08286a4670f44918c19f0cde12922e7c113036d17262e786950b9148be107922d8daa0d92915c69b062548a638a878aa44f087436b8365244b1e2c3f984e0a4471b5c1b252218fe61d8a90fc0b907f1487688c80daa43720542e652198cc6129290bc5a7242b0e541fd52138f1a206a908d20b09c11c9e393878aa41f0e542e6917907f548360c38659083a1252905c7f310311c5e38b80daa4131ecc38752078b560a228eec0db0e2e17328ded1190e5d46de37a8796a353196424a519783fa05f28c7d2050cfe20343f6518389be45fe88d80daa2c700548df514b8156072a89fc73d0fd544ce37b8738a23b447426f4fd383d21fe2422c0d90b961c5e38b881a908702e406d48418d9212e4902461f86ae187a41fc045229520f6263913e83af186c0eb483b876e46f2418c21122fd20be01a91628927132424944dd8d9e1372415c4c91fa520a601b91a883a719840e948238476477240ec353236d205e1a6918e8feb0dc48cb47e986e2460a3b3c5770ecd091e11982468f7308f489942b384720aca120c23304810d9e1a68366850f0d4c1434269846e09a2136c23704d909ae11b826a879f0dd41e7478f8432443a1ccc37307310e7e1b9839e85cb0d441724251846a0942127c235049d0a261a9828885070d4c14143cb86ea0f2a173c35105cd0b861a882e0850b0d4c14242b984720ae215ac23905690d8e1a6836286c30d341b0435f869a0d7a1c5c37107150e1e1b88386871f0dc41c7439b86e60e6a1cec37307390e861b983a088670ddc219442f86ee10ba24bc4c9092d0fe626683f88923132424847358f1e1cd23c6c78f0f191dc63c787708ecb1e3c3b247178f1e1c5a0f4c7f503d11cc63fa87308f031fd43dc47158fea1c52393c7f50e4d003e3c0800e8e931e043a4470d8f021c32381c7810e051bde3f486f68fcb1fa43f2470b8fd21c2a40ac81710291ede40b87b68ec3205c3b047c990461f223e7c8230f9d1e9641187a4901b20c441747d990621f623e3c8310f8d1de641887788e7b20f439e46fb907a1bea3ebc83d0fad1f2e41e87ca8f6720f43d94777907a1dda3b6c83d0ed91f8e40687e28eff20343bf4775901a1dd20c6c81d03191f8640e87e08f5720743d54709903a1c223b9c82b0ee513e641484f88ddb20a437647bd90521ef2352c8410d491ffe42286a48ffb20fc35247f990861a9239ec83b0d4913e63fc84f88e771ffc27c47398ffa13e20f4c73b03d11cde39c81e88e6b1cf40f447298e6e07a237dc73503d10636394818c801f1bec00746f78dee003a379c6f3001d1bb6376800e86230d3c1884313869e0c4a24ac4c90929115e265845688b7132c22d44598996116222ec4cb08b90fee26683fa87930dd41e443cd86ea0f321e3c375078d10c61bb8430a40b131c26e44d9898e136226dc4c709b547d610e91f49f9f0d5c7e751c186aa47028e6c6b32399468626991a0a3b308f48ec4fe586ae3f928dac0ab236947461bf91d089bf)) (q (ReplayFast.packedGroup 6 0x1d0437887470e0214dc1db80530aba170463c80729a631d0c40487470e161cfc3ce80f307be30bc37e83ef0a3e30a460b8d21a26e15c46904c7981a24cf2591cc79185e1bf41f7851f17fa344c1ac835b06aa374c29b8c35076e014c9c191030dde1d1c3a0839d0e021bc4039855f0aba1b342d3939716462ca417c8d7c98f30fa4079cc79185e1bf41f7851f04662ff4689834b1a62440c39f87470e821bbc38087990de2337c5f48d8f18ae4f249e283730a6e4e4c9d5839f00e6157c109813b0dda034c07980f70e6a1f5498c4d31985e304637e83ef0a3e440c61786fd07de147c5fe8d130e8e1e646088c0a98f330bc63c8c0b091b0fbc5fe8d131b1e14dc5f480990dfa147c1a583b700a6440c39f87470dde1e74380839f073a4e4c0398213027602e41f683e31b6636546d292ed0ae2123404183cc98f330bc37e83ef0a3e440c37e83ef0a3e2ff468987470f323046608838a985f1bf401a803b0086302c1f58bec87df34c46178c7907de35246d58cdf0f361d2489486fc9a930fac63c43ef8dfa34c49cf852307de387263ccd3118f238746a48d3107d24e7a6a4cd3118f2387437e8c2f006a440c69887470f32337c1f48daa99bf1bf401a8dcc98f334c463c86fd185e00d42918cdf1a9237a403f93b90e7e1d1c3a1879d0e1620241e680a50b2e12cc7094dcd9b9a0e2a9dcc6fd274b148c894c035220535266988cdf0dfa31e42918c2f006a4e046a4910300fa1cfc3a387430ea61c2c404826b0142164c2cb85a90d8e44a440e4cdf8ae615c46a493811bd11bf666f86fd17ee00c46204cfd86124d8266fc6fd2772337a37ec6fd274a337e1f58cd8968f14dc2ae46fda78e310468193a519b234c467e8bfd1a26337c9e58cc90ae60f7c67281f90d6e129467b807d046e146c29b835906aa2fdc6688053076e4f3437e87051002201c9c993510abe44dc17e82fb09662d1a9e6c3730dde13e4376839f0bd210ac0748451088233aa9e5d3a117f94f2660580531b1d4f1e9d283e919b14f1660583b71b1d4f0e0088390a74b34c467e851d17fa344c608838b0f261bc43cd870306b20d5466f8bf719a2014c29b933f27264e9417e8b409b9b34c45fe8d1307720ed46e653c18bee46fa9dfc677188d4ef617b8994a777440c938d27107154ee6021803717ed4ede5a082fb16fd4ed6286827aa76719442b553b186ae0d649d7c5f905894eb68c2838ca75701f403f8d35270236529d4c037071a461403953a78bb615aa9d2c0370f361e4c38186f100ea0bec8d753a385f60bf455453a186ae0d641ad8cc584ea3314139539fa73e147c28e8cd8a73f36ac2928cfc8edf1dbc394539d81ee1bb29cdc35706b203f4162539982764c14329c65302d94e5e99a875b10394e562248cf6a71f010c9c79102a727014c03a5391807e0594992538f8e821bc499f538da70a440a9c5c05302ca01d2608c3b3077230429c4c08b04f54e1e03e80a0a70b0edc3a387990fd14e0e01a873f048d4e061ab835b26ff162404a827aa68f1e6c980c749048d4a5e01a82469a63097c5fe4d298aee0f2a64fcc5d193e06bc6e34d258a3e4a5c1234d1d899a02f40f44985930a0be44c34d198dee1d1a689c35906b6342e2a7806104b9342601f8165268d3316282801b04b9311e291910322b644da5fecbfd1a2634a46628d0b188e00ec68c873f0e8e1d0c3ce870b10120fa41ef8d311a3a148c68491371a4301fc98080a49a3333146858c4717fa344c90183e91a61342e5fe83eb1a2532261ad83550bc203941564bfd998a010c2928d291a1632249bf84431a4a34842fb933b1a32440c3a3879907160ed45fe537f998a4df60218525229f453c1c7537b8e92440a9bcc59310161d2412152bba57606da9bbc07f26e31d1c38580a4a6df04ac2434d0fa56e440a1ccc5370731342e9b88d0b198a00fc6878d290892344c9b787470e3a04640d783eb188d4dd6042857707994dce03f80a49a1f343c0b28bfc96e70cac1988b72a6e3342c662803f17fa4dbc3a3871d023a0594687536fa65e3312590c799071d2aee1978aba93ef2c8417d89f6a6db0d1c522536b8bee184a685c0ef01da3484685936986ae0d649b3c1090c060b129b2c04924014d3e40485969a1315cc9a78d08a6c709049a5d34b01414d86001800504da1da415c535fa4061d0c40485230b254d761ad835526b717941565359901e17329abc35706b64d229aacad905ee2ada9a9c35706b64a22950d2a101494d4603e80a4a69f0d5c1ad856d0ae209ec04a8d1ca69b0c248d5c57323554d2e3848742a693022c1395347823a44f41235345876e14dc029839ea68700fc08e9341a27a440a99fc3b30a6e46ba99ec35b06aa0ab299dc45f23854ce62a183aea66f17dc8e853358b52172a999c34f0cb61cf2998c76d0f05494636a8601843249422fec6010bf94cbe01f8240a65b08ac0a584e70d5211c2995c61b0c794a7605e929ca5cb086c05c92e509c14ca60558221039d4c9e05c87d10f961edc3f583fb0d2a4a9a992c07522bf457c8815323833e19bc25152578d92495a990c6e3263948a69148366a63f061432d8310a63b0894273531b8dae4a9a95cc21b25710b96310814305c94c6609d861b08b54c5e88a802d057a0bc298ac5a70b951cbe40a872ea4ef0bec93b531385f604e430e82e4a623) (ReplayFast.packedGroup 6 0x324e29c92ea990714dc1db855e8e9b1d348814c538e3e0472627c633261530ee19f92f0985300ec01a8e2a8ed703dc15c8c3b22050ace3b584ed04861cfc3a9817f05651dae15a93610ed61d141204c11a36e0e3a5f6d10304a21d363a6874085670ad415984f7001a09b2246c6d106c62cf431f43ef891a13bc1ab835518520fbc6a68c57193200fc0768bed189e1cfc8818523273e36cc3468c1101560d22627c0f30e9605fc15b84f504a201446054c3b82fe1cfa5f6c4ef167f353407982d31ad50fbe614848d09de03cc021852507de313c61d80ed167e314a5a2d2450df61e0a59fc2d322061cfc3a5817f056e13d4128805117d90fbe9be83ef168a324a1f7d37d0a4a010c59f83ef190611242218cbb195232bc29485f70ca2184c339868d198232362b98c89a46e440a641d37d167e0fbc19480f306ae0d641aa8cb5088e384c6fb8e050a5217dc3288613068e35dc1698aa71552290455b830d041e1b4495e4c7f88160ab2639c20f25792cfe9ab8b3f1919319e9a0811e986b03dc61a4c418a4a318a61ac5f1086130a627782ce86070b4c1814b458892357a59fc4491a852cf63c6882696771b4431f882715931e341b34a058da20d9a37ec331159112362778cd919a2310437e8a05091a2d141ab8355038e0d22502cccd01e60b4c1ab835919a64d5c6648309154d12365028ccd01e60b4c6148b3b19a633341ab8359059e183459e8b3f061212346644c29859a2d12502cb45140a333407982d3167e2cea5fbc4fd16b714343094b598ae6165a59fcd030d6e1abc0fc80ff0bee10fc67b84a52702332459f82cd0d1d2cfe1ab8359059a334c33b8309167d281631b8a05168b4e546414a05999a03cc1698a05167733ac2218cf6940b14b4022848d199203cc12581ff0d6e0d5c10181f906b20dfc07f85f7087e184c34684a519a602341848cf1121e4cec031802c8dfb333407982d318821bf42768521140a340a52ec48b086128162468cc906ae0d54502830919a61a341a482cd0346320c0768041231528161ab835916751bf666680f305a60d5c1ac83550dfa320c5028b4516760bf45ac82cd0c1a334c1968b5a940b320c07982d306ae0d641aa8b45140a2cec166812b19a60cac52e46fd999a03b402086fd023a1c6c3cb838e8dfb05945fb44efa6d21bf42778cd9188233ac16582c9190631342238c891906334c9ab8cc91a0615cc020835706aa0e3c3cd87950e3e202408f859706622d9e1978b66983b1d2c12744ef8dfa4da41ab835919b217e416282cb01d233ac64184470082148427780f3046a0b246698c411a0612346648c1d0e320f9c67280850dda01445fb4c1d823e06c467b46fda6d21bf42928d9b059635ac64c803f189a4cbc3a3871d183a11146d24c1d823a059460546fda6d20fbc1658c290086307437e8c67187603bc2238c5322061d1c38e811d02ca2fb237ec6fd1869318e02191028dfb4da460184470df930d665d8c1119820d6c1aa9357055a32342e0857326f130761658c1d01ca30ea60ec0f3186a0344614804326d2440c3a38701182e300c2238c1c989b03a49d84c3581ca314a617c527274d30a616583ef1b5632649ae80d1007e03cc6b591030e8e1c046058c1780a205940384c1186b60d542ee82ac93eb0be417e89f49807010c8a74bfd8bca15aa5f4c55304892c8e9a3882896432c843a346fd889237da246c35706b615fc9c443ef8aa609ee079824584960982079c6fd07de147c591803504f603cc12387470f32337c2468c5681e709ec59180f30dfa0fbc28f8bfd1a262fa460893811806354c6a68d33270a0912601cbe918220f849c0827b0dfa2c8c01a83ef0a3e08cc5fe8d1326d2091c39f87470dde1e6466f8d8f27924f149d58db31b3634d41b98537073e1bdc2b98c02982309ec37e8b23006a0fbc28f8d9507724d1c3f44be984f61bf4591803501e60fbc28f8bfd1a2601fc5f48c111aa64e346a64c1186ea09ec37e8b23006a0fbc28f823317fa344c9b482470e7e1d1c377879919be363c9e493c51b66366c29b839f0dda15c4601c42b09f12fa603f837504f61bf4591803501e60fbc28f823317fa344c1a5858d048e1cfc3a387410dde1c043cc86f119be35346c78be927924f149b48537073e0e749c986ed00e615742af8d9b027e169c1fb821301ea1b340f492e084f71bf4591803501e60fbc28f83e907d60f7c13d8d67189e35646af857100fe440c39f87470e861e7438588091a6109ee1ef83eb07d21bf4591803507de08cc5fe8d1306ae0d641ad9369048e1cfc3a3879d0e1617e49cd82c501d2008c00e825d0a0a09ec6088c0306ea01fc37b80a500a6327a601c6fd07d20fac1ef9369164600d41f78bfd048e1cfc3ce835706b217e4162802306b6007412e850504f630449cd87470e1634ec6f18c031945304663f8c6718c631cc6268571010a3522591cc2f16464da41f786fd048e1cfc3ce8c1107d60f7c61a8d21183a2fb460b8c291afb01fc6a4c48b079934862b88c16986b30441f48c34980706bc9a84b23980603ce07983eb164531e62c98c5da6f6202a591cb2301e630bc37e83ef0a3e2ff468983df220631e439f87470e8631746dc8dc70f3a1c2c4048d209a630f3405284b3226d31e65918c2f0dfa0fbc28f910318f234c45f64c798dfa30bc1f7851f2206))) (q (q (ReplayFast.packedGroup 6 0x154c08681ab19c6312c4e98159180200d488187470e02305468d8077077232fa03bc4cf09aa01d403b804d01a2097414f8418982b134c26a83a89803134c26a8c150762300265fc3eb197d344626984d51ade0ec46884c4b89a613546254df78086343a671c4d309aa338a6f8c08b04ed352e2218da2990f1c0c3d14c3f80860e2a5facc87035630fc1c48d4b17ea147c0219271048d375e02193ba97eb2fd46eb852f193937b626884d5011a0f726ebcbf5193a363e02383909a970fac64e4ccb84364472630cdf10916380a517c1ab07da31841f48c5a835706ac1f08a2e98bb06cc0524a2f98ba28bc6434c5d98ba28bc0d58d590712332c67d8d4b07be33726a5c57300fa146c1b8803d1abe33bc221919f0f221e6c3ca87bd0e1a202416580a50b2e333c2598c349a7f12cc25c8bce99234b148d74c5d9a0e28be0d583891bee317428f8a2f0076440c3a3879907160f7c6db4a2f945e375c1db8c3898bb32441c485730076147c26784d518ba164c2e091030e8e1c2c6c7938698bb00ec28f8c5c992306ac6ac8df7071232446ac83df1a8e352c01d851f1a7237b43a38799071e110c6af8d3e9bdb00ec6f64df787c206aa15ac17f056937b628d91029bb70ee43f44dd38afe09e2671c5390a6e331e66383b119c5371610e86d706ce45b48fa4d8da556036a216c6ed085a13e25fac3b917e9356e00a839087f34b5c1fc4d27817249b265fc4d309aa14e429b8ca79a2e0ec46c94387984e014c29b83b30a3a133c26a838701a24ea25e8c4d309aa349c1d88dc4950b34ac1d88dca83570e246538c33035636a428e803d185a0ee41c5879b0e92440c67d4575859635820d5cd5b00fe06ac542857508863634607803100fe029422187050e161e743a38d7d09d6440c66e45759aee367c28e803d1b1a15d2542c07f1aee122c2588d9f0a3a00f42bac0a50e1a1e6c1c583b9184106ae04c83f11ab601fc6bb81ab0916367c28e803d071e1e6c38680a5034606cc2598d870d1a2f4a261c57f0b4506ae04c83f10a5a356c03f8d770aea367c28e803d071e1e443cb879d0fc60f342b681ab098619cc65f4575813207cc0fd84d10aea0b340e78d8303662a122bac4d10132356c0f981fb0a3a00f41c787910f3a35f40d58ded150906ae6ad8575099e13445e7809907e216340d181ab09722f4c2cf8bd11b5f1b4c9084d5b9aee376c6f38d990a3a00f4221838f0f221ef46d78dd3186a0b2c6ad4dd39bce35dc6ed84431be2374c2678bb10772306a6e9cde7013207cc0fd84ab095a374c5448ded859a073a6e9c09903e607ec34681cf149536be04c858d07e1363626784d11b19329e6bb809903e607ec65c8ca7039636bc6564dd1a3aa274a6d7c48b099e134457e8a4f1b1b12dc5874d7b8a3e09226b2c48b186934be1849198997f17842d14c53a6a24b243fa43f5842e0fd436986c90b210e261c48159099e134c23f8e0c93a7133c269847e8f7f478c321443b8f4e1fd21c4cd2f1bfe385c21d8ded0916274c6d7844307121bd461a8d6518a60b2c65f46f58ae21efc37a87ab0f2e0f3400187f498a7274c6d78e171a5e37fc2218389008203bc6294d2f9c2e0e244e98daf09a613441bf91871aca357c65f8041089203b4629cc530fe931f62b8848b078d274e4e991d5186714bc5abc04907210e261c48c7d07da38821c4ce21087637b410084d30d76134426a8e1707d236bc01e8d771bfe122c6808443197e35ec6198389076a37441d88d2f05e60b2c5ab82d31ac90e266bb8dff07121e443de82cb186a3592680c09903e607ec268810d035e072c24584451509115628684408877134c26884551bfe135468083dd004610ea629cc530f35340622a8dff0a1a472a22ac45507c631f25e9c4cf09a22a245e984ad17ad115622a8d009ab3134426a8a3d812a16241ee445587c238846e9837708aa110c70b4455a33e1e6c1fbc74924050fd622a845307ee0fd47e94a37803602ba519d2830cf5274626784d113a128c626984d11ab128be26984d109aa0ea41d5850500360f72509c2f105e60afc505c25b0a2d274e70b84cf09a2282c50989d3145e28d425c8a36945f12b42598a3c9427133c2698a1293a328bc51884ad13a1282e70b86b50d5a133c26981f303f6384c6c6836d039a0b2c1918a0b142718346fb4a0b89a228cc5098a0b065a28da709c4cf09a20d1c5198a35146e12d45174a33899e28cc51e84af146128ce25584a9146537de2408e0c9bd302f494c4de38b3e10626e9c3df1b5d37366d283669b8f1b4c26f8db9a41617326d5c7090de5369690d87889b1f034420c4d67a50619f26afc4d309a2359a630cd5f18c231f26bbc5f72395359e07f843a9ab30dfc8c34c619ab214741c5879b0e92440c6224c4b98c20ec46254d5f808631126acc3b917e1354e36e931c9a9312ac5424d438cde067c1924a0986620cbc50445ef8bde196c15c4d3380c24902698c4c7096a13748f1863e9a430cf47f249d393a64c244ea4d138dc219521c3c51d083217041c38d03a58a157267bd303237d33ae02b824e99cb13dc2184cdf8e164532669c663093d334614592f2999b06b46334cc987e6328a660c07f014103d61bb80f500f61bb265dc487196a1b843614cb5890e189c23f4ca9851609da651c07f193d0e7629b83b700a60e7264fc5710795) (ReplayFast.packedGroup 6 0x450e8a183cca35f07740db519fa1023a441dc9064a317085c68e47bf8d9e1efa882c19f064d209630e88251a1d388636882151c412cf61b18b3d0c853b2e76591051d5106360c686f2a30f017c23383aea30b10fc239515f8c3a04e47e9514f8d9e453610b84e0946f004451b424f8eaa093a89fc40300c20eb289bc47725b9447672c8fd1076a3f6a888cae905fa2b2a710d31326620d8a70ec2f913b9385e0198e509c270e5422e4e0d876e0ee48574e098cba44fa701c023015d1efe3df84e09bff094c1794df784a6492a053c61d0c85028e0538003014537d601b80731bdb46143f44de1a3c613826edc193064536fe41088129b6f1fc440a85c69b270a5c2df4d039a060e2a6b7c11f001a02926abc09104ed352e4c68997065e26aa442c035110934c629193788ed717c43b54cf79aee33da695c21324dd0e36254838c98bb01f462e4ccd80763332691c6c51a61347625593069a2f16a49cb4d118a3a4e3a687c213256528ee29f8a3a8f2708443c94d0d8a5a34321c3c445070d058628e81609a0f00f41c74d018a4244da677c34326d933a61a98d1c99cb08649484cdd8436476a66bc4b12419124e258849289bb131c26e4c3f8a4a30fa443c151110d30a60218c28999f11dc9964cc7865e4c7a653c34125f531c6107924498d708949584c67845649f262ac371233d20a61b888288ecf08dc3b34c4b8dbe46e2622c4d1222130e628e8dda980714942248c02984301f460dc57304d5303e31992de980f14fc2a086c285c718741714bfba40a4b8c1fd4bf5832a128a5f8d0d921a6122c8674be78a1214042b54a5d8cce29725f2c05f07552c8e0fa81ed039529760ca8435094528ee2bc85270a2d28be2a383ac93a7016c103488784b20bca1fac0ed07e922168af8070904f08540b64793895a4812381c885110e145a2f6c4b71f41157620e84b11f3513e62d380b90f161e2438a8781102a494c06d44c58b6a145a247c0b90b4e0fea215c22f0dd2139a214c5f90c25107e04582788763088c1b6438d90564afc26d41ab85f20bdc51d4161876647e203bc07702c235dc1c68c711bea154c0d58e091a020f7c6f0438d87d605821c3c0ef14b905861d8855300ee05841c68bf51abe37d47048d4b070d0e7e19481c8871b05845918077070e0ec20b0c0771b45020e077934280ef154c0b0838d00ee36dc517838d02c2337428f8d771b3e2c8c077808318b60e7c1fac03f18cd0e7e0d78da8810705841c6807707da36da03bc161071a337428f82331aee367c1d8837300ee020c59180ef007e440c39f839f1a72107c62d83e31b3202141fa441f82c20e3403b83b106e6337428f808316460e7c69c803f1aee367c881873f01de08cc03e83f58dda014c607439f807e35dc6cf91030e8e1c7439f82331ab236642b884f90be2354401f8d771b3e03bc1648d83023e06c46d440838a3e08cc6bb8d9f17ce154c0d58c5b07c636646078035048e014c1db857106e601dc26784c509a21cfc3a387430dde13e43808809073a0e7c20f85ed085610a49c986f7179e020c1fa438d93a614bc2a98b5717e905860b08c07071a0ec428e8553006e123c0d5938d1889123e01b83b10766147459193ad27150e361d883b30a3a154c5f88bfb035600e41c64161980e0ec41d9851d0aa605840218c55071a06aa229c52d0afe34321c6cb231a1d05866038c4507620ecc03b851d0aa606ac01c8b23071a1e4c378855f0aba1b343cd87030f221ef43778c1b01de13145f28bfb00a60e749c9839f2752169c0ad816108a64c1405c881f104e1cd439e848f0bda10c260dcc071aee31ac2a981ab00720ec41d9851d16460e343cd874900723082603c3b1076614746bb8c0718362c8c020838d0f361d24610d10319dd306e28e855317ea357c677804322064e146104c07980e0ec41d9851d18722c8c02080ef071a1e443cd87bd0e3e1d2408f91031a0e0f9c60d4c398766147426784d30aa628bc683804322064e3c3a386370e0212040ac93931871306e6748cfb183635941648cce983733ec0d88cd6980f0ec460383b30a3a37dc60d803717f5306e1d9851d00ee0e343cd87930e061bc42af8637239e05649c98bfa980f0ec42a98b2317ea301c01b804317f5301e1d9851d06e601dc60d8c4b0dde301c27c823304720b2c6674c07876601dc20f85f1073e014c1658c0698971e441c54c1b8a3a15b42b88ded19d2440c9c28c1a9803122c6728d7c964704346e88d771c1211146fa46bb80664e2a220cd77021a11146e88df487630ec426984d5198d0ec62a9844117ea0ec46af86ba87630ddc22085530356312c1d883eb194d0ec622083b1180200d45914d0981ca192a653c4d309aa329a1d8c55317ea134c26a8d5f0d7634241d88d111b26110c6e54d118aa606ac1f58c4a9a13154c5fa8d5f0d7606ac6258045250e345c2218d2a8883134c26a84411aee1aec22384451b960ec468b8c158a5e4f0c1d544419a1203bc07684410d76180c60a4d09980234246884d1b8a3e342400493908883134c26880e901de110435d4d0d8d1a168a671c03f2205305626984d5182932fe07682b697a300fc08e40778a6e14e403b8bd0982b355c1d88d0c80ef01dc4e9c10d1ba11aee26984d51a460ec46df407780ee154c1658bf480ef374410086bb05e214e429b84e90a62)) (q (ReplayFast.packedGroup 6 0x5144a2a840d227e45d42df856d1f62509ca29940aa8b3504c1304a0385f2280aa27cf371fd640b6766902d00624d8a7d8d4551f62513c91c80531e49515e28d852121893ec677494531f6151567188e6d28a7337c84680311cb1502e7d8940b203d5146291851b1fd10a5e14b93fea89f148c417544da22605f2503ca2f140e007421f540b8ae248e259ec60d2815180e3018b3ca6c701f49b1540b85520a74a05944b881a5032a24c03f1c7d51162919102a8174a8c154829d0d7e105407282610a925114096840d281645d4a23c39107e15116113941aa5471054243508d8ae601f495180a09f973a848518fcb211a4d1e01b9347187150f617c8dc4a81f50f45654a5f94be503aa21d35513c151063698db89b4b1b546d2922ea87f4b8c94e543d948e0cac55e543b88fa4652a0dc17502f6052c23e4b4385f62d0a70ed3551c3a27c24ebc33d0649194e17d8652939327244eb540fa836503a9ebd3d714a5272617e89c8a8734a642ad8db896c7156c2e64a078d72151c9d39410835706ac5b182fd140d444688889e2a86f147c66f54218daa0d9a5b0c5251bad01b6036816e94732d8417b8a389e530ed479446c1842e36ba2f6c1130bd906d610581b48d7f0aa414e85790d821acc35f86ab081a0d8c9e994210b7e28eca1b5225a44a45aa9c7d38f14a150de8e48260a86b484c91653d786562b129c7c32b1585284e8d78a12941746bc0aa91e3271e282a5bacfcf27ae3f92532c6d50b95297ea0d8215041e2752399c733065a0cc4532473396ea0cac547467f8cb60614399867e93af297c17b89d696c706ac5b154298d7250a2a19c0bd17f550c61da8f1ca85f07d40fe8097222550b602b82508b9f12ec2e7542b83da139a9fac47702f12da632c8b6894db12ac536520d843a138259ec109087d26d609591c4935f0aec9fa8322935b187417c8b3c9317015c90649859316261417e82fb1359262e4da898b05ee26ba5fdc6c917f550a62019136a84f3c941db8f34a84b4a5412149c9939a0be44e45423a0ce41e41d9905ea843142c28885be96d729bc5b5832f173d2dc61958b7085c304e41704b3d8da22cf205fc0bf00c5507e029882ea83b014c0288ffea83708741088217139950664439316a82f430c7649415876a436284ed09d210e0ee474d54138a524f22a08c5470751054605f815100c5502e27d940a9733007c00d801104b244540314a7394e612b45cc4bbd9fb639641db8fe8943f287c17e8bbc97530bf45d4540f942a082c537540d8d821acc35f86ab180e4f24a05c4fd0b7d4f4e28493d2a7f71b0435986bf0d564feaa04c55b1d9e501e86f83b5219150160448087040d500e02380aea803004400980cea1b7016c1d6445d8c360e5486d845ca7ff160c13b53fd8122081a9fdd1c904b94f7e88993df00594fe609591d2a7ef0aec69093f583ea0bc29f9c3b91c614fc60118130a7d30bec9f44ce9831633a29f7c13305e938262638e090f254fb6256818710794fae2c18274a7d31b1410581130ca5497e105925e8edb0cec1618dda85c70b8c3b6881f0c7d4f9e109806f07754f9646988cf0a2d0eee1ca813b24ca1ed439187a50f9e05ac1dd844708b14f8e1ca84e125c649929f0c01f07594f7e0928174a7bb02dc54c43638a0e14342df416d841605b41b153db8226085419884bb102e05b63c3878b0e461cc40b646538272187432953d986fe0dec62788e09aaf0c846ab8322a7af066c13b53d1a7a20bd29a0c4bb26814f5623a8c0ea7a7143c2df53d183ea0c9a9e7c2171a454f362bc85a2a797064c19d82bb064546be11d823f05dd05b68d7816c905b4ccc32d832f105a19f23fec7d90ff94b4e25d8cc7065e061496953c98a7e15aa262c5b909894f1e529833116394f16362863e89b712dc08984db23fb47f40b553c39efa3e241da8e44a7770bdc55c53b984aa018a15fc253057d4ec62ad80a6a75b0dfc1bd88e1189e22f29d4c04502610afe15f82eea74f11bc235815307594e7e56582f715554e6e1bf837b08d54d569d19354809f013c039539790de21cc28b539591e623d428b48e991ce23a428b538f857e0bc2053c2f9014d4e3615f9254a3ff085c08991ff23c14e2e7ef83b51fa9191605c927e8c8319143498640a713065421f5385832a072a9c1c65b0cf94dee0678206a6f308444c752dd88e24b74235536d83ea11ca9b0c0bd24ff050c93f53418cfa1cce39981b6a4ff0e54310927ea65b085c5fd531f866229426d5cdab0149194e329863ea63b1b3c270530b80460074067530985764522983c15505e94bc60a1845a990f014c9a28c8700e54b8636484b5240949fe93f83faa5bf107422d52dd829e10fa96bc13b25554b2615d8d20a58b0aec69081f505e94af609c82e2a567129424f8199237d4aae1ca861b08b94a6636984e0a52304e40b652838da6136286dc1e307f53b2e86d8eca9f9b0ee41db8fcca4e314dc692526f80860e3a929d13102ad49166f89032a483187417d8642a43704141035211952a0bf44ed520d8a7a0e82905c19f032e10fa8fcc43f08dd43461db90d0a2c300d494b83b700a645828f1c15505e5476e23a8654983b307439f51d59e7a38dc1db8f2aa1c73b4c86683b521c533ae29e8cea99bf00ec66f9386a39f00ec66f80a2a3973e3c1db8faaa3733b3486383b521b9) (ReplayFast.packedGroup 6 0xb248a4419d8a860ea20ccc19d033119ee41c867a992b362c6c084491929531ea5a862b094906e60dc867ca98b14bc30954c3888637f2a60c5290ad50f6ea5a851707b61292a5ec19f24c210f4a5e54bf833e52f63378322a97708a41b6483990721e341b24b9b86624b3251cca3917354e9e28185150c254b3625d92cd0b9d449e29486128c570df42969126833306640164435886a18ac9d3482585f62092a5cc663094d49860cf9260a96f0d0c1b654b58cce19ac28b54b3802e00a409853f180264fc2a58c5410c56145a001c4cd0992000aa57d4ab035e1eb43f184bea24f15f428b45d38ba61b0a1e7c4cd099202142bb83ce8b2315c41e391270b2148de00e8130879315cc91b40038f421bbc3d587910792000c1c554ab899a1324a5554ad803a46fa1e3c4cd099215c41e34399899a132c1cc54ab80fe0f228dbd1b7085d52a60d784be885f132426580ef085d529e1e4879d0fbd52963779344a947014c1cd41898ea6020413681890dd952862f882b6a93f110c9be44f78ae20f3215ac4792901048605e812085670b4c12082b30e7e13dc15a549d8c0a182c262549b86b218a43614da5841e16a436a80b722de20646d2871503d206a4672538b80c2526a880d10104b93f368079017076e399a729ce531f9a4e2aa4dc54f0759394e72e8e510766394a973c62f08e14a2e18b92e68bf717fc2fd86c2a21b1b1432d928b221a19f2a4cc5f50be61b0a903c127025e03126bac0bd240d35c66ba8d71040d0c4e36b8312a92f1fcc95354958a4e15aa311c6250c46145aa49c36703c61e1c39192e8a583086417b92c11a1d52463729224a45308649144dbf9b7e2d8aa47c149045647dc1658178a91b086405c86d50b4e4772914d22901b5522e30d8b3aa913208431f52e984264ba2393c7272841063636992a680f701ec0c654878d9a4a9c3f787f11042205431e94858d3e17328b5c2fd22d5520e234805f075d52063138470a8ff011c900547b825e02b40e854398a961b0a9dcc0bd24fd4bde603856aa41f1b8c23d84e6824704a4091835b018a081c0c89280a33b08ec14c49ada3620a62300d19d08ee11ec97b835b0c02104c11284cf081251ec4d6947d024605c4094920f018a081c0c89439277200b2a3ecb23136951ee300812b068e0742a3cc21928a5467611286010256467297bd2f7082610ac20a82ac80b7016c1d554778b522d8a8ced19d03954bde20a92f6a8e308641b24d679ace0d9297bc41325ee0ab2a32c55b265716a4a32932aa8bb086436a93d389f20d923adc5a905121d6c5b152f789c6489293fc5a90b961d6c1444b638d9a2d8a55bcae9161649fc55b41218b564a740908288935b0df41bc850f0a02168c1f846018826089426780ad015202aca38847b08ee18041aa86e9053610241b68337068a071c0df89ad0a12143c010851327a64b6c33880cf0d86081c0a4863497b7169c366855b0b9a204c40c87cf17b549464108710a42b156ca2e49ad935a05d289ed08521320ee474c49ada41e444a3abc03f220644f408c4601899e104c05680a9015651c423d82ad02560d6c23b8099044a18043ab93f891eb432422290be8eaf0ca40df8207028a05240a394690eae483c88988cb10aa23d445e82190ab626b2907c23b24291d5e47888ed2225180605881f7019a07341948757134e2b5c57a860115cd1d5e3ab8999133626a44d0899d0daa156c2d3920e8eaf494456c8ad115962b3430d8756a42b142c28192f697b71e0422e4b5b8a5a2d6c2d146018172086430080d90d2a1b443878bdb0f664852a3ac5f7087151ce283856a8eaf0e543ab54718826089421584e71aa61b8ca3853e18a164f82a38c6ab015602a4056812b02f207f4a379113047a08ec14c82aca8df140428986128eaf1d5c90b546d8b4e514aa35c0b924a151a646788d30059519e27d85050b455176a2e85cca8cb36fc2e654638b4e1912a1cd4111a660ea45f283ab0a0a016c97f827905312fb617b8beca44b0d041d84d1986861fea3bcc6cd28710c4e10e922483ab1d748c087790f060c4c0ea922c82431e043b1411b8ac215948bb407780ee0e22041c525088e020a002c121000a046a39cc23300a2109e68c8240801f0ddc1e587b10f5e003c2138738a07b03bc076903ca86f14fc9d94b6b86f650da5b2ca6916ca0cbc5c547338e662daaa30c6d30d922e82a2fcb9f09662e52a2ecdbf0c79305e0198c1683af12a40eb45498b061522a05c5252815275e33289d6857f18b415f52bd85f64af2932c5ab24c94e36316938c8edb19a43b6545b8cc6490a8f1c63323c54bf633592fc885b0ddc21643f9899a0fe2a20c15508fd28bea2092988807100c51754378a8e145a8fec21723f94d8e01d936292d725ac4ba841d12c140a6a1b90288fc314fc2df416f82de1c9c1af4795871e12f43f0879496bb04e409d8b5c95931b5410a8ac91035364e15d8fce8a9315246c954598ae215cc802416d822605b2a2ad18d1cd94e3e9c78ad4a8a7514c9164e358c1a121a716ce2d076638d2a29d21314c934a60428d28a89f0c245215427a7ae2b5a899c05722654ade620852500864adaa05c5210a3a3fc289fc51f0a461494866488580a222127d8c48708fa052c2394b3d81ca1afc59e860d0ce61acc355829d05521a3c19e945904be15249f580d1289e)))) (q (q (q (ReplayFast.packedGroup 6 0x426684c909f0886422a907c22b241d4c9e10d80db263b44643f8818ca60f189c23a939aa5c716f497152f5872a4c9c92e52e386f60df40668406a57b07d40f681cca53f0dec1bf9253076643542238f8aa4a743d42238fa6a47f0dec1be85b1080d48d6952837b06fe48d291cc37906fe43c486184471f4148d63068fb0a45f144c280850f0a1223a2428c86d06f22144037920924363aac2238e46a43711142218e3ea4130de41bf8e431d8a1124753519d832a4b6a8a3c37906f6432475590ab876e42aa89fc37906f6422484883b51d3944ce95c926b1bd144be1658d20926f329c49b50f3819a44ba839c21f025607327f1c2bb04693f5648b8c4f12b1387614f82769c1f063c09381cc9c0b087c97f4dfb843e4e126f9c18b247d379e32786ea9bbb052c23c81789baf1b0c24c86b69b97085c10e8a169b831b6423f86549b73024c1ee4db38af215ec3614d89a80a4dea6aec6d90ca935067e88fe3088e3d22681c5f7087d33ee35c86ab0ca933c689f940b1fae146c7ea460b8c0a182c28b4ccd8dca33ea0a7c14f08dd32be313846e992310a41674c6d80820e2a0d2c51d0a72340a075c1a501d6047a631ceed035e3d3262ec14b0c4e11e42374c4d8172485c971818c9847086c98e4beb8c664c1a46bc3b9192230e245dc229225921c62a7914904b91dbe1fe938a8e3702542c482768d6f17ec21f44ef89fa2ff21fcc52917f90d561fe83ac869718a492542b3896e3712101c1390ede4af20eac32b245d011e37294ba8017002c6ae8047059632ba023ccf1001635749b48df31c0a11140238d89036203bc01f811f0e361d14997404780160b246ae400b99e2002c6c4835706b6011c6a0935326fe4d5c7078ddd18da00ec9df8e04808f002c6c480f303fe0d5c10181f103f20d641848aa705a635c2005c2cd001607541598e0f008e0dd41a54047808e31b467882b31c1e4d4c6a0807d195e03b401f80f30e72308a1a5c3e51bb90ace1ab835b06963504139801305650d2e678804718da308c901873f0ea646ac18680f3231a0a0413f807d195e03b401f81ff069607c41ac83550e7205dc1b98375117623244388dc11bba0b6410a83fd07f2235a023c00b03aa011c159c00b250e0752005c00b19e2381460182cd195d002e6c486b719e213bc6ae8d890016383c02180f303fe080c0f881f906b631b497a8d4106120acc6b846b79c0a33c402185250d6e07e4881949f18061d1c6f98caf0e164cdc62e84a527023502277d3691be60e042778525059632bc6268447059233346c4400b801635749b482cb19e237cc657844726f90fbe2908c62801733c46d98d410a42010c88187431012002c04c838107de2d641668d890cee3812005cdb31a8231b4678807d007a15cc2908beb01e607fc101834b03e207e48a3875323563084186830f0502480c91c87470e1602946b882d300150936126934c9b670d6c1ab937f26ae16341c083f09b53143421f4d9b89a64a7a2fec5fd0589076622185251a0d035e06b81d901b9190e36687870f12208440a94850c8536561a881390e6935fe0fa83228f8f481422787c70fd931ce3658187096631ca61dc6650dba30ec19f8d6b87da1a3a6b0c219017248242474497a40a4afc24b4d4d83b248d44074d47832a516c8b883e7039d34d6139808f27f933ee314865499b316a43698db9031932e63018c4e993303dca504c578a3e090a616c5630ace145a605d253040d2cfe28585030ad5230661694428e77417c83984471ec1164e28284fd0ad514ee11e919c856f15a4689425186b2053490d82358c520bc2078c2bd05d9015695a81c8801700ec120873f0ea6308413f85730a461d0c404817f0e961d2411a8cdf22a2083436380f104a2002c02a8cb90e7503c627a853b056e1fe407881e8849b1d4c39f920283ab09346058d4d03aa315c1f7935719f634d20eaccd9007609049d5835506b22cfc554835b1522302c6a6824d19b20d5c39f87430f3a202446080ed1932351c69a91b126a609d46ca8db30ada148c651923909ee164c6f4832d0cb207526a3cc0b1a9a093467dc309059a35fa460ccd900764eac1ac8b3f1176230259fcc0b167d230646080f29817302c1658c9898170d641ab93671b360ddc66c84ef00764eac07980ef11831ce4605424d99b203cc11a835706b20d6c67d8d4719320fbc01f93ab1526230412682410e7e1bb407680ef1a9a4d9c6cd4d4781e633ec6b582d30596353267dc35706b22a9a65cc5eb1fa531de17b89ee985b0d7470e4a859f4a431c22390f29313085410c89888de716ac9b045758ca211f2135c26b19f5135611a913284d709ac26a83eb1b5113566b08c2c84d709ac61643898ca23ec2135c26b09a613540288053150909ae63b86f31bce35646a3807d1aee37ec1bb838904d603dc2ba8cb88de731dc1ba807f1ac236a41c4826b1b950e2601d8233099e135437b86f30e8e1c2494b80a101a20e242f284189b9714bc5ab8cb89ac314946eb84d309aa0ee41da8389033a372a518c0e5259513ae29385dd0b4509ae07780ed1ac228c46fd424fa9a613ac274824f04d5534e8818c1d0e7e13cc3a9826aa52b147c94b92951905307660e9102a9a312e41089256a2db06348b69420a99f02dc97654cd86723f92a65c62708d51f663ec87cca9930d6c2dd86c29073) (ReplayFast.packedGroup 6 0xaac1e24497a9aa53ac3fb82110316132424b8901257602e46ca8536892f5354367834f06f60dfc05b93ed0266125c9cd85ab1c1218542398c4b0901125ea7587f704221b3c0c584c9069e18746ca8e090b56312c44043c590c2215c4328c4b017a16ac8af884e86df23c4472834f0cba0dbc26489791f1253544b3873d101e0f12211c41d25e10f167c48b63128d0dbe4bc94d506de108c20683c50b4e16a44a6890103ae12a49c0943d27350f164bc94d506f60dfc1e2849709b3186c30e8fd4892f1974264834f0e7a38243f588a3241a24da1e2c9790cba13241a784a909b20f143f544238cba13241a794d510c6075c25488650c3a0e3439e87eb1b7d0e362d385a910c24b8c42b436f83161974264834f29aa086c0c687eb06de186c1c6842286df06343f584c929aa0dec1bf836f12b2313c48b861d08471cf42d385a91d8625321b7c18d0fd61f5c10d84c90ce612a424b8495084620ec426836f0c3a1cf42d385a9129e4b8c482436f831a1fc440a87eb06de242c39e85cb1b8e18642b8855722a920ee0c687f70fd6086c1bd837f1076242c39e861508e604cc39a80b7017221d2485c5a70b5221d69cd92e3257520ee0c687eb0436187439e85a50b4e16a441d938105f245b241dc18d0fde20843fb821b06f60df4480840711fe02c49d88d95119614de6258874889747cc465442d8b4e16ac48543c58e7a18541bd837f1f6210c21e1c21d0952508453292b90172123c9728dc701b614dc1e183c50a3600c41db80530abe20ec46b880102ca10b42254eab9d563adc1d98ecea9e31e2c38a878ea9df244c0378858a9db18fc320861d10ed030e1bd837d018553ae3678792a9d30d3c1a988fca9cf02e405b88a125c6225aa32c6cd28c921de489855b123d1c0e28985010a1e14241bd837f0c3618743818c4f10ed4f8e2d593e292cf0dec1bf861b0c3a259aa72c4cb09922592a6ec8810276253a9dfc37b06fe3adc2458eb2921302e405b8908a75b0df41bf93bea3e30cbc8f8539b86f60dfc48a8c4f129d21961bd837f10c9481610892050fee131c45b8353016e20f46ca813b27594dfe1db90a6a5770dec1bf88fb189e241291cc37b06fe186c30e937ea38f0c7c19081eb0d4e0db28cdc6e309cd42ee36b86cb12f931ce1988c72857317c415c50a9843e466c0e440c38186101a823c6cb245140fe1ca92649fff1b542e64f898b4e16a4484c95325c62422761d2e312053ad695d94709cf316a44aa4e63925649844b24da58cb21b2c33e4d7d83f61b0a608c0430a4a30424aec37906fe257491c8445089242ea6b2c749188125761bc837d06fe3df47c88f991f42122c221895c982330446b247698c520bba15cc0f706120ae43b4919899d7064c18f4c7981de1d5a219c4cb099210ca181c637060525761be837f12b64da496d919d093e258c0f586a709ce25725f8c6c927d91ebe2e0874d87e6106237ac03509eb148c63c443186f20dec1bf94e31d96097c88e843109ea3ad483390a921a63ffc01a852505a6411c88187470f320e3c22382cb1f1113d61bc837b29c63b2c2f28be709ea46e4287860d09d513d6218835105a20de41bd94e31d96179488e825f17ce18dc2a9851300560df41bf84f5006a0ed46d090bb20be3ff416982d5207e0b1493094450e7e1d1c3a2874b0e3a1c043ba8ceb0c8e0b2c9cd8f7d12d6059460b80ef060a369408c44f586f20deca718ecb223a148c218825f06fe3aa47618e8b1cc653741698e79288a1d1c3cc838f238e0b2c722443188620dec1bc94e31d96179412f8be7004e143c1be837f09ea46e437a83b5216642ec6d18ffd285a430c3a8848b0f5e4dd4809827704f20a3c27592610cca1b64a4d891a8deb0deca71837908623b2c88e825f1d52398ca6e85250e9a50b227ac43106f20deca718ecb223a097c37a8ea91cc6537427a46f586f200d41da8ffd09eb50b43a5873f288910c61bc837b29c63b2c88e825f1d6a42a47ff85251afa43741bd837d219e15c41bc90a9006e0dfc86990d917e2110c37a838f0f221d2c3ce92eb079a13d400684309afb0dec7ff837f21a60de4854837d219e0fb486c8f250886341c3c8874b0f3a4bac2798d7c9aff0aec17782ed0d6235faa71c02b0042009c00c9468856f18a415b54e18dc6499aa6fc943275610744a054dd806e010c72c54db8a421fa26f6cded00e950b629e942ca9b304ac0bd54d78c1a23e2a6ac50f0a2614042849394a9a7210c4ab54bb86a20d4c47d54b989ae527c20c94a1854e232aa4fc2a5119552161be837f29714ff610d80d88ff31fe43f984d8a5df086c9779204a6f7052c9fe52bf897208443648cd7257e48129a6d34d26f622baa21c47f196a11caa05c37906fa02ac1f853fd86f60dfc23b846ca77f2224930887aa7570df41bf892324c225124b3c91d189e259a432c859189e2192920c1eb06d936fe36784d892ff21a442f855b10c2169c1bd837f12f60e544328c4f12fe333c20c497f90b2217c2ad86cd109e36fc920497b86f20dec1bf90df215a110c86b497992f225ec369897e92f31b343678978a70b084c8af53818536232a9bdd37b12f94dfe44c8c4f11494dee2568976a6d30df41bf8cd2a6c3169c6d7534da69a12cc25c8970a69b22a425588a692bb4d3425d84b912b94d3645184b5115121464518851113d)) (q (ReplayFast.packedGroup 6 0xe3619c82f7042a030c1c6829d10b1155e20e8916878b0cec11080ab23650e3619c82f7042a030c15582858576094c3b440c38556105c314828527ee030a142c0b10556009c287837b06fa02dc05c89011fc60aec2ab40c3882e02c40618285247e0aa442b80bd10c10a1620b80b10556009c287837b06fa0f1442b8869071a3f8c15d82850aaf07d4203845d8d66491a1e2c41706fe0df4930837b081a0f141428901120e4aec47f8903072a12bc20e90d4850b1b2c15581df06fe0df493080bd12a24e6c7f182bb03ea1da44a6824b095e10748d487db0fba1d843c6828506ca098c194831e81870aac013890d10d602f47f182bb12ae07d43b480c308971acc14b8326882f23ec05b80bd10b2103448a433986fe0df493082ab2702232c37283390896105c22e87fb06da4d3411688a30ffa155c42a81df0ff602dc484890d0d9248123fec2ab0dca0db40f68fe28aaf4e04465833905561b94225841708ba1fec45185130a02143c28494bb122e04e4474837f06fa49842ab897727da0a9c36989808aaf2fc447245378c520bca22ec3351195112e19b83b0882f0aac465837f06fa49840ac863700560de400c837b02620cd43fd841712ba112c0898f7f1f1619449298d111e95112e0ac88cb066a0aac372836d045a155a171c6cf0c3a04e4171433991960ce436f93810cca009c287836d03d609dc1924417882e12a425b88a6882f22a42588970867f00dc6f642ab867e105c225922f0862112c1bd837f1f6251bc155844b090e312c1bd837f089611f4627861528de167ca6a86cf119648343f7882129da14dc31e42ab8556112c1bd837f08623ec4354845c8a6f0be443b445da8de199419e868e85571034a37936908960aaca6a892f113624b4491892529d61fbc3f587cf10421ecca5c845d055224c222ec2ab089624bca6a86cf0b4e4ec422e8702882f0cfc225946f055653541be945b081a46d4a058417124e24bc4968923126224942c6897909524a0c2ad85a71b6d0cfe29b87fd28de0aac19f88c28ffb112c3fe890490770ce415647fda8de009c1bc801906fa1ff42cf80af07e11ff61bd837f0a6e052c23986b908960df420c92e3080e07dc3fe844b0556535449789231262217442688fc8ffb112c20c92e328de009c28787fc8a6f112c2438430889751bc155802b0032112c9bd8537110621ec9d68c3b082604c44368be7096221fc94f91468a6f10540158021004e0064a3484130a6d1fe60898e468a6f112c9bd80190a6e0dec1bf8c4f28de4da4a6a802b17ce213c3fc8c3b0262155c089883b12ea21a4258806f1c8d20ee1bc837b0ab650242218f808ff30aaca6a89310ff2217229bc44b26f651bc15594d5082a104c5f385371876249c491893110ba21ec3fcc06f0ff114de225937b003210542098be706f60dfc62782ab29aa00ac1bc81310aae14dc44193ad111a24dc43f45578056006409888508a6f0aac2ab837906f60dfc90481131f0e3dec7cd83b509624eaa225c863089651bc20a936929aa0dfc204883b0826253429b895112aa2f9c258855b21e9112e431946f26d210244a6844b12a1218ea37936929aa22b4209886312d62f9c495860112822f6c4ac4941a9aa156c155837906f625ec1ca890b114a24de258940892570aaca6f48ada9c622b41ca88e0915b0dec1bf90d309060dfc1bd90d528de4da4a6a84130c022f9c86b855b12c225d425888ac92170df41bf8e62920b11f421848978676222613b831e90eb154c130484d8ab6336241dc409127910b630e842c8ffb09dc4eb463f8c3a0be431f433f83260cfc839470386f60dfc4958c4f1221155e427894089b31ba4912442d85f64f3a1e2c42d1cf22402155c5130a020aac309436f882a21aa155d369069e5354155836f0992197426c84130e060f144a0855712c11c0e155836f09b253541a7865d082a20ec209818b09621c0c426865d09920d3c4a489430d9a169c30d87fd105521361a782ab06de197426c84151076062c209870310c612c45f38c4b11960cac426929f059a44fa426d4d506f20dfc85e90c90ab625aa381c4b117ce068c26494d500560de400c837b06fe313c9bd87030262044c426929f1efd20ee26c82ab29aa104c5f3883b10c6180445188ad113e22942ad839512f5218e241843090770aac1a7836f0cba13642098be703161324a6a837b06fe313c9bd8703109a20ec427d4d510c6258448b88258d9a156c412484d9292217c48986cd0b4e02e49c2483b87e60d3c4bf80b9042601bc3fc891f02720bec9678d0e8ff30de41bd837f0ab6502475684431d8d1c0e26494d5111a1c0c43f85578d9a169c2ad912a89b30aac20a84d9081214dea6a88a110c218046a984130906220449e895508a21b342ad8825273513661b782ab29aa0de41bd84d9129a12c4209895517ce502449e44d988120aaa24bc2152841112e20e894e82db1b4417e816c878b53541bd837f09b10dbea6a836f12ea1b344ad82ab06f60dfc20a840910ce2f9c4a289510ab625ec1ca8965189e4dec48d882511110dbe20982ab91ca0dbc91788dd0b3e0aac218834724690aae25494d503ae1b3c205865d09920d3c1bd837f055648e445088a5189e2264a1e9381112e16ac3fc42ab855647cc9c042aba9aa075c205843108960844a6a86cf03161974264834f092e) (ReplayFast.packedGroup 6 0xe141e1c3b720b1009e211949e804300ac0108027003251a447885550aae0e141e14557a9c60de4007837b20b2155483183b71d05155615586510861108e00783128787003c1bc837b1d063a141d985e51d1d0e7e74283b31d1d0e16007837b06ff0ed41dc906a86fb011c11482c702e90ce623d948e850b188421140c38556144c280850f0a1210c49cb847b11d1003e1428339070a003c06182ab0a261404287850906fa0dfc478939711ba23a447c8c5d096a0874470928323de1fac3f88329065a0cc43eb9119118622549308193043e04ac47281c9083a026405591a922e62152142c339070a003c28985010a1e142414282a910aa237447488f9043212d497091ef0fe20ca419683312232230c44a8193043e04ac0e4840b01324ae446c4385855619cca6b433981860aac218847b10e501ae2038418801f232c152885505560a141bf8c5d29424e0446985130a02143c1bc850906f60df421888b711e2211c470847b0b5202dc46e88e919b2086c0c68daf189a15542ac87eb0fe2460488c881d2322036c06c80510ae601f403583b9076e429c00790a4850b21cc061c0c3082a030c19c82a505090ce6218815906f60dfc627847e850b232c17b88bc81bb16a43fe40c381860ce49c082f7070a4e0410a834d25c60dec1bf80dd10ca0e7c381939b189e0a121cfd3d9123103761e1938125c6037442e8925053e0e546b0893081bb0f0c9c08215069a4b8c06e891510b20a1605c828501b5037697182ab04a60a7c29b876903ea07b415780dd06f60df443083951d624b6c9df886681bb04ec2659381042a0d34971839f0f661f2c06e91190f12155c37d818b0ce20d9491686931c262552338c32d0ce2255c90b89808ce352144724557855602e44aa922d065a18344ab40dd873e1ddc9c0821525c6036c06e80b9013225542ab816b0e461e1c0ea922d29ce0ca40e74557813202e40ef9381042a4b8c086855729ce044c4a6455783920ca41a383110cb6534a1cfd381042a4b8c390870f0f0605ac06d80dd021a02e404c895503aa48b41cf94e687874e0410a834d25c60dec1bf89231226217c49e8c4f099a02e44a183c30276363219cc37b02b20aac19c837f189e10c42ab8235059211fc20987fb0559155e10081f506f60564155833906fe313c061850f0862144c284864f0c1a11fc96d86712936176420485be88bb1e3c935881c88971dcc3a04417877240721e1c18b030a25148ce889e870b009c010801900562154037946886df1b9437082ac8673215445b821301860ce446588bd02720084284825d0056144c162836f00de234a1b7c2ab0dca53a491288c3016e22540c2836f17fe36321b7c0b705a630146c64339818653a417b891129de216447d84170f1e0a1610a82ab0e1e44643f8931b123a4c1c48c84cb02761bec0c581851236467444c40c386fa0dfc930833905ee0a1448d80c310b20dbc47d8385123a1b5ca7792a7071b446c3c7438586720bdc14282ab260e246406194ef06fe0df4930891b06de0084284825d06f20dec4898917083a39847598ea700ae14f41c2838317da395a1b7d2e3122a0dbc14f891e86df216442582ab0c6e1b542d3836f123a4a9c3f787eb0fe21fdc3e487b3223220543c683c3122d0dbe42c82ab260e2464a778d61072a244a061c33905ee0a141bf837d24c2246c18380c3053a23ec1b782a9123d0dbe2068915042a0aac1b7891d260e2464489813b072a485c3da87cf0aae11621b7d2990fd646043d98d751bd2499494e942d0eaa4662142c285055618a40618339069a0dfc1be926106f63f8c15d93f7026607d40fe876904a60dbc1c690bb08ba101c225872888bb0aac7f181f50576009c287845c8e5325444a993ed11410e3620a840910c10dbe15582bb0ed20ce406182531fc607d431493f706f60dfc627837d24c21ca41b7844b114d0dbe14282bb055618a49fb8fe303ea0ce4061876904a60e341bd837f189e1ca43af884f095e0dba427c2bb055618a49fb8fe303ea0ce4061876904a60dec1bf8c4f0e52009c2878277063e0c9c19d8657115e1b2c15582bb0ed2094c7f181f5042a009c2878277063e0ca46b3475f804e143c44b88a28e5304cc1bf837d24c2539410a834d0ebe061c39487cf109e25b44b1894b083a0e5422c484f842a04cc3ed475f8056056400c81a302620dfc1be9261060e0dec4bb890b12b64eac25d8113072a3e2a1c6c2ab05761da41298fe303ea18a49fb837f06fa49841c6897712e2112c9a688a7066247ba1c6c2ab0c524fdc15d876904a63f8c0fa813306fe0df4930837b189e539410a838d12fa112c3ed88a88897009c2878896871b0aac31493f72176483415582bb0ed2094c7f181f50fee1e34013850f04ee0c7c1949222850b0aac142844b06fe0df4930837b189e5394155862901860ce410a83071fc64fdc099875f121625b43ed88a506760e323afc37f06fa49841bd875f120e240c20e88ff00de0e54759475f855618a415d876904963f8c0fa813327ee0dfc1be9261004e143c6ba875f23021f3c3c1884f28e20ca4444484f8d261b2c22d8977083a258a3fec24b0511112e155802706f60df47f182bb03ea07f43b488d90896101a3edc34d030e2d121c6c2ab05763f8c0fa80270a1e2222061c339042a0bdc15580c325c60e3405c82851229))) (q (q (ReplayFast.packedGroup 6 0x8f40b48fcf05621b4415389208563103c11f823d02d23f3c42d831105620d7c487440f84ce08fc11e81691f9e0bf4653892086bf08fc11e81691f9e08ec5f5892904261b6c133922529162482158c23f047a05a47e7885b04260c4417d82a712420ac41b3431182d2099c653868285bf0bf418942d58c1a05a2140c267047e1a02133c8910502214c20a82668503099c3fd823f047a05a47e788bf05aa0c44463828104ce061c2648209041a02dc1a9840f0df607a416f87830ec61df445c947106be459434a82d31039103e244823f047604cc207846d85da22e2207c1330a2a00a409c814310de237c23b843f081e4f84236431185aa099c0b488e30bc20b6216fc209016e0d4c11f823b0df61e0ca3886d10ed223ca16cc6dd22e10b5610480d10a1d0a0614082d50656231a16ac23f047a05a47e782810a762482140c7fb04cd09fe2d4945284cf099c11f823d02d23f3c29d88c702d208fc33882ce84cf239c2638891042208fc11e81691f9e22fc0c282df04120d4c11d82671f5a3ecc140827f05aa23b436982db1172209c16c42d5847e08f40b48fcf117e3ecc187820904763eb413f828105aa22e439c84c704120d4c11f823b0dae488c3c5878303d2215439e42d5841209fc14084c706a61dca133c8e71122084411f823d02d23f3c45f818505be08ec13382d50ebe3fe216ac4c7047e08f40b48fcf117e08241a9828104fe0c4445c82a5118e1b5c91182db0f160b540f44311841209fc15282d9847e08ec263820906a6231c911878b03d204cc176426791ce2244108823f047a05a47e788bf030a0b7c1048267004a005c05782d90b820c443948eff0b3e4d7c81c472984120a0442980b7098e0d4c187872911721dce16d86d70e730a9c4634729898e08241a9823f04762fac46f82a7118e1b5c91188570f06214447943118b82005c01280af02d208ec777859f26be3fea16cc20910a602dc47384c7042208fc11e81691f9e22fc0c282670ce609f447682ad0da6209c45c82d9062248ec93f4311904e22e40b486df0da608242d480b7098e08fc11e8fcf117e0d4c16d831105ab0b5481a43118da6131c37d81e9101e1df42e583110b1a195c34742d9841202dc1a9823f04763bbc77f82d925d90b7e16f816904120a9415388531122239c47691910b521b4c3b191810fe6203c3c985cb11c61634331871285bf239c16f82090e520aa4463889111da07543c191811bd2103446a4729847e08f40b48fcf0412231c44888530a76061405b922324561e0a341c2090a1f09f415642df847e08f40b48fcf117d0ac6287878684cb1e0c8c0878b06a602dc10c881d05be07a20b4c773047e231c47b86cb0e5205a4448820f18e21e1440682cf021a1a0c4718027117e196c0c2934111b505a642c88bf0ee623dc39488c70d962124104823f047608f4167810d025621bc9d382150ed20d9445c878705ee04e439190351f6e3fd480081690562099401a873890b308fc11e8cea8e53231c11f823d0e520cc418f81931121215e11f823b0ed11ca639488c690ab18549f748518c361cf2427c78b0f024a72425c03d26a1211e2f88cfd0ed51dce3b993a6904f08fc11d82ef05da1aa43fec1ed06d91ed611192b08d2708a48e0420984121a4c4734773a92208fc02394b3059d0ad60a582b48d271dcc3da821d25321fc436988b30d261f6640a823b0b4e1f2643a85cc8f6b22cc14d88c68ee722cc14f88ec8d271a4c46a42db861e0b6416d8fd28ebf12dc46d4729865a22fa104c8b3053a22cc14f820904761ca413042ab84321b5415547298a06142c2b5855d8ca24c82104c8b3053622cc349829f0aba082428a85030a22142c42988d511da231c9f288f304321b349e94209853e1a4c28a85030a22142c104847508f6231c42988d511da4f9446f886f072a01bc6b0455d86521ca4463853b91220cac45f42098dc6005c01280af0a060e4434993e1053e145411f80290a221d7c8df84e729c208240f581ef296614ec2d286b309460f741f8858d0ee61574a298329059d1576a598515005246fc455895f111625a42ae89728ee752cc28a8029237e227449a887d1272157449d475fa85652023aac21928411ca611f823d063e0c840fb86b30a751c8610c946c8e070cb4a384693819a16f429d46918fb220aa2aec1130ab91a0e2598da48d0304ac1674671994e312ca594027833e009a2acc5b70531155e34186910d0114f635886a9066a49041914513872a1ecc3e583fb0d3e384a1c6c38d2635143e30e94888a13117c699450186460c7c27cc5871be11356324864f0d8510c6224844720e9108e312855086f314f426a40c3896212ec25b8be080570844107820d1365009e11f823d0cde0c9a010c6d51b99006600c8e93076e422a00cc3b507663a7a007c019082a003a00cc027245d003e01080190daa009c00785130a02143c28488e90186234c42a806f005648a497180b7116d0aae27c9420805710c4155847b260e008400c86d5001e0864a10878709f21c8ca6e92e911010066a4f88cb004e10c400782ab0a2600ac280850f0a12006447480c311a62154a48847b00de225446e8131022638ea013c02711a60de421193808aab08543938826870b2b247ff437ba436391a1bcc021001e0de41bd88b710aa02dc66c818d0436154c3f8911901b6) (ReplayFast.packedGroup 6 0x184a03bc5230485017e03b805e8a8f01dc2a3488980ee222216ec07705b9135603b84d4915f01dc6c448ad80ee36ca455c0771bad1ade03b86b6915301dc70248a780ee302a452c0771a6917f603b85fc914701dca64425180ee0942450c07725ed048e03b8122913f01dca0245fb80ee17ea42fc0772931214e03b9100908f01dca4d483f80ee301a2f1c0770bc520ee03b8cba8ffb01dc97f473780ee4c0a382c07725351bfe03b883e83a701dc0e946c380ee472235ac07710bd1ab603b91388b3301dc2cc45d380ee44c22bac0770d85081e03b82068a771b1433e44d380ee017c1d644d180ee08ec34286890b3a472428b44cf9a42184a245c7e3097911569a58d7a87cb480c01d934a871f1d043788b4684d71bfc3a08c4080ef01dc1354205804609e2100c3b516c107ee3ce87bd180107ce184884682ef11541ee40c38a3a01041c7407780ee030c1f287051b464df467a40c3840214ec0f980c302ee122c10281fb184e32cc0b28d7089170f942e989d08187030c35a86ad059a11061f4868e87cb133c2698441088a0f9403b85750a5e2d5c65943e58882110c22286b501861ab41f2868f059a3272220c6b501861ab41f2868f1aee11046cf8449059a32b2220cd770a5e11045ab8cac87cb35dc1f287fd01861a346bb83e51b0e174c35681f303f61124656836d225e133c268938f095212dc52743e587d2111422183e501861a342e984d11b063664245873707da316a39bc1b3149d0f96061868d0ba61ad40fd8d5907ce0f941928d391b06327462d82cb0366513c6a840c38ba6030c39b8bd28187133c26880c3107612a42578a8e9077134426780c3151a12d454547fd87d2367a39bc5d3099e134439b8d49150d1cde26784d11a7d01de12280768e0b19448f645d38ba6133c39b87fd0e0a12bc1a38b188e0b1c143fec7370ba6134425a84a90ffa2c4c1a28ad28ffb22842e9473789a22bf439b8b05068e174a39bc4cf09562bfa2e9c4d10ba61cdc3bd87d9960a12ac57e477b896a12a458947378e6e133c26984d1160e2c3c20e8afe8e6f174c0f981fb039a357c0e784cf1b0e1c141f183ed18c219dc58c4705899e134458745df937612d44e145d383e607ec0e786b50d5a35aa29ec5b90b6a0b6a28ac6c924f1143e50489cb065a2732285c62125e111b629e89af05e21a9c3fe43c98dca1ff411a42dd8bbe174a16dc60f0c0e145a00fc2c50592350a00bc01702d20d0c00f401791ee005c205840910a60b6c10d88e685b723b436382090b5202dc0b4832906a6145428185110a16233c4748779098e4e5442b88b9292e1d8c3be878b23220a2491688c706820cd444888bf030a0b6c66340298e0a4d42013c3c9240500962ad9486802f007c00b81690682224200fc20904ca1704287401790a6005c132802711aa23dc36384cd117e196c0c2820d041202dc2d48353047e08ec3ec877b0e6e1a94663813305ba11b200bc265002e231c1a18168802f05a41948029003e009400b88d528ba51a2013c20904ca009c2e0816904fa20ec47b402790a619cc0d18169066a009a132c265054e23b2132c265113d22861949226913f239c0b48329244e231a132c41311d9009e0b48349004e082405b83530a061444471889111ee235446384c90cb2061c1068c710b561b2c3ed878302661cf430a826510e222e244ec1951139017e02f89d2913b08848a541c9843e475c0e4489b84460d140ca92af18892266065802c912f086c8c1411d994e0ab2000c0010012047244ac50b0a8a150c446c0630059222e32c84ab0e7a1fac94748898a2e074c2b544278466109a38bc21300de1c5c5b145478a8e50e2348c25f0531182e3488284801f003c3054883801e30b2440c00f298d0f6e00783da90ff003ca5a487d801e52c20ccc00f03310156007805490f7003c95a411b801e046a311c00f0c4521e600792068247003c0914877801e527243ac00f289921ce007942e90e3003c509486f801e282a436c00f173121ae007941890d3003c9ef44c5801e1312433c00f14752196007931690c7003c9404861801e46b242fc00f23112176007917690b7003c88a4859801e444a42ac00f222d00b6007802c8a2f003c28b45c78ab6171c34f863c90a30b346ee4849847e08ec8f4416f842a05ba0fcc1f91af9209e10c83668e071b2c3814773888630423afc5a91ffd1ce60308870886b141c21a47298a5250da341c6d724191a0628f8ce28cff051c8dd46718dca52da0a6c21d131103c60a680f08cbb1b5ca3045cf867a364a29dcc331ba1136e045928a818b003c13e820901890eee2d583ba881f0cbc33f435f8416136a188c35d13910b5610585ce85630edc64342818bee33da133c2fb1a1d062e17b8e20814f1b440534169850208fc11e81691f9e22fc133818b26520654471865d082a239c36984c70156442410485a906a614540148503004a1444285840d11aa4f841ee93e5017a0ac42c685cb2552206430a8781242e461446f42b18a06005ca23428191da0aa40c5c2b110a60d7c18884c90316086410480b706a608fc11d828105aa21bc47986d105fa0d9c3c581e9027204ec45c8beb11bd0c4618881690db6167c8b888e286bf0d7c46342b1847e08f40b48fcf05620b5449942b1847e08f40b48fcf05620a0443c435f854e0c42158c311047e)) (q (ReplayFast.packedGroup 6 0x68600d81a1117d33d6008923685d718b417740fb85b603e62c185870d59037e9d493f101f603e406f92ca852b0dac1b48317198a4fac14a857505d62292080c101058932ee98a9179091d32ce14793fe995b16a46d74c9d8dca0ec2613c22d0dca0db25c7cc9d17612dce7be8f9908863e825b3c50d184d298e5b98a6316ce2e3a64ecdc516f12ee625484b51771321e222908496e72dcc5314b7186622dc2639cb05159e0cc45254bd78da61b1c5eb4c6198c23c7c0d88eda98c306cc0d68f7e946707140df8206820304045194c5b8a5a22b434285a28e6f127439b494b86c6217a2c0c58112950f766d483dc98a715cc4874c458d364a12547ca8f159530b679981ad1f410c6618c93b505892d162c384d4951318a44324a7b896e12d453d4a6b968a2782531ca6315120cb453546c18b521b02613c4ff0b453046890933e9817430c5b08fe6881f12ec20744358a0e10d2268c5a109a1301e2d593e685c70bec17147db841e1f6a602c6c50ca501560b4805498030854a454933855224ca488c5d1122118fe368863e803f17e400f46918b7a1a42437c03d18a519a6319886e858719a41614bf1829226d25f6c6cf23c11b0e12586c297d7132c96a4be7841a3ad25f0c20b25992e6e3658b9a8fb713243ed420386a2080a0c4c23703112d36197910c90cb46bc4324ad3969a2b6249ccad315a106ae0d589389467041410342c385860c8240bc6cb1466205a5cecb9d1d392f4e42a846e975343e47f390d922c23b225ced09f1f8e4a5484847378e6e1ada5cccae915960be45554b9393da2c5c17e8ad492b325642ba4b31966227825c4c6db0d1d2c9e5938ad496a72b941898aca95732ae44f04b4d94aa0cc458f46fd86561bf25a5c313162d2d1618989ec966b1acc3474b3193e60cb44ef4b27a63e2c6257ec32d15852b4e526833116192b26093812f00592ae64f98331138d2a3e5758331148d0d863688360951b04b4092802c951702f45f84a878592510411a4455807611520cbc87b032d29de5658a6da44e2b9251dd323087a25d2361c0f30d851bce54f8ab3160e1bcc5794a1b95a2286c5544a2195d62b2c5238c7315c5286e54a86f31599284e10b89e0941712bc5874a099d2641440b28f688333066425041fb888a07ea42dc1f5012e216a453c87b114d2806296861293fb0b1416749f9897229da4eecb8117162d2c5c986f3166105be09c816e93b3174c09849d7857649524e9c85f0c25274680581af1e9d065e0cb8348939713ec28386129393161c13a437986e60de24e1c5870ae926fe76690fd1fd6458486e42f582aa18cc15d82f49377143c4ec49899312288450082f9141d26269db82f705fa2d324c3cba9143507fe2c5851683e307c40ff817493030f4c2c549558a521a1c4504327864e19a44aa4869825a21a24bfce3128623c924bec165010525ee334866d110525062a192e6914b25044524979897229b24bbc8ad0b450c5e2c3831692eb19bc88249738b42167431649718a22140c2d1496da29234ca18bc31704e917ee2fd91be92d713ec429496980be0eba4b3c22103952596361885292bb257471683b91e51258e28391be92c33b3486383b921f9257e36c884692bb3c6479083b71c55042e085802c92b715ec334851692b3366c317851692732d2449c8b9c8bbf177c25484ab137d255e10b898692ab19b428b49539f563e0c1dc8e4a92a33b8471183b91db5253e2fd8cf68c6318c47c08e49076a3e32318c63107720ecc72046319c7e0edc7bb462d8c6218b428b494d833212924a5c5850ae925268fe914c928f39647f483b91fa125162bf851692873f447a484491fcd250618a8206927b11942ba493ba71624ba49cc2fb142924de0f781fd11ba05d23b6c5b710c21db413c492392463a6a49ace8120a20ed48294933967a4f32498cb2705ee27f2497d0e31c1a3abc1d98eb8882f3f3449784171cd124be1d983b51ce124b60b88173040d247600c891d210524ae79a93f31e392496492907a92533d440b290028a03022c2808272924f24642d1492582ca3e92491c1651edd248612580f3040e216c429491f83ee07bc0e6491da1260ee474a4803843e200a48dcd3308be44f248cc6230d69245e344885e922b1d2494b491390be145a488c36310cd116659489f905fa2cd206fc0e301be081a22bc7ef0fd61f3c3eb845708b21a640ee8494921f469c9c3490d93ba276c4f189e50de627a2485c999132a0be44d4490990aa11ca483c87f093d241601c871d0e1635ba481d371048124065c482f716a523fe29b82f30a8215aa47ec07f228923ee01d8cc091f315c48a148f7865a290a24ec49d03f123ce5868aeb11e32be455286f3157123b643f84a483f703bc0d7803903f61c6408f48e980fe0f92473c19907b2025a472cee51f7e06bc79f41978336065c016481f9d360ed484747cb8da2497417c87cb103e4c12471c1ef24d123861ac8149040d237e6a186028247052c10f812302e92376092812d0189236e2899358886b0ea421a8a3c88db0aec19a846c91b31b7427348d5897614ea469c22b02964fd2467c3350ff5232e292926e918f031414c48c385161c6a45fc05d00b2081a03ac3b9256d00ce02983b702ca00cc03a48bd8376081a45cc091040d22de32d832f29a1178e30988b30be617d42f148b3a8e6) (q (ReplayFast.packedGroup 6 0x18dc0ba814b028a04cc89680d1081a2f9416785fd11e6007c3798b41261a0f7c22a40bf82d20a9411386730c1a1844a0d847d059604940969149017e3ffa013c2611a1624bc7298417004e257205fc227283630cc0b8847d01c20aa424d825f0b2615ac43e8543112a3ec405f88e7266d126e068826119e23f547298c29093527761948227081a0b34896817503e2506c099814b0c1a277414093230691402e33192b2a0030be45664ffb95fe489c5674f4f9ff629e25a1ce53082e4d8c4ae44559d722d0c7a784551fba0edc72d4fff97322d4a7fdd22714cd286e58a855b162d27764ee88f30de64c348f78a1a8c172af456f8aab15c2182c5714ff98d7a11ca357c6af25853fd6a078fe5151d314e73687671d752ece73391991d492e9e0fa929290e705a429682cb07c221cc5ba84c296f72ecc5754b4196822a3c318895d18a623cc0d6832d14892d0648e89dc95170c4c52249dd8fb6489c5a089dd16ee2ca45bd8a6706a22a2a3edcb7d174e2ccc53c8bb70fb62efa7eac0611f9b153c20683ac9f8f34cc14c8d0f2821314e4ae86310072105c4ae8c53125d126e497895d211a105a049c107012505de35886a718b5024e049849b02ed3c3683e8f65035e3c324b5c96b04c13ede4b48fb39a6609823edc0bd0fb53ce683e8e8d076e41a20f9c57303e52d0e79c8fed21fe23a487546438ab6190a4abd30f168505360a68956936705347d9821313653ece0a68957142929ce36484e092f325e45394e2184263882561ca5116320cbc56144f5807e13d24abc21b12ad3eb605b80bd1339021e04380ce9f37367c9d44f99933e26344ca89ab13524fa44c14a1186e20dcc8524a03940628427c6c44520b93e268ca8d39012d22664568898978f131c26584cd178d3e1e007862311453dde361825c8cf31b1433c410b90f6042a7acc51f284a157a29bc85b0a6d3d3e03e807f20412cbe42b82da8edb08f43b64901965e240218cc0910631300617e8c0087871b8c1e14691819a1a424a2c23d1289236e2d388da9e9308348de488b8992222a013c523004d255634589548edb1db49ff4921847624822f1c5290bc52fae1a88bea910314b44404b9b842a2e6a0b7c2f702dd2d0e58c8b0f09662942597c2fd168524c64988b2e9e53169c59b4f2789722bfa78fccad26c22a62731c1f503fa398a78ccedb036606c476b49038076240a782ca9506262a7a77fc87b039d3bbe12b82989bff37fc0fe92f89dd7094c4634ee5996615d276dcf5920ae06bc7824ecfa2921202763c5a715ed2f5687982ac96eb15fc5ba9288840b08142ba4b8d971a0c4c5ea48319062077c9774ec384a60ab275fc25323c51af635486bc9aa335447db495b84364de2192c95b06493af60a4862d8c5a21c275ccf271e723bac94a8e32937b064404b45df8bbe26f275bc4e30dd51cde23184610e6d3ad6844937d1f8d39de1d98e769d633ac475f83b31d493ace258937492832504a4094949d3f1a1434488a09b6f36dc01649c583ee101a02ac22300a926f64de89c5095e2702453c12f114d3a3e36685ca9d0300dc0208e3885630ac472d44ab89562ed2065c0cb04b939e684b908885633f741588fec913339e42ba40c7818e226273dc61d167539e636185be9cc7025c42a4c61a3be398c63083b91f4e06b479c4e718c86125a737d36d09410c86190831f0d4e07ac2734e6988ea0eaa4a8c1b103662542731ce9d21120ee484f42b99d8a39ec74e8e6f05723af2730d041202a42f415c90b49c933f1c5b09088895712ac5d74e2d8d5238b22ffcd430c060c8418f85ff241539060ca84a09c7f0f840354e2d8d621ae44ac4e2186a6533a35ec6b10d721af44ac48df91be4d9a706d2211ae9382615d89d70d620c82702caf9159a0cb455f4e03865a489a6f6c335008d17f65478a76840b161c18d82050bf9129e43f84a69bc3366c8e24ddd952a49945664dd7a236308a52ed2fd14ba145a31ec6cf1bc21b3c31e44d3880a134a337d3670cde180a6e8cad5162e0be45594dcd862629426dfc0a7148136de42c80629b6718b49254da9853e37c26d2caaf16060be456741c98256072245cc8592389023e04788b899fb24dc14c47058e0a33f26d1c59522b601da6cfc0151c05366e05680a910b136660b8889f2595364e38d92608787189c8ed439f95962af41968aea86ff0f0c1bf839e9b1b11844554a599d16296482f4d898552005c6c3c5ad0b5e003a6c1c9f327762b6a6bec06f043645fc8a64d7b938e0bdc5204d679ace260a6bbcadb06262c6233dc6cb0cf535ae6b589ec9ae3210c9ee80da9adf27b491389e09ad72b5417b8ab29acf4ef44cc4d5fa73e278a5d9ca47065e2af2538c57309e929661da9066943f4d5c4e1841e939b287c5be4311862229644e682fb14e128765d98a1d05fa2de26acc999062626921e1d06307863a0a50cc5e504c1216e0fe885a941b26644d482fd130526ee14f871a829f0b149b3814e903f207c843488d812e21cc446450fa0be2d847de444b8a1e26ec50c832b14190c16182844b220534469c58d109aa34adc82846e784521b9c1b64d498a5e4daa69fc543080d03ee11e80fa9a7307bc8cb49698a8625a24d6c5bd21e603344d647378e6e081a69ac83f0a2d348631682f29a23478c1d48be50a960bca687c5bd019a0a6267ed2930a2d) (ReplayFast.packedGroup 6 0x291c2d286b90d9e4a9c69387ef0fd620848c087b3103a4994153824b076e29149258dbe814f020452a8a470b4a1ae45b188190fe61e041c1898d077e271c0538bdb091e29341c99137031a29421dfc383131a020452a85a5148e2d8c40c871500de084c38b8843016e32e21c1c08114aa291c2ad85a5003e271c010c2a5148a085417e80208103157c528920f0abe29440408383077b104452443838102271c2af8a510cb211d4526813b0b72154c2ec8a53148e16944488567054a291436a8215004235ec46d80bd147e0afc4304081938e157c528865908ea293409d8a47131a01bc109808114920de605c88430a261c3a040c9c7131a084c523806f0abe294432c8475149a04ec2658a4b0b72154c2ec8a530b4a22442de85b5147e0d4c05b80db0e221c3c38a87230f4a460437d881902d60efc1de8289050e02042e48883021e04541c185730bd20de232cc5b90aa6271c2ec855f14a2291c32c898d00de10244c68a53149252342158a448cb3157c20a8a508b73271c2dc85b7147e16d4524855f14a2200452345b9938e157c5288a470cb216ec2dc8a3f149220061e18a4d1496301c383c4151319196644882da8abf224426b86590abe294c6c387068abf135c2af89c7003e263410d8a470d56169435c8891100228bc2a9865508f221dc5268c4d1491200626b86590e0f0c74525465989ae157c4e3801f131a291c2d288910cb2294c6e3855319f611e45268c4d0a7a292232cc6591b12295a32cc4d70abe271c00f898d0b62292405c85b3147e086c52385a50d922fec9f18393056a29322afca510cb2157c52a465994a21c1c32c8a528e0f085c2d28706814f29242de8a3f016e271c053880114a1204e6eb93fc814f16f451f83530b62294c36685a50d7250a45238a4d16c6156c3ad84cb0c36204c895824b1042492c52080a7148a233c6258a430cb6295a400ca490b62294c2d2821b0e0f1de452345af903a28fa2d6d2d12495157e448855f14a616b42d782da8abf18dc2af898d02b2135c35986b90e0e29541528a4510d20c4c1948d7b0c1a26bc47b8a568e0f0b7c1528a448abf085c36985a51126223c0c68daf0fd61fc43fb91810f66446440a85cd0a3604f451f85bd1492349c972848f257201a403f8c830e0e029209ec51b042e131c1a980b7103a46449fe80db00a214e42b9803100fa01bc2af88010e961bb40c492eb027a1cd265cca3f0b7a292232cc2df054e2912248c3c107a2293c32c8490990f0a9c5294c77853628fa616d28b1dc909b62b9826c97cb21ec0984b4b8afa34323afd4350ebd2d0e3af921324452d062ce800e9473007c1548a38966b08745094ad1803e0aa463b8ab49213189c4844abfa0be4df47de48b38a5222ca55dc1af1205287e885907693bb1aac59a497f880e25c699c8fb292d7149c48c949486ab150c1aa49678886232a496d1bf2386040c0bc4927806a4c92488c6510bc523ce1d1847091cf01bc53548e1a3620fc2402c073100a320a3dfc6cf0f7d225613b82730b0e376a446c58704ed21f643e9311185921f67b78f13035e426a3dfc6d316351a7e34f87be8a0314040c9934890e72d847274317a8ce130c18b453b8a761a649e2486994a2489c522467f96962b622a6cacd17b62b420c5cae915562b2c0c589e2899f3fb41db8fdc88c74f1c56b431b9fce3ccc47490e6844f118c67b414595762b6a013c07f00fa409200fc0e5003e04ac00f91d712cd007e013801f0015009e072801f02f6009c9b2822722f646547db801f054a089c14e817d232a05ec33f82a901a2105416584cf02d204b4434887300f20c6c0a28ff4899f007c166817a828b44740a291b88637007c0bd812d044e0b340b4887500f20a9453b911d2372007c068814587ca25fa013c0e5003e05ec113817d0292465414e8027044e25ac5ab4027882a007c113829d02fa05248ca82a904c2214c283831b003e09842a68505054a089c14e817d029246540bd82cd0596009c8d28d5d1aae33140a240278a0e13ec13084cf13963ffc6628673004d1bce73090888c5702f446d43259972452218ec325096e12d452b401f81ca007a0fcc1f9063a287a2a4c449190d0d5e130823b00c200b2192cb190976294218bc1690649007e20a8317003e08f4070862b0afe4d4c206854906ae149c154829d0ac62444493462b803e0c5c2a49365053a1c6c1f843578552164c14e827504ee0d5c048892c8a930c5c113865128350c5e20a83168937169c5664455a0c210c47b1432b977e489c5c04327a6fe3a9a18bc01f04c24e8414e80e1044e0aa418b8cd101222384429850706371344a3343178552098420685492742089c19384d5062e272418e831b125a0b3a193c71b283607c661983f0803f105400f41a18b4e493a079cacd14920cac55f401f853a0a9407082270552007c296832703e230cc4998125025a0b2c22a81690a5a183430486890d0a3f3c23e914901e60984a4a859310fa150c0fc83e1111903ce12586c301e618ac12e8737093e06820f8c2a90a5a089c0f8941b0c9e19243068976864f14b434682cd0692519c4b891d7017f0b24193401f853a0a9407089dd017e007c61982cb08ab11543288145828a17f222ac2a908fa272c8a48fff2982051606882611faa2d0a00fc0e1054a0a744ee80bf044e506c32882272836)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x113e8798d0f0b7a24f469940cf819e0f842274491881228f2227c0cf068e354c27286dd1a8e1a3c1f18661039e10246dc43a79ff2120a0f8c55104ae0ab2067c4150812516c0f881c707da02a435792a5266e113c022801710aa11cc37f90db074e21e4067444f9aa61804210c60d09050efe01d9377049107c62098415267a07c2155cadd1596266c3908ae683e30aac0f883be88234e2c13041f1882a005c0f88191187607dc209811d0dba16742d08dd30532095c48942aba8b6354c27282ab0d661ae420a80170c02104c36e8d5303ea06f48e689dd266e14b4208847309063e1c08e44118c122daa1dfcd5309ca0aaa1ded37d21850d9e129826086b324a4733430d83660082155c347039d0a865c784ab1761099e097804a827b074443e802082371b6c29486850b36174448b8d34810314a42ba811b13a501ee9018e4c804300844e3807b14a202046338a4c810302045298a4704ce295403d813d14a1099e5238a5300f6294401089c7003e263419c8a4118ce29342049463149104f62048bdb1491020603d841314a101ee01089c7003e263410d84c71126223c0408a53027a295c3648a730fde1fac3f887f70f9e44643c682a11482099c51f80b7054e29143c7882719ca1c0c17c8a550dc215a4525807b149a189c23c865480f700c41a881430a16496c14286fb0842014c03d42678102099a150c2a1148a00844e3801f131a086c09e8a5714e61fdc3c687eb2302020452984d705560a7c51f80b70e06290c7048d7f04c6092c14142ab865221a2150c081190d04f61558021138e007c4c6821b0102294c1538a450d060a7c51f83130fd64604448863705f229041ac938d027a09841258d750816292209ec5530ac2159444486150c7902060408a550042271c00f898d290e156c52340818042271c00f898d04364a643fb878d0fd61f5c3d987ef0f9e1b4c26b8893111e22440408a41027a2914a3883290c1a295c3818a430c3e28fc1508a4d0296189c23c82b518ba0e4c2ff848f04e2292447982da8543292c18e8a570042271c00f898d0a160a1420d8a4f24c20f0490f8491149104f601089c7189600844e3801f131a086c94c87eb0fae1fdc3c6808114821fbc3e78a570542290c32d813c854300846f689c6827b00844e38a57008e08a41a887d70da6131c5218851149a188492d873d072616a42d38a3f149243cc1e083d1149e4c3c6f940818042271c8fb8629010204f41148047058e44b2040c021138e47dc040895f0cca198c5258a43149e180c254882b18ba293209eca450042271c00f898d14ae1c0c4eb8a428043291c0108a51027a295c364830d14a645343fb878d06ce2914150849686cf0a941b342a18042294409e8a570d9245343fb878d02b2291443482a11af60ca41968a550c52290c1ddcd7f070626ba1b3c02114a204f452b86c9229a1fdc3c687f12232085c0ac898d00de0efc14d835b148a21a46bd87030652094c6bf8a4286b71b241b38514861b0084528830d054e2a2a186c02114a204f452b86c9042e13843fb878d061a295437082a9131a04f452b802114a2085c0ac82a7148a0eec6bd430d854e291417e80211b990b8e3f881e3243904f6155802114a204f416f8a44827b0a9c1ad898d00422944339821714a61b4c0c687eb0fe2460488c8815027a0a6c51f83bf0b524cd440e8cd92322146c6498573269e1d3a09ec02114a20d6c4c6818d0fe2205488c87eb23021fdc369835d042e131c449888f06a204e4677829b147e16a499a861f016e33648c88a430df604f418682e286cf078c936435b854a008452882a914a61b4c8a687f70f1a0a84155c60d14a90a86522802122d62942010c2ab131a0a941508a3f0042293409d8a45180229541ad898d06ce291c03792e90e4a44643c74367804229346008a5506b626343718215054228fc0ac8d7b0c1a291c52b836707771b2c040884706ca1c0c1948a431afe0e0e336825b165d0d9e03794f086b70aa45298021149a291c3068a5714960a8451f835b0822292409d86d5017a236c2d482150776144c0b283b90f061f144078365089e19dc532435b948e008452682a914a61b541508a3f042a0d9c3c58781207e0ef2155ca4b054228fc0108a4d148e301c2048a48854702dc2d4871685430a6c522835b02b2020444882a105fa35ec52a82530c521b8c15f85751bfe161c4418260854300845268a47053a263414d8a4502764ba439187870eaa099e14f8a528043291c383815900422954209821300de10245298475149202e42d38267148a08bc46c8a570d8e0f0c2a991dc84cf3584155839327aa35ea010ca470042099c4c680a7148a321c2d48c7684cf0aa4529855b0b5228fc13382a11489099e17e8e708043099c4c682a914a6156c010426780de084c0538a4507062904412826714a61c941519119077f443c51f4383877e029c5228383016e31da1c1c0a7148a084c037871701b6294c38782a3230216ba053c21300de1b4417e9493245102062d28a47010229540538a53055216c42d9898d149228fc1c189c700de084c42187110e1e1c8c3e7918104ce4b5c40e8a41149a0efe12591e28707029c52985b3147e16c452482a9131a291c2d286b9070629446338a4d207e19143dd8a410eca16b21c1c0a714a616cc51f85b114920aa44c6808114aa) (ReplayFast.packedGroup 6 0x2c44f45838016217a2bac00b107d0a06005828089f3002c41d41d38016074a1b7c00b0d690c5600586ac8543002c2ba42078016081a10fc00b129d05e6394800b09c6198c41f85290b3104161e890f281c7002c0dd8ac90382017a02ec58302f2022c10f85b504c209cc18a83bb00ba37c428280df01c60414167405d801605e42c1821f0b6a022c1398cb309f213546f8850504c20c541dd8d0b07d609741b7871b003a0174a4093c124c215b49799491112a02ac16582ad0b820a846af8e531a6246e21b7c0e5264228da18acdf10a0a022c13984f919660c5419d80e3108e03941b740e38016097442980e3146d178e11e827704ae0b6a2c1c00b047a136c07c864d1106217c1478df089b7002c2f1417982f2087e5fb808b04ee1ee450c88b30b6908168658b611fdd05e6005808b047a183c102821f1b3611ac095876d02f22d1413c4205856e007c325817b0c9e192400582050b06270a102c00b0c1e181c045823d04ee0b6c43088a3040a136c167433f80a60cfa090cadd02422a5a338c9f10ab627ba1bec41f11c10d2e11786708673084c93d42b7829247dc1be88f7056e23cc23c8629069634cc47c86510c1a275c19c863712021bf43908b9c920305248e248f9859647da47bc34b003e3b0a479c2c923ed1bf601081458dfa0512473c20b25211a7e3bc855b0d3d236e30486110a2d149e17b8816801f002c293864d0c8e158c456800f12ed02fe05f834884033d041008f69118e3dd41f583df1db23db42598f70840338f47a08201268e3dca100cf6f0bca14a4328856b0a8608047b548d7876a507a463ce3d1e820fa44638f73268e3da2463c3e91ed238f446383b50bba3dac7b785430ca25252463cb611e810eee31483ba8e4f103463f427b84261c9c974400b84f64d7420a800b0ca24d7400f8486917b24045018a2a9127149401e91030e8e1e6462a874310121c2c39f875319be224c42548a981da0462035c3af00d5229e67a8354912708348a88c212356212c5ac84bb0d8e47c4397916e912317dc99d488f88be4f02446cf8f035e3caa43cc8791eea3b8c0d98fa8911706bc768488986120214136487990f206c40d68f3a90f33c5c0d790a090ef083c5024805876e014c4024869842e28ba360c01f05522b944f18ae70d822a5a42bc5a905111e9628b885d115a1a3a0f9c52303e5196613e873886ef215c3d2423986ee08e2259c5230965115e2c184568b5b19642d6484990923af208ec0cd02391e3e446924c8c5f12d43c743198c5e23ca0a6c9b309ae0532082c10506310dd61ba8a1088a70aa422940af808a02bc42dc1c10cb222f2422c21d09ae297c00f895a905f04ac453482b9b1a17ea382c1690e09209e364888a900305a477f47e18bba250206fc65901bd1f4e6888c0e8f4b18a4435478f842e4a3a3bdc3510d8a1874352474f8dba4d4c3d286dd0b421dea2e8c74f0dba174411e93530f1e1e963588c5a8f1f1684450883f16811dee30688a08ba310ac22985d08e9f14b426147259e323b6c78581ad1ec51afe00f92a288a7114c296857f047a1afc27593530d0a1a2441f85170bf20a745ba46bf8d7e14b42619353122e134413045798af216fa390c021063a3c9c582471791ce3562388c4b516f1194e3888ca28a73469467d858a834b014401b852118720ee429c8791034a37d419f88d70e9617141098653192512ce03f920311f215c41df84b324751c4698087b0871f0edc0298035124e440c4179295071e084c39f86cd2732529231dc63b10891c266318fec8e0f40f408c46ff83ee07bc0e546e183a20082113c5f7044d016e6998d0f00b63f1a36dd0cb1da20ed4870423984724e72357d3c91a7e15aa340c30904d11966072935d04f5191632888b28c7b1dec5058b188bd3096c6d9411b8a5a046c74f42a1a8461cec15045d3a2a601fc95045d1855a16d6145826088d704ac00f8193043e005c0e58d9b11c622a222bc28f0fc108b6116836c869b15cc8ab915084df0d441a68aa88047008c13782bb0d721acc9e8426b883a12a422b91f4847716b406f40738a4600ec2b48743220501c6716846a8047008c009826f118d01367d785b5200a08ec7a9803f00e63fcc06886810e8e1c04735816522c201c480d804d1f9908ee735826b204601cc7f980d122c2406c14e8d0b00e63fcc03085d12022012411d801f1a76039407080e710b6081c2e98be48ba3174480d85e9076a39aa2f4ce6b0ba2406c029852501a237d22e8c0731faa3fca2dad02304d701cc12f8ff280e703447358035200a16d4808826b00a20aa40688073203e0ed41dc901b204617262a185b98a524eca2dac5b50e8e1c0460b8c331ea516d62978d8f1dea480c1f490248b6706b40104005836200122d6c1730b5903d63e981e901ea116a1c7c51f252e0edc1c745b18a3e0edc02989268b5f0edc5a345ad803e36622cdc54f00c21ce41d7456980fa447c3848809235602941978b5889a707142698a328acb121c7de8f6120be300c83b41ff90ba07fa289c5a9145d07e63028882819f104c067411d9f8e43ca067c513019e354c27286dd068e07440e692a513ba063c2b280ad03f215a4463811c8ad3354c06784e5039a05a40e880ad10f6329c2b3c2550559159606783470ac303940e8455f855a145614882608a270d1c06783ed03a1)) (q (ReplayFast.packedGroup 6 0x377c1fb8e10929737641fb8e008fd337541fb8dba8f2b2fe46798ced076e17dc8df845f19c1164e6f58e1f07ee33fa1ccc49907be126461980030b260e643f48cc31bde21e401c87948fd30fa424c43998b261264001852f18661fa42f2825f194a37946c28d1f007206c41cc87df0fce1bbc386894f26a236ec69e854301f615aa2c9c4990a5e30cc00184c9098e3b542c9825f0fd232946f28ce71a3e06bc901873f0e8e1bbc3de870b0fca253c4949351098236ec6ec8d3d0ce6150c07d936a8fd3133426484c719460fdc3d68c8519f21f8c0d784c10ce622bc67945938bca1fa4288cd0d0a22003c2c947e99c22194442988ae8933000c6d384991b5a14a42f2825f1a2a25646cb94ab0f5a1ea43f1879f129e36442a1856b19b6193432387e91b6a252c35b84ea92b317946d3896512b22d2c6da49599316097c68a85431b22253c4ac87a293171794294856b0ca236824b2cd8107c236d41cc87e712b31d244ac44998932365c2458c0d0aa60edc6c8895f8ede098224cc00312be12646da495f9b42369c001852d07c2365ca5587ad0bc21f8c4a5817712ab4f3426a8b5a9297132426386730d1a13040d98d809253111421747e987ee365a24cc3f719b50f6e0ca822503950c661ed84c50a0a0c642038ff9090e126426a407180e2532c5fb4795a95644ec9b946af9c3225546f245f1835e381a25ec4cd098e29d42048a78891713342638ae508122b721ccc4c9098e06cc33b84c082c30e644b58c308007058461e800318663162219c5f101ee10ca001cc6f000622bc63d848b16c2310a245c3b917dd000e33980031886132426388cb0f2e122c63a4003897a184400144bd8bee1aba001c673000632040b08c3d097a31ec1668c4302d2010c62081f10e7e15b437785170a8a150c624894f18bd12f625e86af98d2110c63a44bd800632042908161187a4cec62f83b307321bbc3c887e917dd000e0b08c3d0a5a12f435786850d1a1a2463a8169088631a495685f72676118462f800b0aea1b0c63d8c490a3a0ecc4a7800307c23192357c4bd0a5a058461e88af18f631d42218c690bee4dac99d86371252317a25ec52d0d5e12f40b08c3d255a117c62f84c7115e4dac63d83c307662ec225ec6af02c230f4956845f18be1324263867318ea12f45f789650fbd1abe0b08c3d099231a44a587910f7a30d41658c5082c3043463a8c6f02c231ec29488af0ca219cc2a88c810f2a31641ef80c91886319424385230b22007c2e0841911c61aba3cac4c9098e112402085210f29058663a895f18be262c62c844902c1262e2668bef07d20f7c1ce8c8118ca25de3d087ab078d257e6378c7512be11142248c6918b217dc22f9163250d257e5f7895f18b20f7c1f48c65188625dc640495f8772257a0b0c3b3124e05822bdc57b062925de1e389150f6125ae26684cb294525a61e38d96879f023404583ce92cb1bbc1cd443b88760f1a4afc4cd098e2ec42048ba292b71d249018cf892b3480c66d495587ee33e24a7c4cd0996262a049c07f099a1324a53894080bf117c1fe83ab178e024c272805e922f249c48b43cf9a6e0f3c6cb494b9196310a4a0c4c9098e52a249ec4c9098e3064a578c2a8f4f52ac3d38d0692530ecc6088398924f45641cc4919807a245e290838a873713342658053076a0e6a1fbc4cd19460fdc3d849139aca1ec2480c7a7078d12563d987d707f61a6c24a433780de0ce4939816a839b196c5b4404d80fa01fc026419383260cdc0e648e583c60ce246cc22b11b1223644191a48b0f161c26a465f955e0bdc4f3464b890610aa2a8c68d02d2046a210c88d21c107c62918c888193104c2978d190dba1054210822b241e10241ef83e909ce30cc94384770022004c00a8c15225a07c4429864b01920b3a0f8c609002e07c432f92a50d1e277400586610cca208c2a8465f867a197a0f8c609002e07c4343891104c107c600b92a513ba07c4005442187d61082220c29305591086472928700221104480868d0d0e14bc20a80170dba183430484210c9620e413083df12231b0c7bb851710c2162a472c441120230cc34686870a5e10540678d190dba19cc306864b04c23b0c01088c111ca3c22480c4410a5e1b7434383910026183419e864b0cbf16d413944418a5e1b7422083e90d1e1984332827900260e42220c52f1a32105415684410d621acc332865f1bfe30cc1c8801513f9110636e844091f316ec156488b9c96222c71b45bb8b763bba472c8e520fe06bc7b348e591ca48ec2b989d091ef37fc15647a595b2278456b88251551083e010820f041a266231ac6350541002e00587a48203002c08042278016089a479c00b13b1046e005811a8477002c11d44d38016134a047c00b011d01c60058070852b002c14a408180160202227c00b089d23860058c2c917f002c4b548af8016244244cc00b11311cde0058736905f002c417482b801620aa2fdc00b0bf522b6005896881f7002c07d40f9801603e20bbc00b02ed22ae0058a328b03002c2c048a58016252a450c00b12b1227e00588a490bf002c4e9485380162552423c00b12c9200e0058802907f002c48c483b801622fa268c00b09a1017e005805e8a8f002c2a342dd80160b7226ac00b09a91db600588ae8d6f002c45646b5801622aa356c00b0d6d192e00588a08b33) (ReplayFast.packedGroup 6 0x24c27180c303c20e6465083fd0ede4f841f08c8b19862fcc0d28cbd0a5219442a1819d0ad611942ea80808013000c1cc80c303c200241f08cc318aa0f643c8400980060e6401e84cd0992132c26381af097e1f7c3f387e30dde1c7c3cb8d0709d20e84004811e85b333e40f08cb70732149467181e500060e6401e8b2083cb0e6416c84491c0e111c6fc83ad1b9207941d18e1483cb0e6416c84491c0e111c6fc83ad1b92000c32888af0aa207941fb895b0f450fde1cd8c2a85b307841cc8cb71962110c65583ad19420e8c65e82d90fbe0f66377839b17e50eb602f80c287470e6428e8003007a0ecc493838a85b307841cc8cb7000632c406183810992131c2a98651115e19cc2a884c103ca0b6464a833d190a46c44498c8e8187078400183990992131c1d18de5194a377c0d78449097e1f8c3cb80c318aa37ac1fb8dee874707840018399007a52ac3d687e307460eb421d86af07b20fde32885db0aa219121ecc39900061e9c28e81e11c2a250465e43ad800652ac3ce879103c20e641d683d9197a30e45f943d987320e041ec43ad87320e0422483ad1c2a0f6645786510aa20fc21d6c399187230aa1d1c1e10732000c7038cb10892250218cc447085d024e26384c901262c3a0edc3b901b5024e04984cd098e102c579418f8a5a1a242ce85470a2d024e04984cd098e10345794093831e0e641c084cb098e076c20c83d107e214b40108b0702ee0b6424f80930bee1a3450085a30c4e1b9435b409383c20e641c080031b0a231c64a80931b150b660f08003035a06cc65b41db831e0e641c086a3099a131c5798b1515aa269491983d1271e0fc42c69478831f07840ed840b031e074416c92fd1a190b6626484c7161d063e0ed840d002e07841cc83810992131c59183f107fa0f4424c83d3176e063c23886bd0a523b2a0c7c4c903b6131c1e8840b17ba2edc24c83fd08020ffc0f08b230d461a8434b82d9031e0c6490a8bde8633189c32786b508e50b6626481db081a131c4e08bb703c21a5c0e58803044628d45ca92c1064a2d7a0f3c3b31c3d076e26384cd09922f2c0f081db03a20f845e38399178607940f38cb7088632ac6588437111e32841a383f7115e32f20f3c4c7099a2f0c2648bcb03c207445e383990892111c6fc8e07086e223c1a38dc9115e0fdc70a41e583c20e6466184491c31076e26484c7099a2f2c0ca8bc703c20e641c0869d03b6516c5e683f103a237ec0e5858d065228a41118839170e149c5a841e185b20e641c083f107320e0416c81e103ca0f642fb91c3081e103400b8319097a131c29682cd1402131491886270746127437281e687470f6425e81e505b248c4207840d002e17dc29684c5059a0e641c081e123860c642638881094a0e8c353840703de0eb218cc0ff0bee065422583f10a5a0b344409109220e0e8c18c440f897a0f642fb91c303ca078416c810d07320e0434e84cd03b6131c5e18bcd24620fc41658b6f0b1a0b348a48b51081e2a043da812b170e28a43f2832d102d103e0ed8697081d12f61ec85f7238607940f082d907320e0426684c70cc60fc429682cd0d1216740b488a1098a2bca245c6110989112e4018129018d0f6616c81e103ca49842638cd3093e128472086a703d60b341d6c36d03cf1ccc1d641e58992131c0f083d9146a13345e5810d03b607940f38bb7081a0cdc4e043d983c2132426384cd1796132c5ec93370d461a8434b8c5d17be2edc205921517b9078626684c909960f64115840903c249f45e241e187b208ac0f085f724fa470a0f0c2d907b2102408692610c02334c24f81e10d6211dc8d043d9859a1054204810d099a13240ed81e503ce0f645138ba5066e26e21ecc2d9081213349188c6b0ff603cc1d6c3990006361466a891329550b662c984090b260f84165810d059a112c16c8c6b297e07841ec8c6719ea0d541e189cb07590f6608683e10b260b3422582d918d60b2ca5f81e107b2333c67a41e18d3a13340f081db0d2e132c5e08a7f1792122c5b6444b899a132457843d987c2164c1ec82cd0ff60b2c26682d9297e1fa48a4844b14462e0c5318b4f05ee35a2225c2cb059a52fc1f0859305b20f643fd810d0d3a13340f081db0d2e112c25e8a6917162d949a0444b8d3a13340f081db0d2e273c516844b268112f61658593059a1fec1f083d905b21fa48a494bf07320e0426684bd15062d545b882f7126a2eaa25ec2cb0b260b343fd83e107b20b643f49149297e0e641c0869d099a07845cd84bd14c2296c19682f712691fa634e84cd03c2132c5e08a7f170a28945cd8bc887b30b340b484cd0992132c6678a8d07b22f122c9c4c70b26133457947e5899a131c17b8b87054a0a9c20c479594e2105a2c9c59307a24cda2c9c3d107fa126408683990992076c0f281e7098e103420583d3176e27045ee859308e6052c19b8a348b2713242638bb7179e25bc1c086270d7a2f7c294855b2986502224cc4c90996131c5e383d117b1122e197934087ef000c1cc803d0766245a1ccc003091612641cc83df07d20fdc2c946af8fca330a1fbcc330d5e329466183f719091abe357893d0fca1e5467c809319cd1f9670c80931bdd1e5626484c707ee4a5c6f28747035e1f9425f46af8a5e0e4400a86af088a1e544a585f7237e256422f87e9076e30dc1fb8c1892b3))) (q (q (ReplayFast.packedGroup 6 0x512a21bc2a90a210f6e58a922715ad0cae1548728840b3ddc13040afa23a00fc9e14087815e286202cc059010d02be2f085e507c60aa400b860d00ba02bc68985390c4a0b6a057c5e50bc2107c1f583e30826183402e82a70552005c057847907b6475c6f082a90b82367c9e084a112ae08142fe86311ca610ec20b40af8bca17642f085e7083e0fac20583e30826192422584d50cae183402e82a7053e18dc15485c108fe02bc51b823b0462021c39b84731cde04cc4ab8461065210dc1958f4f29a21f6a230c11f1abe2e74010863118e6044c55c444b854e176414f84130816107c2f382a9110e0adc043847f015e313c1188736887715cc27a44378c62394c01f892f0f2a394a057c5d9015202b4205848708fe13e420f8a190552005c4848855086e02bc455843b0cde0b3a21dc86d151110de15480590522021a219c5730d0110be85987672025107e205938b1431103e79b86f51dd106664d4899503322692200c03528910ffe6ad882b0bf61ab4476846109390fde43d876c87b705c40b98599002e16b4057805910c50b167188ebb1cb23b342598ec8858319a44248482851b1a448d890f2840b1b6c1024271a8b207c211fcd0f0e4d07fe7de907720f63c24259906e80c70d1c308806283a7121c8a0406b8a920802031c06b0c1a033c97d82cb00c60f6c1f588c10ac9018e03182cb257a4a940e9887080c74bec031806b85960742031c2cb055a0f8c0ff828b051a02b405485f9047e4af403582710a2e0b04031406b87c607fc05680a9083e1414156828d28b62774952860d019e17e411f93f910d6180c1628487003a2f4c03541ff855a27742fc823f0596247c2dd81fe80c700b403185430b690b7616e86850d12046c296893305410b76342868902361a3416e83f707620ab21fbc6850d12046c150852d0c12082208dc3e10d1a0fb488381690be61a140c786b9080e033c6f1868d07da441c0e885f30d7205a429686850b1a1834067801f08a616740c784d10d7a0a6408d8c33090a3b2c360420984fa082443043ef851e4faa1edc12b068e474a001c0030ef503d600180f487b3000c71043cf80063f4a101c00304050f1e0018d94875b000c41643a380064cca1cdc00325d907a600181e88733000c37d435780061cd21a2c0030d490c6600187fe8607000c39e42d98d161a1c15041e78c12122a0d2c59d0b3e150c45f41998d9e260c10b813905f606940f087ef09ba06644d581e7004247fc4cf41e78dbe0d141118d47134612a44cf41998c3a06620f0c61d05f61b3ca4441a5933206744cc878722d50676410863e8333348c4cf416182c22efc53c84bb1761058653d89f91769047e1bf8b5282133aa476484491c8903f64558348812714a42c1851680bf06fc269400995d626ac03789f28007017c29480030a86024c00481608127069402f8003010314a42a180098ca22ff2001c08119c202046e480810006017c1f58d910086370c0048dd50ca2024c6de85f7033a449c6dd8673188d024e040800307d636444b387910f7a0c642198ca10596355202fc0810006017c04983eb1b21024e040805f1b9e0b641dc8b6119c1017e02f80fd0212047c70a8dfd0126257c6f5409385b235e44be8cbd0ee6024a08fc10900be03f416c80030772257c08f8de503ce0fb470c411f8772047c2218074823f37640f381e08213017c07e82d90006133426484cb19fe33b467c83b90732110c6428045174624fc5d68baf074a0ff40cc405f80be0d5c679405f80be0d5c6b9405f81fa0b6402f888f268e382a02fc0fd05b203fc0848c4116c21d141dc87751c1632f46b1850900be05941818d2c81fb058408f8da701fa36741abc50904c103f608f8dad05b2336c28f8d6d0742326c1ab80fd1a9e0e6c2194357823e326c00180451b5a0b6466d92970e7e1e741e7835687430594077844526850e6e48a87c280bf17dc22f888f00be10e400e81072432272c1d742d985b202046128c1317f230ac62087470f32232c4b38449183e22445f941a599e6244c00183e31bbe0f1c0d242d980060b646064399888e46dc41442d98a5e363a0f3c90129b5079629485430ad506961f68e1082c3047c6d040818102047c6d0800307c6002404081610f421eac70883c71bbd0586040839b1849030e4338529292a15ec28b408183ce058406183b5010222bc339819d0a4206945ff894f0f421eac1e38c18834b19442948545183215ac2e085908187002408f8db5034a1ec43a48c0d274a336a040c161000602041f6811f03c902060ce811f0102365c4bb80c2810305840ce83b31bd60f1c3d887a90e921e7c04041e7823e079c0048db483cf05841da8009186d07960f38db483c3000c1f68e0082c3047c0b08c0d12d61e843d581a580060fb41f189691b6905860b087a10dde1eac3c88c3f001234141e38c3f19ce06761f1800282c30e6c4a7816104be2ffa08fc3eb0005030e2668dad073a3032049c2cb1ac502061cd8009186e0fbc5fc400987da000e0f080091962024c00481e503c2000c266840901020f6c2f88a7c8103024c04080090186000c24885f103ca0e640018c550f2e1f8c26484c7097e21bc6a2408181020f8406140819c2200260f280c300060e6426484c705b2002404081af097e1f7c3f187bd0f2e24a462a83e10186375402f8e008103) (ReplayFast.packedGroup 6 0x12b43fd8b14895b2c6c17d81390f7e47fc580446380422c7425d8ad70d96118c9c18ac489270abc15d8cc715890a1692c83351589067ea13819f08c509ae17e8284833f00840cf826a850b0bdc58d8fe3156909ae56b92c90af5067e56b86d715ce07dc0cf8b11095a1e4c6e287ef0fd61f3c3eb857f16122c041358493050a0e4c1e08ab527ee1ae41ca840715e915fe984857b956a0be43068b1a8af30da415645758c461952143c81d258e0a1a1afc35f03c6225a1fbc01707ed15ae095947c8acb02a407141018bf204022a4ce0d254d151e1fe83f08a232a4c552832d15290f5604c83d488d3177428844018a46454214ac28b05290b76081846880c70b7403140438086100222bc5d708ad0d362a48e78846f08dc1a6421f8e6e087a113c1fd044d0bb615d82ec8a7f135430945278a4e3e9c7c084431f39149e47a844924a511a6234896329051476622945284f701bc82381e304f5143e204938a89f70ca43fd44f9890e13d6114941a89df012447944eb8166240a274cf8b252a3e9a253c5050b02129a26ec29b04b9022e045940281bb02dc66c818d0aa61fac8c080dd04c1134e2d4870f0e2a460440c885704961f22266c96d0ed1132e6998eca806f00dc6148e5100623b9a1e9c3d3080d01ce00b80730831125615080fb2349108e36886cd15ad0f5608681af0dc105f62598fc8825333ec2114051845205f43fd86e7003e10640b4812910b20f540284129899a04a42654051829607f437387fb003e1064114836d0d56101c0fa88ad099a01440b48494899b05a48b38d9b099504a609490a880a3014409590a889970144114836d0d561b9c3fd801f02d205ec69c817d22fa051c24a9339151a115622a8418892b08a48be86ab1f6634e40bd801f1d96012420c887508ab0f542034073818e01ca028c05102f63f145b08c33210d01463498b7b05361b9c3fd801f119a23444cd8ae515ce014454b44258ca20de42a18541139603247d843cd8b42005c344868d07c20f3430484c5080e07bc1b643cd87c22f521aac161136e2ec466e8b78849f07b40fe910911e507fe2d48a94826321140158a6e80a3187c0c6401d9d16007422a907928fe1be422a907920be007428783b520ce150c5fe8fbd0a4a44a439f879d20ee4df450f84490bee10dc07d91d120120f8c244937520dd007622a90790bca3ef4784803104be3fdc028801d0122402403e824f04fa0fa41f0906f012240247de905f0a4a310466f873f01a21e749ad8d2908561d3200ecfbd03fe417c5b08f0908aa41e412f8ff70996034c0688fbd20f6480c3a188090e7e1e7429180510bca08cc018905f157e0dc41da9067003a41bc2b8807f087612cc65191531a020f3437681830b4e44942128495101d007637c854317fa0ff41aa8419002200749079321026241dc01081af086d132e7de8f0920f6480c3a3870b0a4600c422a9079110a33040ac906f07be417c55f88d7239e044c83381a3114e10da21ac43523b1115622a8fbd09962d840ff905e88ab2fa47fb8fbd006a132c83d86f9076e0ee422a906720be41bc9c58d8f07e6194c78444cb87d2417c1dc850e88ab0ee48ae41ff87be0fac0ff443188aa10c47c64105820a10620dec1bd0386081a264c4752641131e0218e808083010401f8e168983141427744bf93de260c4ed8cd913d912f62ba8bfc893b484455144998c0200820e5cac90395041e0839388831f05dc3448583031d1246794945289174ee45964485855a097c2ac44738c7a1f6457f44659a2221b2230c6a717e9114e23c91be8877148c1df443788a63d7421b854306f23d8221bc43b1eb63cfc21b8f6488a710ec7ad84531e7d10ee21d8ed71e7e3d8c1f48f6709660f7c7af443b9e7e3d841f58f5b08760de42a18f5d08a72d841da8e3a88773d9479f83eb1eb610de9a38e3a881f007c00b84fb0a0a17a21bcc5e50b71064e1118192806f00f401b80431c490d8e57b89e505fa2b3202fd18700bd0bc609d92de823718341b1834728f6046c4438865015244240e882cb05e1046e08d92a486c7329c460428f926227d44fb423d8276084c0378378834b098c1414091834a17842bf80910a5a168a048d2f30122114c2f082ad0afe09d436f8363299906962da828f08a615fc11e85e109d606943a783e121e6378a1b1c6650a5a17e44a285750bf21344130432b807a14843a387430e161e64404884b0fea12ec5ac407387be101a017c4150552103414e940d0c1a14fc20682a9053a16fc2b685790656039422b82a50b4a154c00f80d1086e00bc4f98b1d10d22c62017c53f081a0aa414e85bf0ada45d42bc8457054a097c1b1832b01ca16942a98461005e3a6c7368ecd00e638c2017c2a901a200bc21d87631032449456b8af51542103c1ed832d121e37a2230c32b0552103414e853f0af20d8c7e28feb0cee3f9a21dc0d10876148c8168f3688770344881873f0e8e1d4c3ce870b08763bc477b8f2d110a46649ba87671a52059c0af8ce88877034402680a0886f40247458f0920f63ef46bb86f50b1e337a1b1c2a501ca0cac21b843b0a7e0aa414e840d06c616fc12f83290b4a154c00f83db08c2297c97e82c9140e1da429f82a922ea0d8c2df85a50d72154c00f83db058a07fc2308a5f02ce4bf496e890c88c328bc225cad50ebe2a7a21dc29d0552)) (q (ReplayFast.packedGroup 6 0x2b0457f865b04360a6c54d85a929b20adc557835108f229cc57d87eb0c420c0a169c02105670acc6258b048567483c04d8229008e0a6c54d82b31bda2b02159c5a9056e1b1c0c2865b10a22bfc1088aaf133e2bec05b8bea850b086c8a682e3129109b6307820884d7499457940a788be029a132d0f91fce40a47994237935a1062049c0930c9a0fe2116cae515d6278c8c58ae283c71b942ba40c3818639dc73e40c3876a0ee4824400f8bca003c0f180c30ac6272a061cc2f0c0e030a0f1c46902d1003e2f285510d1a05a400741dd8a8610d20edc6390a6a34920ebc3e3080d074e56a8c711631067e556900115ed066e1a187fb1c690036006826c82db315c620932f1f010506333866b111904fe0c2865b079d04ee4919054818347bc8c78b8b26c22e82053c3a90756141ca56409d867635fc1c193ca8137026c4f780a71612027458a80c10c3604ec58e8b010c5e300421687ef15ae2ad43e7846d26320bc4562841b162222dc0108461244904ee580809d162a030431b809b13de029c58482651802120456b86df068604ec44d8663004212b434785ed156a1824268897305960bba09dc09b0182029c5848637013a120458a8b11083a12a4a3a90f081832c6c060860d1639030658d813f0042030404e8b15116e029c58488410fde1f3c36486e5158a0cd4236822d156a269c1a8850b08360a6c0538b09013627bc09d8aa1016e4fb45888d931a8504fea4880c1813627bc04e8b1515ae03041ed83130652046c17b8b1d156a0cb41dd8ac48183027458a8021018212dc58040c195ae47bc0cf8dc4813b2b9c04d89ef014e2c2420a8409134e08f457a409b81360084300812b013a0f6c19491d2813b026c0108341013600840238b1b0c022c540958b01014e2c240c99073158a06540eb8b1081372c040538b0904ca026c58e809d1a32483c56b840915ce2c6c57a83950f962ad4207938d1a2203045888439083a12c486a40c1a0160f5c46d409d9602312c58a81a315ae0f6c0cf82b28137029c584809b162a21043f787f70f9e1e346388ad701822c6c04e8143156a11f48b440c190821fdc3c68c7115ae007c4d38285008d02760538b0916022c5495f8b110c36116c45b841b26462b1204dc0a71612026c04e8ad718e21e1c3e78409241e2bd458d92ab15cd0276573920f163613ec58080a71612026c00f89a70c36102457a8e1301720e543e687d1101a1edc46a869b07f5026e1158b01097619cc00f89a7014e2c2447788eb03c604cc0ee8143027e050455a82b71636030456b87fb15ce0ca47a4809d01361024376842b15ea344439f83951fba22bc12390de81831b1425d833117ce04340ba40a781822c540538c6713dd03060b68b010182008425b819b03a62b5c3068b1b287a47cc55a93f71589074e0b680a7189627ba0cdc4b702da029c4f786330c4e2ad458d943d18962b5a0b6cb1d02da12d4580416d96022c7406080210d92029c4f7801f134e086c0a58ae709c21fac3f887f70eee44643c68c7115ae08a414282f3008e2ad458d861d23ce05d414d810d15421f1c05b81da8183029c4f7812b02964712053c16d134e029c58a80c10f7e2c6c10b8ae700de4a9c93b87f1156a446475f80db016e2a820b6c16d054a2b5a0b6c0a7162a030416f8b1a818305640b680a7162a03041528ad70336046c5688b1d02aa09ac562832d23f62c020cdc3131629030657389a700de029c58a816d01820c4c1ad8ad7194e2c72060c0a7134e2c54573821702da056408d8b1d0d9229cc3f8911929220ce456b80b725822ad475f8aa0814f05b426c8ad7042a05b40678b1d1602029c1968ac501822c6c17e8b3b0c3a066a060c4c902d9029e0b680cf163a1b2c10a83650f0e1e14410880d014e074c06093211635074e053816d019e2c74365821506ca1e144068787104211d458d80c185fa14ea053c16d019e2c74365821506ca1e0c8c087871042089447784af1622065420484c915ea2c6c17e93c50c8218fc34c86170c322ad433d81550a36081c11b8de91542030405389a682db00840b68b1d03a62b5c1698ab505ee4f6c58042d382da2c7401081d315ae31c43c2880d16024c2423141d383a605b458e80210ff60ca419a8ac5030a0b4c55a82f30efa1cc416a8b0085a700840e987fb066a2b140c2816d163a196c194820b16020a94166811305aa4b4c4d39341086e1cac16986950536460440e8aa083a72c540e98b0085e7124c8a441d3804205b458e84b9041618bc08987ef0fda1c8c39691f1158a0084089816d163a082c2368335156a04e4602816b1636309c4d3806f15cd05b6306816c83374c2455a416d82da2c02053c0a715cd05b60e98b1516360084089816d156a0bec24487230f0e21dc2bf416d83a62c5436e8b1b0af600840cd8d1915ae05b425882f3162105b69eb816c8337199496492c50b9e0a840cd829685e7055458d802103a62c5436e857b0cc60a842d28b3d134e3afc1798aa1049620748c087831a322b5c17e88768aff346456b41d3963615ec010815909ae2c040898bed0fde1fdc391878d22d62b5c36f834309122ad48f1836d03d6074c14d8b110cc648f444c871289130bec47341d38912452430181d28af700843198627156a2c6c09c82fb0af62b5c43b87870e46497c580457b8c662ad431380210686) (q (ReplayFast.packedGroup 6 0x20fa04fc3eb07be0fa461980d11d2241c4787907f086e01fc01881af013e1c2c3a3801d1d223c3c018807b2102091c7e1429989162e1a146d0ff076e4382142c01f0552026c24e8363017a35d43ad876316161e0481f423f8c86125a104c6d508462b620ffc261271626fa0f7c1c70ff507ae037828483cf0a9415941e59952208c19d93f0833b14ac2a28bfc831f464c29f417986c206743c3417780fa1d64610412999d6008207cc67f16a61a7c56a94210c8619fa07ac25b025102be0bb852d12a902ae07a88188127005c0f3818f079901c62f386ea801f05e403d801d0156179400780f900e2024c0f2825f059e02bc4c48a1d23c610f40f78a851a8204245b98523283a4e42057c0ab0bca14a407c84db00f60074049811b02f2003c5fe853100e2079412f81eb05a202bc0f7c3eb027902be05793c3223a46e4a22873f0e96505c6018ea925d63ff20f5c3111b4a21f41f593c3103e04240d89415218505e603d801d015614a426080f902d201c4049825f05960bac46040f98156179442984da818b230400e407180e205e4062829b01562fdc13a80f880e30a942f280c5002e02ac0f2807b0a5201c20bcc0c5053602ac29483350c2614342fa85f91aad031600780ab0bca079403d80c5068647040f692a508e103162a9809301561794152829b1a32031207cc07b01f200720a0d36b0c2617cc237413b8da616a42e68d4d145d03e62f280ab012601ec29480f902760a7414d88c1057e082497c88f703de1aa4273413b81f2179403d813b08560ab209dc41501f3179404d80ab0126154c09d80c5054a12745c985a9166a28ba062c09b097e031407c8b17160e1b34995413b8bca026c05580930aa60a74348829b029a2e4c5068a2f290e3b1a07cc5a910d103164c98a9f290e2a8a055c5e50136158c00786470c9a024c055801701f20b6c2c0813b186603147cd83f0818b4894093812f26b60314242413b82f201ec30680f90156005c12f813b083214f411f8315056652440a089570042044c7d0413b80f602ac07c842b0ac6005c17182da81f302ac00b80f90ac60b6a055c563053207fc152825f0c8e024c05582c905de10546b582d4815707fc2b1817903d60a74152855302d20b6c05580210276082c16591350dfa105422540ab8c9a191c2b181690126097c16d8581054a14a416a8415015635ac29b88ff025e4af20ffc179042e158c0f5829d054a154c146816903fe28bc2d285a9062a25ec28842998c8e193403d802f09290a360bc8217053a0a942a9832903ff28bc91381fe827705a4152807b027600bc37e897b062907ae3238529005e0b640b4836e82f3024c2a9817903d60a9414e809b051a183455c89e11686276a146c09302f207ac1528553053a026c4f0860d043a0a3428989fe851b0874110840d01560b5c0fcc32923662cc20f5c17909ae10640f580930aa612fa0f5c5630c8e193403d86910b7a12520bcc093053227b42b1864700f614a42ae81f901ca10ac00b82ad233605e402e81ea83f315742b1807b0a52102414684150856466c0fc801703d707ac05f41f9882a005c00786470c9a07e4064858107e10b5e36583650f1220543af91250b4e27ea14cc2990ac605a416d80f905ae03443fd82e38c9a01ec24281ef09cd0b5e049841513050b5603d801c8533024c4f6428d8c8e193403d8457092903ee72c8ecd28aa38c2049c5e50a52024c2a1807b17fa34e48ca801f002e0a3462e88ad045203ec16d428d80f614a4049854317fa05ec69c801f002e17dc956888322fa03ee07c8484812701ec0bd80930bca03ec306941281f7024c13b82cb01f509de2608661062903ee04985e500f6465400f801703f2214c46c805104ed024e03d8d39232a007c2f2825f11660a3407d8092851b01ec14640fb8d66158c1658017059a0c8c9ad83ef0ab20b6a049c07b0bca22cc2b18d39003e005c04980fb090a01ec0bd828d859a014213bcfe508320a3439341798c0a08241b74071a6d601c2040c80f224901ee2f280ff0a52194427184bd00f61994459407b82f20de42a285e50102005c29486512792130403d84250b92003c1be829903fa24dc1d341dd886210da0bcc17901024d6a0bcc0ff0bca194468c88b281ff0de42a0807b0bca17241c4404180823d0a03dc6510a524dac2f285c901024f2442980ff0c0601ea07fc17908320f444e2923c8103194435f407ba66e0b3a02bc113086d00f600e8e8d06f219442f2800f1d2200f49b2947f086e272c713885307a900f67468e4d00f6389c2c68e830a4a00f41f891030656015c732407b87c63a0c746807b1c4e07742218449003a3a2421b825f01ca020445785f7008a474407f801728b648649d481f7011236da0eece83012b4df4726407b8132003c1f84057812a1624294825f1cbe0f7c741803d0a4201ec0ee808106f23a1429880571c9a307413e827683bb0f7c0ee8a5880f701ec1f08e9083bb0ff40ee407b9d0624643cd874900f50ace1698aff01360acc4f3899f05362a6c05b818d0fe2446419c8ade85a70b4c15989e7133e13242048adf15f608f457642d3933e2b7c15989e70042082c3fd83350696026c0378409160a1b1c5608aed069e06142d380b9047a210c57d870f08ea1f4c1d18399003a0b5c55742b38566126404d82d308d6329c5eb899f160a) (ReplayFast.packedGroup 6 0xbc13182a5003e0a7424e8de9081a0d8a017c02f0c1a01dc026801f082a0a9452f82a90136230407c4077854a00bc02685cf0c1a103400f841514be0aa404d802101f244441b18b932532169c3fb87790f1a2b1c0ea8ad880db1834017c2a50552026c2068415009a01b4593802f003e297c03b8a6f173e2df45c38a150d8e169c2e5881910361e0414e809f165a0a6405e929d207e092c1e08b9105ea2d241e3818724622e5203bc415053a0302036c02f009a007c20a8a5f051a01b420680a300ee0082051d36115f101de25c83310a3901b600f841514be10349b08acc805f0a34017804d003e10540368adb13e60b7c6bb922700ee2c7a036c04d004201b4154802f0cba0a7400f841514be210425c87eb0fee1ecc3c68c7113c22a542d4840d145e37741d98acf02261f1a036c02f009a0084547806d24c62b2a03bc3290dfa0eec6c1406d805e013420a8a8f170205848f7402f882a2b941468415081a013414e801f14be00bc0368d11164e008454f81d315e6112c3c585530f02247481f834926122c1a036c28d082a10340268b27053a007c52f80d103fe008454f81d315aa27b45598b1915e6112c3c3878b0272163c2ad87230f0205bc036880524c9013611080e5009a007c073811b0552047c206858d054a0a7403b809b013e085c78f409f882a007c56a81f9034101de072804d003e039c08d858d054a03fa026c01f01ce046c02682a501ea0f14598404d813e03940d1802f01a2013407080a30e1a1c2c3cd874700ee003ca2b80371fa2251c1c540e181ca00bc0078f1d12562d84774404d839a1034152801f01ce046c20a8487009a0a747fd812f013a0382097c41514ee0aa404d802f003e07fc6c1865d042e489c25a819d159a2a540f28553017a093c48e40e1809a007c20a81cd01ca32d415280e7023608840e7947b10020654443821d08e6072a026c415003e0394243840d01c20a94073811b044200bc1548251024e04bc02682070ffa06540c88e0507e20ddc14e83dd03fe510c10b8393013614446c184730b4e50ca128c1cd0ac1093e20a83931a224cb40ff41cd86520394152801f01ce046c0178415055210341f883c1053a07341278217244e1384566943f1529093e0e68ad5153e2bcc10a884f06c9087620a922703ff007c6b541cd8cba2b5436586d517c5072e0e5841515aa073410b92568397007c6c1409f81ce072c00f811b0442039408f809f054a0a7420a8ad503f2085420a82a9013609fc54f41f995fa2c6204fc22101ca047c0e582a5003e039c08d82a90cba085c14e81f9065205a40e781d103222b248a687eb0f6607fc04f809a83ff039410b80e1054a007c08d82f7005e0aa420683f11c0a11941e09361253a2c920fcd22703960a7415282a90136085c6d781e58b4e16a42068b2a83970394152801f01ce046c07f411f867646ca07fc221082a007c154809b13c227b414e821d13b607e413f40f5882a007c6b740e7854a0a7420a82a90136007c5358f050b52039c017811f072603d410b831325321fac3d9840d1bb903d6154809b003e10545358ad5092e1e2c3c0840d04d5039e2a98869070a2b5204fccad1529013600f812f01ca0b34127402f882a007c20683df07d600bc026936500922d5c24384fd0a0611fc07080e709de027c1278e6303ca098204fc50309fe081c0c8810708222422026c3eb1daa00bc04f83df081a105400f80d101ea0384073829d250e03fc16480110026121c65a847f04c218dc327845122924e2c10288e127f61a1c10f8e6f08e63ae4158804d07c906762259227093628ba07ac3eb03a200bc04f83df081a105400f80d101fe121c23f863708a209849c580f51c6a1c8207ac1d11daa2e7475c82b10b6623a47c940978c361232017c01d001e0a9401781ff053a039c070802f013e0fac1ef83e9081a105406891a5186609849c58ed50c6e0b14a28809702a207d45918805094a211c87c86d912ad025e9c58ed5027a0b140a89451113e201413290e91e6a12cc7f4402f81ea00bc04b41519e4a433c86c84b31fb500be9008015005e18a48d7852b04ee158c20687d3013e0fac1ef841501a24f044838473063503d604b8629235e10343e98d1107be0fa420a801f01a246946e0852f053a03d407080e704a24f0424f839100260b6c29c8273078a255c5d44097854a007c20a840d1a221f4c1f583df05520a142a9852b167e13040ce829d1a420bac0a8813303ea07b40fe9111003e0aa415d8275012e2e4c04d8363093a072c369862b0b4e297c1594285803e10343e9829d22220984125828485671de4585428d8552026a0ffc01f1181027e04f800f07d2103420a801f01a2121c0ff409f8c1a14bc5ab83eb081a007c152809f03a22274194829d051a489c1598a13195a4d8459542b3803e0aa46e58ba11a3a2e5a146c3eb03a20ca42068415003e0aa404d81a195aa030410a89ec818309fc248409f80420a9400f841514be027c1f583df07d21034154888b10f20ca414e834924620684913897901823ea434d81651b5e285a0d0c3eb07d2222c152809f082a007c0d0945f056628520d0c3eb07d221e41948415055206845dd9275166506861f583e910f20ca4152800f013e103420a828d1a2228e493a81a1166d0ace0b28fa8851b4754445828d035e472a13bc56304ee))))) (q (q (q (ReplayFast.packedGroup 6 0x99421f848708dd00de04985e116ce005c128949106820ec43548223023a07242438e0f22121ed48fc40178126024413e85e128ce0474158829305220f841f483ed049e0c542b589bd074a0bd459181d104be010c01b852d055a0b2400b8509026247ac4a18109048e1cfc3a387530f3230e42174131812604c2158cd0f06c1099e15886890d0a228c1aa41e3a63a4ff208ec0930bc22d9c08e80930bc2003c2968613027633ec0f18ccd0a0a098469980cb049d04ee04980ae8263279c098813b057e251c037937d1d5104762f082510bc20f8412780910239010e0568266805700ac02140938bc2024c1714131877a3f9a021c845008604c2118c1e7159d070e0b98369038608c20b7c16f20c50d862f0824e819b298c75a40af8bc202ba065c5e1019a032c18a41918b7a4fea066c5bd019a064209bc71b026d05e617c817883c3453c0f087ee86af17d433681fe83330d4c05b8356808708640e64041898e010c020402f805e06620c8c02f0321046e01788f8821700bc08d4093805e024a00bc01702150b4e01782d283c7005c0f14355802e236a1a5c02f0af10cee01783f68663005c253408b805e022a039c02f00e504c60178130865700bc9854325805e12fa191c02f06a90416017810480b300bc02c431b802e0ffa031c02f00c500260178008862b00bc71f4311802e2442107c02f041d0bf60178440817f005c05f42fb802e22e217ac0171591038e00b80e28017005c00542f3805e3b0a178c02f0e2d0bbe017855e85db005c54642eb802e3fe2172c02f0acd0aae01782aa85c700bc6f1414d805e053216fc02f1f310b6e0178fac85b300bc6a542d7802e398a16ac0170c590afe01785de818f005c06342b3802e20ba158c0170d790ab600b8a5c855300bc50642a5805e242a14ec02f1acd0a660178d58832f005c0cb428d802e23b2144c017120d048e00b8122850b005c16d402b805e00aa13fc01710fd09e600b887484ef00bc4c24275805e5002135c01710b9099600b885484a300bc156424f805e1062118c02f046100b600b802c848b00bc4d54237805e2692110c02f130508760178998842f00bc4d44205805e265a0ffc0170a2d07e6017899283cb00bc4ce41d9805e266a0eac02f1345074e01789a0839f00bc4c741cd805e264200bc02f002d072e7d28f37035e43ea0b4c505075e0f4a00cc1691d2600641f48ea0803305a474983df1d2e00647148e9d0966393a0b4ce4f07020064007803b03961d1c3cc8b6126fa247484e8e9d003238a40ec8449039a080200cce4f001e05a41f58e9d1d26300c4398201003242742b2823a839b224474c40e781ce026a00cce9507d600620e5c51f252e092471441a19866427207fc5e10bca0fac07386730b82107c7298da3125d030e061904320760edc73a40e7882603fc0d0835d01ce0c4c57241b79f822d8483140e18436084c0708b7d0c02283a07fc5e504c2092c20981b7081603fc1548ae515ba266c36b8548827704ec5db8bb1095e2efa0dbc60d054e2df45c0871105520a9c4d8821b01fe17942058b770b5602dc5c0928f0fd64604122828883430a9c565419d896a2a6a0cac00f078506462f084091c7d05f6007826082eb0cc457c416fa6fa3f020a3c6610cda0d2209dcbb9095504de918878f13924b6201dc03b040204dc845909f0892051a09bc13707d2428a09bc3eb213e3c541ef817d212900ee7e4813700760fa409d4137826e0fac8454137870204dc7e4414982262a6a0a3d37d1f9100ee78a810d1f92428c01d83df0277422c09bd37d16c2247484e8891213100ee901874310121d1c385873f0f3a148c01d9095096601fc2b88cc126e6328c8a9859709ee08340c385a7036e1cbc892413587461faa097c2f91561047e92b8d6a8237005c4a69243146d03c632d88d481cb00bc01180e70559023e53384bb1701008e13e80e51732046c260802301e2094c0a48df7126e0bb435c827925f1008e5cc825302360a7475f80e70036008c0479339046d046e1b38b9881e32734047cb992222094c07881491bee08ac35c811b0026023c775411b9bee1ae4129814905da046c67e40e5952e44445cc8253029237dc17686b919fa039408dc27909820982072cb991bee1ae426b893701ce0a7475f801b01ca115207fc29f152d039e2098b992222039c53b8149136a50ec54792c9281d039e20580e701fe2e6475f845923c6092c4c38d750ec61fcc341811a81ff2e640738ebf08b20aa45bf840b01fe046e20989cc81cf2e6475f82a918ce039c5bf8b2916fa102c07fc9b123c6092c5bb8d750ec61fcc61140e79732039c31985e70bb20a842058d11064a198c07aca8f14d9039e0aa89b481cb34cc1d7854b24950386106821914cd034675580c1a80e0ee485540a39882090462b803b1e41027e17b82e480ef30cc167401f986605ec23c801f02ea051c4b8401f813e007c907841907be238c8fb90f3080e1aac359807b00ee4a1a04fc09f0c1e2d5a04fc17b24d2483c00f801708f210641ef92870a5e17e400884c512fd01de008820480db04d409b86f6809b00bc65187af22a500be036802f04c6013400f8415054a297c154809b013e01dc56c8acb0ab60a7409d8a94813f0aa404d8415003e2e4c07c40778d061fac8c0804d0552026c036801f082a0a9452f80f900da) (ReplayFast.packedGroup 6 0x306a05ac4cf1cb5029e05a80da81170914102832d0439021e8688ec080fb160ca6240318b82039c205829f054e00c42f2808700fa07e40f28a19049635d43b187f30f02499481f83b703a600f4341823718ce0f0c154407d853e01f4043808b0626029a045c40b053e01f454c80b9010e179404580bd13b608f419c8a9d22320f0c3f88683153d02f6045840b14324e2c14f807d15320adc15a8a91153a4bd4053c413153d022e205829f00fa2a6405c808704320a9c0188aa3093a1b4417c8a9117e2104c0108a9f244e204c69381b3035a0ee43e38a9a80fb021c205808b00fa104c1c68af280fb102c045807d15f201bc4f28031076e021c10c82a71432092c9c580a7155a02f45778c67056a2bcc0cf8312817b2be436582db24b618840a187d10faa1d843b8878d05060b9c1b28c7104c60abc19481291c09029e5f8841300424a34579407d8116102c03789e505b6021c153860d00fa029c0cf8a190496104c579931b244e1fac19480f32302069470440a788160c4c2098af2811700c405383b724ca1eec3b2808b1ae9029e2d5808708ba022e1258a18810f102c14f82a700622b3454a821d08262b5410d808b1ae244643f880868117087410d83b724ca1ecc3f5808794e62b6c611860d15b101f607f856a807f0f8c9184031881600c42e080e7007e179450c938b1dda0fac729403194324e2c03e85c101ce00fc2f282a71fbe3974729837300a600c41ef8fe100fe3fb404c808709e214645ab8f4d0e120f546d582c901da3ed2043cfe100fe3fb420985c10ba6454c0d988070f3a3fec25884f680fb00fc2f285e11fe100fe01f85e50bc201f40438f3d00fe029c81982a70116104c87f8abb1f562d5c28c83bf049206cc39f8ffb0f3a3aca053c0a70826179403e85e1053e43fc09b8472814f022c14f80a704e6004c94340a78cca0cf40a0408b943217842f2807d020e102c49d408781fe017415380a7010e03fc1a482c912ea029c07f807d0bca178487f841312ad021e05380ff0bc2179403e803f00760a9c04590330dfa021c18382c323321d4c39f82430a32184a045c5e10bca01f401d82a7014e03fc37e808b1a120b3c15d90cd14320a7c685892f16c1029e07f80990bca178403e8e1b210200fc15380a9015a104c50c829f1da6032c125810b029a029c01d80bd20664d2444a840b010e0aec13b81ab117a44cc14740bd806a0214120873f0ea61e748cc876707960c1c18580bd1aea2cc43b1815f03d1029e2f2807d0bc23b4c01a803f053e042c50c80ad0152068c84081c7037e071487f8fab1076029c0b2802d206603a40428757023213b438c879d0f7a0f2c1c383f321ee040c19d407d807e170403e40a7815a02a43dc85051242102c02c407d8ae234c201fc5e50b8200fc01d807d014e368c33b90ea814f26ec2f2803f007601f42e08d311b4615cc33b902e80fb179401f803b0bc243bc2f085e500fa0f8c79e407d8bc217944dd903300fa240c0d990fe807f17942f0803f21de0f7c2f085e5007e43341668fab26fa112487f403f8bca170401f83df07c6029c200857310164d7c3a48c411e41029e4dd85230bca170480b8b610816029a01fc5e521d617942f0803f1f2a060c85b83f126fa03fc0e384130639060e2f2803f18663e5201fc5e50a46170401f8ce31a6229c43a3856d20461c2c2f28da91e5e06bc05280791c39042e2b685772489029e620874310124df48a8902f082e40ac22180a7204d041e2f285e1219a2d847f84095847602a417a406d805653640a6403d807a3a0c03683e91d2101b6726803d1d0601b41f58e2680db00f47418e8d09660f7c7434039835e00e49a8403d807a3a441f6806d1d1a025401e8e910a5a005c2248443086e007474492ad08ea4daa036ce27007a3a4400b80cf0d1a3a341868018807b0e0401e8e4d020e05f201ece4d26fa00f41308e8d0892110c21b801d1d1208ec2fb813b0382166403641079c4e3a0c5b092030e7e1e7412f837f0ede4e2c6648e8680db041c41d82f480d3044c085406588ee499a014c5a9016e0d4c10d9299264e32b466c81e30fd61fdc03280692302464440e857300fa01b40c48183005101b61e38399192601b43a84183816e06140c1828683eb12e426f87ed101a1b249c14105853e04120b5c06f11ca05aa0f6c24f07be43ca08dc2ef023501ae630895100d5079e0af883c83370a9c0f341559896066a078c32f01e1054e2e082088213178408440e1843203820a0c5e1171104ee0f68226826310ac00b411d8f4a0872085c213066d04262e8801681eb01bc1ad40cd89fa0cc2065c12b05f502fe12783eb07be1bfc20340938b0e0a12047c3eb07d20f7c79a8fe921fa43e425990e880871edc24740378422083411b40178276003c1f480930bc214b42d1857d279a130c08e80370296519c0aa815303fa07d400b858d04c2097414d83ed062a0a3416b82dd12ae012c16682cb062e033415c86fd045a1bcc1dc9098806f047401b92e7181e1f8423886b906c2032c13040378126047401b852d028100de08e8caf023a189c00786070caa1b9413080930bc214b4261800f002e153c1f48037017e482c1a44037802e024c2ff86fd213a0c8c07a808f1c91005e2f0801704a20d041d886a70d525244111809316ce047401b83e7015a02a40858e0f27f2)) (q (ReplayFast.packedGroup 6 0x29e549811513b606dc0b78a9f013605cc55288b5116207e455184fb0c021b1c32d8021030a2a6c54b80f109764d0441b810f169a06e408b81110e2a05dc03380a6836f312c4ed4115822a2a940db8065153d06de0d88115031718345524115822a062c54f949102e9062e0108a93022a026c54f832f03ea07e208ac09b018a2a8c08a8a9703f22094548914905921fea08ac0c502b2192a087ca97106a205441988210b8d036e0b2810f022a036c06b80a7031506d6112947b100106c655180ff029305240b7c1751549052662589db03f205246538c4b0d9e008404d816f08da2a4c1a78185153606760c687ed0e5a12dc0da835f01a6079a0a4cca71896008400e84d702de3b3c1658149086d05d60fc8aa301fe05d40ce834127f106764ed809b0436067434f8a96833b026c8a787eb0d9206740b7948708da170c31c83a3152506768a787f1102a1fb440686c90b961a6c0ce867882eb008407f8aa30972086c04d84df0fda20340ba8a9308da2a4430e809b23ca156c54b417589721b2432d832f0cf905be0b789da82e707e410d8213041a2a7c24c89da82e3026c4f0822128ba27920b4c16901e505be0f08a9082a71c0c17b8aa6825b026c5658d5f0aaa278a063c7fb018d04ae67881b716c20e3c82c40f581360a645358b531aee09ec07a8ad481bf197c0e240839ca6251c04184751f65020e4a3847f128e394c079840508ce020c06f81b28107216c0d9406b9ca6251c03584791f6501ae4a3817302e2394c0a9826100c206c4176405d819601cc007812d04c205d402e812b1e8e05ba02ecc6702b2032c00780f307e6005c678826104861cfc3ce808300ba254c3188f7b0ede3de463e8f7e80bb056403980cb18ce003c020801719e2090c04181cd0e86202439f879d01e60fcc8eb814b136a4924095816f00d60f8c02e8957088a19cc8608c472161017686590b50ae234a42cb90150ce60172035c1b300d631e419341cd9f02418c85f8ead07424322041d37d01060ee42934083a6fa020c1bd8e428107300c0418ec482df05f40c18da482570774095816e836316640d9417588fa132a0a9c15300e610240ba41538196003c0a941758c02019404d802115a6319c49c854d17b605d20a9c91d213a11dc7d9412d91a6003c065812d1f662472096c8d30c023ecc31880d103620082065cc33019601942978c90819730cc1ef83e900e614bc00780f300ee09844718c910bf22774203854f01960a2c393412b82a62e32039c7fb039a01140398c330365049604d8b1f163209144268aa480e71fec02881cd025a0494095822906da1aac349807300f61c8406841cd8ff613d20ddc183118106ce00b812682d7044c0b5419fa75e0b3a0ccd18d202d062e0598daa82d7084c0b5407180e2217a0c3c20d041608820c0cd430e3652f20abc60704d9054e2ad809a827f073c91381cc824f151c07940c7993a4dbc27c40af80ca02ba056cf8905d902a607f8335052900b605680a9005901665728abd116e2baa022c2cd008a08ec02880de808b01141118341193a0ec40f7812723821a9c14d813f018e01640be413f837604ac0228207015209940718481255a128c1f58473282e302a099c00f234904be26f87ed101a196c19791a2820f3fac5b090c68193083409f40c58ff60b2411786e9032a031406480cf0ff652441f58ed500ca483c0d9829b065218dc1ae860f02fa4a1c20483df0022005413a810705a2096c11a828902660084097811313e627ac4f4822113b6061c66b820d03321f72097c43706021dd43a282411e9638e425d8008820f3ddc0ab8657040e06040838aeb01ce278c3638be10041041e04d8021121a041c3638be0820f23c458640cf838e4f02064c065085602bc032822f0ff6065421581b30536031403d80c905024f04204832a81930cd4a4886370a4e3d1c0ee8cf106ba010413083051a66026c01081130c622bac54b81db157a1b1c25d85a90759031616687fa80cb1b7406480650c221a3c13587fb01fe095c0be40658dba032430687fb0b1a10242ce85a1020e0194064812f0ff603fc2ce85a1020e033c1f6860d0042031439280910b7623741338482825f16741aa40658136054c072819f11820a942d38065017232ec55b8395025e1532062c0c90ff6183436e92670189041e30686dd05aa0b04a1540c98d1a0324306810704c1032606481fd03da183408382090dba1a1c361824b0652097414d820306aa062c2db828b06fe1dbc2c542038dba07b434386c304060972104c6dd0d0e1b0c30681ed03fa097414d88c10407019430683550c1216dc31a41fd84aa0d0c07f41ed8686060a031c063059d013e42b881d009d03669c99161042649c41ce9345168e02e430d912324a203620f4c445095e401c9ba906c83cb0a5c2c385e28037004400d827883c709f407f41c78a5e356a08dcfd7208a1dac86040318062046a0e2c031046102fe01880be838300c40f6401f8062007a0dfc0311bcd06ce01882d2835b00c41a5409b8062026a039c03100e506ae0188324823b00c408e41a580620bf20c4c0310ce1060e01882f2828700c4177414180620b9209bc031055504a60188a1a823300c475b410b80622292083c03110a5040e018865c81ff00c412840f38062093a074c0b70426080a065c26b0b1607fa05ec0b70166) (ReplayFast.packedGroup 6 0x24031852300f61d143ba82cf0652026c05f835d0536029c2cd837f02ca0c1417f861d016502fe07f827d0b6a02c480b812f0ece0f8c85b40b18136156c56c821728ba489c57b84090251018e002807b02fa18c43b7859b1ef209f42da87671ea1002600282cf00120f7c015860d00c60cd41a080c500b20082031c005059e193c943801300f61924470860d15d6181c008852f006a05f4120873f0f3a0ca40318183034a2b7c53b803106220f0c23d831b06ae09fc6af81e90c15018e31b8005250e00441f5807b02fa02c493880cd0a1225c42668c5d005900ae00282cf0056005614d8014805700140be82cf0652060c5558acb02f22ba2004c0050a5e148c01a817d04821d0c404824b059e4a1c00883df00120a6c1b4833506820d0c053859b004200540cd8607018a007c0798a870352064420384dd0226018c0c740158a5e13e42048102801300141ef928700260044297803502fa09043a18809059e0ca4015860d0c9e192447080150a12153c2cd938b12e213341448409089e31740a684730cae002408f82f0802b0014167817d006a09043a18809005604041ef8329002a059407f90f3038211ec0b84015800a0b3c0be803504821d0c404807b00560404327928700261924470860707be005400883eb0a461cfc3ce874706523ce41388119025a07a425a80cf1a06114c8a48475027204149fd80be827304fc03789d4825b001448283f51df9046678681af076e3c1a080c005059e193c943801300f61924470860d07be00441f5852f02fa0ca421b80b1076e0334284854f0b364e2c4b884cd051210242278c5d08e635ac0a6865724ae0022066cedd1f1612cc7c240b1819a3b82031c0b103ee128420d844d0f8a460442b9151050500ae03e867300ca018c0778595005603e203ed287002214bc08c8bf700fa0b0414993fa81df0ca40328183004901c603880eb98ce2302074c0051cfe3b046978e7281c30f7c16240cd801e3e9c1ef81488177400c610906480af38dc44593511ce5001600283eb05920b2c0e882cb00ae0b2409e4057800a14bc2fc82cb001e098416480570b6a095c149825303fe03348eb92930175033629782cb01760d5c26a842900ca38d205dc1c7033d015e007826105963b5412087450eea0b2405380ff00ba1fec0d480571a1613e43fd800f00420b2c30687210371015e3fd802105960b4402b84f880a3014407f405d81fe1fec0e7404f816e02ec050404b80ca18340128a76801716a40274005801e0b2c00585b505920984129800511be0a6c1498257055e012c02e817b23ae07645558acb01c203340118e7b15d10336306864f0c1e0a14324847908f62bac38280cd15ca12d4305405d84c2094c125829b013607645558acb13c6357c3aa933105c1012e164800b0b6a0984129800511be0a4c12a82570536050c074817b0096017414282b508f605a2074c2c90bf2002c2da826104a6237c12a8257028603a4765873b12e223043138caf029e2e9c14240e98592237c0cc81dd01360a74460860d0c1e13546c183570d8e04040a28b3109ca35ac6be84eb1a5500161658004805b2aac096813913c5001600582c915be09840b687470e3a094c12a85b5053609f40168159000a012e0bd850912e2317402e402d805a279c03a801c805b00b4130816d0e8e1c7439f875313ce012c057c0af002d012e9be804a80eb037c9aa404b86b21d9c02586310ede3de2025c3590ece0104075804b02ca0dfc02ac76f20b5012e137803d02e63abc14e815d02c602640bb402d84c205b43a3871d0032080401d819d00ea28248288bd10b62346c077891b2105002e165800b01fe088c0c982c901d2002c164817d057a0964016804b00a903a6707819e805f3e040ba8eac80170b2c164800f01fe1fec1ae8021013605b43a2877f001605f468580a7055e073c0d481c5036e19cc3068333005e061406e8ab301d22c5a0e7c09b01fe029c0238073039b076406e8ae4838b0b243fd835d0042026c0b687450efe06a40db81b1060e0ccc39081b905be037457f8ab327d22c5a0dcc6370336044c2748e46800b2474318800501a1002e15d82c9001e17e40be82e901fe1fec45d817d0042029c12d81a9036e06c436f8611001506de00c82010076282408980748363026c16c80dd1585015e1ae863703360c0402b41a98136088406e89ec833b0064100803b213a346c6a84199869a08020c5c0e703b22b74a358aca82ef02f41cd41758d7642b20b9ce2b1d5e3084733416f9a2e045409b414989663e52085c0f90135040e1a1836b0216184a059c6cd0b524852031c34700c5009604d82a51ba2489c0128ad8814b026c07a8ffb04de35ac6c1829d0206489c25a9327199627840ef80b3033a0292097d0cd03323c8208bcf11231a403208ac29b014d043e04d801d08f203e2053c10f01fe233c053410f81fe045c087811508da03fa08ac149025e043454f81150d922a5c4ed81eb03f104be54f8115029203fc54d8175193a008404d81f90d92276c54883510272044c09791ff040206a40ce4149953e04540ba804701fd045607f818b022904be25b81131061045654f81490229045e19a80a6822b06c459c41118cb6468a04fc2f7013e4cc43aa410f81fe029e5498115036e029c0628a9f01362a940fc810f29220082087c4b9025d))) (q (q (ReplayFast.packedGroup 6 0x1e64015870b0e7e0984002859b05161dbc01380a100ce00b41b88c39084e413c07b90f6805b411411c90c080573c8c61c8f3c8053000c03d800b006a08cc678892f22062d8439f87470e8241946d88f23215e433437787010de2014c8b085af27260e74938934501aa034c0ed815f0b4e02ac7474023801e098414881bd0536083c1298049065210240e1820709de065c025810e8017003c0118b61000600d4a22873f0f3a1d4c000800504c2026c014827d0b6a0a6c129829304de00ac1c982cd001600cc1f1807901121f0460d831f03e2403480b9003202219cc03185c300fe327c021808a8017008c5b0800b000600d4a22873f0ea61d0c2918005022e00b42b490128067038c518402b84c2094c2da851504fa008c0058001000a0b34015809903ae03cc0c5806506420e7a015c0010006008c1668b61006a51143a387010e7e1d4c3a18523021a0014097812b022e00ec0168569201d00a600080ff014e026c011800b046623440ec82cd00a21fec4f1802915c9008e00780230016000c01a94450e7e1d4c000800504c2017c3b7828b04fa0b340d0842f0772412c8748d2f2055008e001800b001e3b2a005c07b00020984005804502820252005c02b04c2026c0008003006a148c086803316c2002c13e82530b6a0a6c137812f022e170c2e2806300aa076c18187eb004500ee01a9393274649c2016cf0108663bca011c09b03b200b4011818d039211ec3068b2680170014015826101fe01743fd800b0e72342c1e484808017000c0158033000203fc0538261013600d4a2287470e02092c00587630fe6043409587fb00ba06a40b3929915c900ce0158261000600d4a22873f0f3a1d0c2918001010209f42da80870a124e2c1f9803300761dbc04785691946408a047c0051e623c0c0f98ef880674e2c1f98523006a0ee408b876f006615a46519010810f001448e80c312ba093420b4081800a098405380ff00ba166c3fd80c702aa4fc4243891d036207948e3407f8b8a076c1a240638ade19d40f8405f800a09842cd8eca80673bcc6948f1a80570b34000401d813605640379355023a08fc10b40118b6a029a006c32900de003414d89e102e2489c20489ec801b03fc0d580c5000f026c05380ff0b5202dc1a1881d0eb646040408b1e800730cc000c0010006001c008800d16c2003c8664011801e2582006c0010006001c2a9800992c2041a003c00100062494002803504821d1c38e83eb1f4a41340e588a8800705f412f8001000600d412087470012148c3cc8c6d000e0034862400982fa097c000817b000a05f4003800d1d960074030854f0ede0ebc2cd914900110036007808e800f0004001801102f600140be8553001a00ac765854f0ede166c0c485b5000d00ae000817b000600444f1400d8002000c008817b07d600344f1401182ca0072006c553000205ec002817d003a0edc1ef81510a9e166c12980098b6a0a6c46080078a720a12001c001000605f412f8fa28007000401a82410e8e1e6461c8f7d07d63e8476f84b307be3e42000c17d006a09043a387990002000c1c0807b187e30e48cf892f12a614244be90f680070004002807b006a05f412087470e021cfc3a980031f0643348328033215e1dbc2cd90b904fa16d43b3901880070004002807b006a05f412087470e161c0439f875304960b3c19483eb00060f7c94380130012001c01580e70c6e183432786491a4a2bac47084f30a6614d436385cb101e20448c083a3101a002c13485571df6009c55d40099e7a43fc47e90ee800f0f7c00283eb0a5e000403d803502fa090439f8753059e0ca41db80070a12153c2cd938b051209f414d85b5081202c4306847321da1d9c81840078a3e021c8ea8421077d000e00283eb000201ec01a817d04821d1c385873f1eae3b8c7d5851f250e0f7c0088fa91f2e23ec1df807f0346000c01586370c1a49c40b08f8f081239a2001c3b700ce3e3c11c85091f3d0006000838100f600d40be82410e8e1e6439f875326fa30fc61c80031806111c003827d0b6a0304284876f21ca1d9c813400780f600142cd80c080074df41c0807b02fa18c428485268003148c002807b006a05f412087470e021c7412582cf0012017c006809b000e0d7414d833506820d0c053829500420d4c2d4800b0eba1d843b2880d000605949c8830500022bac0788abc8007148c120873f02fe00148319037200617140768c8d0bde0c6429a85eb1eb2000c65f4007800a01ec004805f001a148c01a817d04821d1c380873f0ea60b3c19480ff04fa16d402a86bb2722001c60d900f2716102453b405580f616d413e803502fa09043a086f10e8e1c0439f86ef0ea6418c05d900301b21d9c02a9058801b002402f807b006a05f4120873f0ea610dc7c081db013617142e1800d01fe0694072827d0b6a095c26a82851ea216143b38f78801b325c0028f550a4600d40be82410e8e1c0439f817f0ea6092c167829b066a029c14a800b1ea21d846468345061e00342f7405f8012148c002807b006a05f4120873f0ea60b3c03180b30c6e017c1ae829b0682066c2cd802102260c141bf405f800a01ec307860d006a05f4120873f0ea6018c3a3871d059e03fc0d2814304ae135414283570b0a051c0d183f101fa017c09d837f02ca1c1a059c035000a05f4120873f0ea6) (ReplayFast.packedGroup 6 0x4a00bc55b0005004e5658ae5251a2baa002c07b0026078c006801700ca11dc3008021003a0094065826100220d240c18d33008236940028a3b096212ec589402580ca003423b860100c6007610780e515962ba45708a8f012d005e00981e3001a007400b80cb04c201541948183028234cc024820f004a042a00bc013003a005c0f1800d04c2018c02a803f0306050428480491b4a049c11d8042803b03945a94013801a11ec306801308f2078c1308d3300a9004e23d8a770bfa11ac1cf400d801a004c007803d0136098401d824b0306007456589e315562ba410a942126624c4a00ec01d0311004e0068012803301bc0c44013837605f2006c1e300520654006800f01360044030805104c2014c027824b00822b2c0ec89e31556027c570400d801e00a40ca86e300ca078c008806100a209840278053049600d406f8d5f053a360c02b804509ca0fac10f80050976008415983df036a006400983b7001900a6014860d01e900a6007814d002e078c008806100520144130860d0062013c02a8d831ad64e2c015813313020a12015c09b0d8e0a7494c80df0fee1e340158e030c1e13541ab815313bd00ae04d92990fe244643f7872313c2231446481eb02d6036a014c60d0052357c07a402995ca2b2c575928d004202741cf8a76804f12ec0884013802600aa00cc019088a009a009c029005e07ec009406384c234cc022403f807a00ec1dc803e80ab0154022405f9866017a020c03b007a0edc020400784fa001a030c157014d0006000808280bf0004035405d84fa049202dc27d0301015e0008bbc80ab0704053405380b6029a028c515014d013e97c80a6809b00044a3404b80023502024c123014d01160008e52808700047a3404180023eea01fc0011f7100ee0008fc0807300047df403584aa029a019c0011f8500be0008e38805b000472e402b80023892014c0011ca9009e0008f44804700047a6401980023f62009c0011cad002e0008f4a8013000401e8fbb067e3ee2002c0010169000e7f4800180020fb400140018016000c00080050012003c1308cf10026090c2cd8d330e7e1d1c13e829b04a60a2c3a9870b004600641674023801e0984000803d06520b34020817b037618341e180a4803300cc0468c52802700047658b611d5100260018099000200f4002817d0026153c2cd938b0052461c14d825305220a2c16788ab00120ca41a4803f14421dbc20481bf004a113c30783568027002c03d8cf104861d1c3cc873f0ea6000c000800500260b3c00c83e3004616d42808d08804700140748023187e39d45d983091ccd008e00280c3082e2224758401382fa002c03d8cf104861d1c3cc873f0f3a1d4c0018099000200f41668013013600241f18023187e07645758eaf1cce3a9406b80bd0d8e134c3b3402386ea010400080050466030c20b863101a23ac40768c031a52021437b83971d45002e1f58003801e002c00b8261000200f400280030b3634cc14d8253078603aa001c26100160fa4051873f0ea6005c032858d0496000404883e10812008c13e8027015e000a013c4170ece3ac2011c09b014e03fc16d80c524fe1b1c3668b1e801709840058001000a166c13e828b01f6002c13080050b360a6c6998001007a008c23a8c670375008e00581b30016008c1308001000a166c13e828b01f5008e130854f00c20014284859b271634cc03b91870536094c1498023000a01dc1948261000200f476a852f00120904038874708ea317438580a48017002c01380a31d961d1c3cc8c3f00023aa2013c00b00020382009c2610b6a02a2005c01304c2002c05187470e161cfc3a98c290496000401e809b004e2d847578c091c563ab401581db0b861714053804f059a215c00c876100c60d12013c013001624bc1f8826111860b34043401384c2002c05187470e161cfc3a9824b0002009c20483f10782230c0098b6100560482009c95d002618c2015c27d051605ca013c00b000a0b3c194826101461d0c40487470e161c0439f879d185233c4000803d013600240138b6115d600bc57281d914ee3abc2e181db04360cd455e86c7026a1382013c95d125e18c40268eb11186004e0688039082d002e2978261000200f40028b5707be0b3c76a92870652090400987470e16002c0328409002a181c06281e508ea11ec0d281830062015c06784d51abe07fc0b8814700ea068c0139351087639aa013ce231c66111471740158a5e2d5c00a807c801700142978b57059e0984000803d0382029c00481ad01fe002c00f8341033606a401087210ff100261a1860d00120392005c52f090e352423e8bf702960baa004c3430c1a03ba000c00f04c2000400b850f000200241f48ecb0007042409882610496005c032858d000a10240018321073e04da004c0af0001000e00b806501ce2bac363858d065205bc0ec4001801e000c1f5800b0002009c0048261000a00a62a7859b230e0a4442d823a804f00d400183eb19e2440c3a086f10e8e1c0439f86ef0132002c4978b6120ca433485791610b5e4e4c1ce927102ce169c05c863a8007000c013800f00160022013c07b0052000c0058001006a00141308cf100c2153c881873f02fe0b344488fcb004e2d8483290452182046c64c830908060b4480c809309ba2e62013c00b000600d467891030e8e)) (q (ReplayFast.packedGroup 4 0x314006800b000d003604d821703b208842ad80108017026c36385a906a602dc40e9181101e002c4f18ae9157a057c00886390191002e04d801922dd001e002826101361b1c08a80010ff60314032840927160b6c00a84d3008a443c0ec4003800a026c0628065048a2c7c4f982a315d50006007809b0002000c0ec8007002e085a003c005000608dc08a809b0b5200041a981330c1a33ec37294910542091401086150c4e22dc01b8205104e0cd402d81d4800700140008115000e004c0014007800a000408a813319f61b940cd86070542189c0038229003e011c49682cd0095001e00294910042066c66680b70136037457289ed16ba01a2000c005003604540008c4b013616a4130800b0496003402e8073224a0d040038819004208dc3f980372531006e0028115000208a400f847900c6002a000c001090d004e006800a802300ec01681650045003604d81290ab6037410b400b839a026a000c0052922183408a802104c206a400582cd05964fc40f291c71866000402c400b800a5244010860d03361c84089800a800b003c0098005001a0044115801b0c020194633897100ae0072009c00d241e0046002809b00da004c07c80e5000a00340bd81e304c20044026805702820fac3b780ac8027003400294d9004205ec30682cd00be) (q (ReplayFast.packedGroup 3 0x421580050002000c23b809b018a01940038b1f15d62c345ed840915f1001e0028001000611dc08a87fb0682008419488cf018a003c04d82610496002400382168013026c2d4881d0eba4604406880f00122b1c0138b028013026ca3b8abd01e22b7a003c1d928ca074a001c00f000a026c08a800100061b1c130824b000e16341f48d17000a098408a80010ff603140ec800d008a018c1638658800f00141308001022a000c3fd83410042026c0628065000e00cc01e858f007210241668015271610dc00680450012056c0d781a707b1001e00280010ff60b3400282610496000408a80030ff60d040108187119e) (ReplayFast.packedGroup 0 0xa)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30739 : (runProg 6 (evenMask 217) (s30739,get4 s30739 0) p30739).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H4_R1_H1_R1_H4_R1_H1_R1_H1_R1_H1_R1.H2 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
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
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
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
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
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
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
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
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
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
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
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
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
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
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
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
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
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
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2087 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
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
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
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
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 32] (by decide))
  have Z2513 := (m.upC 48 0 [49, 16] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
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
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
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
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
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
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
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
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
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
  have Z2965 := (m.sepC 57 (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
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
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3089 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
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
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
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
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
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
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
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
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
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
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3910 := (m.poolC true [21] [16, 32] 0 1 (by decide))
  have Z3911 := (m.poolC true [21] [16, 32] 1 0 (by decide))
  have Z3922 := (m.poolC true [26] [16, 32] 0 1 (by decide))
  have Z3950 := (m.poolC true [42] [16, 32] 0 1 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4059 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4125 := (m.poolC true [13, 21] [16] 0 0 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4127 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4253 := (m.poolC true [21, 22] [16] 0 0 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4255 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4256 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4263 := (m.poolC true [21, 26] [32] 0 0 (by decide))
  have Z4264 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4267 := (m.poolC true [21, 28] [32] 0 0 (by decide))
  have Z4268 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4269 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4271 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4273 := (m.poolC true [21, 35] [16] 0 0 (by decide))
  have Z4274 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4275 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4283 := (m.poolC true [21, 38] [32] 0 0 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4301 := (m.poolC true [21, 55] [16] 0 0 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4303 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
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
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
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
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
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
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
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
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5886 := (m.poolC false [17] [30, 46] 0 1 (by decide))
  have Z5914 := (m.poolC false [33] [30, 46] 0 1 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5935 := (m.poolC false [43] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5967 := (m.poolC false [3, 18] [46] 0 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5979 := (m.poolC false [3, 24] [46] 0 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5989 := (m.poolC false [3, 33] [30] 0 0 (by decide))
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
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 43] [30] 1 0 (by decide))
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
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6039 := (m.poolC false [5, 18] [46] 0 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6051 := (m.poolC false [5, 24] [46] 0 0 (by decide))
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
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6107 := (m.poolC false [9, 18] [46] 0 0 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6111 := (m.poolC false [9, 20] [46] 0 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6127 := (m.poolC false [9, 29] [46] 0 0 (by decide))
  have Z6129 := (m.poolC false [9, 33] [30] 0 0 (by decide))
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
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6191 := (m.poolC false [17, 29] [46] 0 0 (by decide))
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
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6258 := (m.poolC false [18, 34] [30] 1 0 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6262 := (m.poolC false [18, 36] [30] 1 0 (by decide))
  have Z6263 := (m.poolC false [18, 36] [46] 0 0 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6274 := (m.poolC false [18, 43] [30] 1 0 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6283 := (m.poolC false [18, 51] [46] 0 0 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6319 := (m.poolC false [20, 36] [46] 0 0 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6335 := (m.poolC false [20, 45] [46] 0 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6415 := (m.poolC false [24, 34] [46] 0 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6418 := (m.poolC false [24, 36] [30] 1 0 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6439 := (m.poolC false [24, 51] [46] 0 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6451 := (m.poolC false [27, 29] [46] 0 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6475 := (m.poolC false [27, 43] [46] 0 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [27, 45] [30] 1 0 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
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
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6610 := (m.poolC false [36, 43] [30] 1 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6614 := (m.poolC false [36, 45] [30] 1 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6658 := (m.poolC false [40, 45] [30] 1 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [30] 1 0 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6701 := (m.poolC false [51, 53] [30] 0 0 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 45] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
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
  have Z6892 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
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
  have Z7137 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [20, 27, 40] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [20, 27, 45] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [20, 36, 45] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [20, 40, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [20, 45, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [24, 34, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [24, 43, 53] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [27, 36, 40] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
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
  have Z7784 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  intro h22 h44 h68 h82 h84 h86 h88 h90 h92 h100 h102 h104 h106 h110 h122
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u20 := (R u84 Z970 84)
  have u24 := (R u88 Z1182 88)
  have u26 := (R u90 Z1288 90)
  have u38 := (R u102 Z1924 102)
  have u40 := (R u104 Z2030 104)
  have u49 := Z2507
  have u113 := Z2508
  have u58 := (R u122 Z2965 122)
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s30739 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3793,(R Z7423 u92 92),(R u1 Z3 1)⟩,⟨(R u79 Z753 79),(R Z4981 u100 100),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R u104 Z2007 104),(R Z5968 u68 68),(R u104 Z2007 104),(R u104 Z2007 104)⟩,⟨(R u113 Z2956 113),Z6667,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u1 Z211 1),Z4092,(R Z7685 u92 92),(R u1 Z211 1)⟩,⟨Z1142,Z5168,Z1142,Z1142⟩,⟨(R Z2291 u106 106),Z6095,(R Z2291 u106 106),(R Z2291 u106 106)⟩,⟨(R Z3202 u58 58),(R (R Z6818 u68 68) u92 92),(R Z3202 u58 58),(R Z3202 u58 58)⟩⟩,⟨⟨(R u65 Z446 65),Z4340,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R (R Z1416 u20 20) u26 26),(R (R (R Z5400 u22 22) u86 86) u106 106),(R (R Z1416 u20 20) u26 26),(R (R Z1416 u20 20) u26 26)⟩,⟨(R u113 Z2528 113),(R Z6224 u82 82),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3357,Z6961,Z3357,Z3357⟩⟩,⟨⟨Z618,Z4728,Z618,Z618⟩,⟨Z1712,(R Z5716 u100 100),Z1712,Z1712⟩,⟨(R u113 Z2738 113),Z6495,(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3613,Z7134,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3860,(R Z7464 u110 110),(R u65 Z27 65)⟩,⟨(R u79 Z786 79),(R Z5019 u100 100),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z2087,(R Z6008 u68 68),Z2087,Z2087⟩,⟨(R u63 Z3037 63),Z6704,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R (R Z270 u22 22) u38 38),Z4160,(R Z7728 u110 110),(R (R Z270 u22 22) u38 38)⟩,⟨(R u88 Z1216 88),(R (R Z5324 u22 22) u86 86),(R u88 Z1216 88),(R u88 Z1216 88)⟩,⟨(R Z2343 u110 110),Z6135,(R Z2343 u110 110),(R Z2343 u110 110)⟩,⟨(R u63 Z3242 63),(R Z6837 u68 68),(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨(R Z485 u26 26),Z4470,(R Z485 u26 26),(R Z485 u26 26)⟩,⟨Z1495,Z5432,Z1495,Z1495⟩,⟨(R u49 Z2547 49),Z6270,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3432,Z6998,Z3432,Z3432⟩⟩,⟨⟨Z669,(R (R Z4793 u22 22) u86 86),Z669,Z669⟩,⟨Z1791,Z5751,Z1791,Z1791⟩,⟨(R u102 Z2796 102),(R Z6551 u44 44),(R u102 Z2796 102),(R u102 Z2796 102)⟩,⟨Z3645,(R (R Z7163 u44 44) u110 110),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3884,(R Z7593 u110 110),(R u1 Z44 1)⟩,⟨(R (R (R Z885 u20 20) u22 22) u26 26),(R (R Z5075 u22 22) u86 86),(R (R (R Z885 u20 20) u22 22) u26 26),(R (R (R Z885 u20 20) u22 22) u26 26)⟩,⟨Z2135,(R Z6034 u82 82),Z2135,Z2135⟩,⟨(R (R Z3095 u44 44) u58 58),(R Z6739 u68 68),(R (R Z3095 u44 44) u58 58),(R (R Z3095 u44 44) u58 58)⟩⟩,⟨⟨(R u79 Z334 79),(R (R Z4267 u22 22) u86 86),Z7757,(R u79 Z334 79)⟩,⟨(R u90 Z1267 90),(R (R (R Z5356 u22 22) u86 86) u106 106),(R u90 Z1267 90),(R u90 Z1267 90)⟩,⟨(R Z2372 u38 38),Z6162,(R Z2372 u38 38),(R Z2372 u38 38)⟩,⟨(R u127 Z3261 127),(R Z6861 u68 68),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u15 Z530 15),(R (R Z4564 u100 100) u106 106),(R u15 Z530 15),(R u15 Z530 15)⟩,⟨(R u90 Z1538 90),(R Z5598 u100 100),(R u90 Z1538 90),(R u90 Z1538 90)⟩,⟨(R u113 Z2622 113),(R Z6330 u44 44),(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3489,(R Z7042 u82 82),Z3489,Z3489⟩⟩,⟨⟨Z708,Z4894,Z708,Z708⟩,⟨Z1871,(R Z5817 u106 106),Z1871,Z1871⟩,⟨Z2859,(R Z6582 u44 44),Z2859,Z2859⟩,⟨Z3703,(R (R Z7235 u82 82) u92 92),Z3703,Z3703⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4020,(R (R Z7648 u92 92) u110 110),(R u65 Z130 65)⟩,⟨(R (R u84 (R (R Z1020 u68 68) u82 82) 84) u92 92),Z5130,(R (R u84 (R (R Z1020 u68 68) u82 82) 84) u92 92),(R (R u84 (R (R Z1020 u68 68) u82 82) 84) u92 92)⟩,⟨Z2218,Z6068,Z2218,Z2218⟩,⟨(R u127 Z3152 127),(R Z6773 u68 68),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u104 (R u88 Z389 88) 104),(R (R Z4292 u22 22) u86 86),(R Z7792 u110 110),(R u104 (R u88 Z389 88) 104)⟩,⟨Z1362,(R (R (R Z5376 u22 22) u86 86) u100 100),Z1362,Z1362⟩,⟨(R (R Z2479 u40 40) u44 44),(R Z6199 u82 82),(R (R Z2479 u40 40) u44 44),(R (R Z2479 u40 40) u44 44)⟩,⟨(R u127 Z3295 127),Z6898,(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨Z576,(R Z4664 u106 106),Z576,Z576⟩,⟨(R Z1628 u24 24),Z5647,(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u84 Z2680 84),(R Z6436 u110 110),(R u84 Z2680 84),(R u84 Z2680 84)⟩,⟨Z3540,(R (R Z7113 u44 44) u92 92),Z3540,Z3540⟩⟩,⟨⟨(R u15 Z734 15),(R (R Z4941 u22 22) u86 86),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R u104 (R u102 Z1953 102) 104),Z5865,(R u104 (R u102 Z1953 102) 104),(R u104 (R u102 Z1953 102) 104)⟩,⟨(R u104 (R u88 Z2901 88) 104),(R Z6612 u44 44),(R u104 (R u88 Z2901 88) 104),(R u104 (R u88 Z2901 88) 104)⟩,⟨Z3745,(R Z7269 u82 82),Z3745,Z3745⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3813,(R (R Z7429 u44 44) u92 92),(R u1 Z9 1)⟩,⟨Z758,Z4991,Z758,Z758⟩,⟨(R u104 (R u102 Z2058 102) 104),(R Z5989 u68 68),(R u104 (R u102 Z2058 102) 104),(R u104 (R u102 Z2058 102) 104)⟩,⟨(R u122 (R u90 Z2998 90) 122),(R (R Z6676 u44 44) u110 110),(R u122 (R u90 Z2998 90) 122),(R u122 (R u90 Z2998 90) 122)⟩⟩,⟨⟨(R u65 Z225 65),Z4104,(R Z7693 u110 110),(R u65 Z225 65)⟩,⟨(R Z1154 u24 24),(R Z5177 u106 106),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2295,Z6106,Z2295,Z2295⟩,⟨(R u122 Z3214 122),(R (R Z6823 u68 68) u92 92),(R u122 Z3214 122),(R u122 Z3214 122)⟩⟩,⟨⟨(R u65 Z452 65),Z4356,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1452,(R (R Z5405 u22 22) u86 86),Z1452,Z1452⟩,⟨(R u113 Z2532 113),Z6234,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3375,(R (R Z6977 u44 44) u92 92),Z3375,Z3375⟩⟩,⟨⟨(R u15 Z630 15),Z4747,(R u15 Z630 15),(R u15 Z630 15)⟩,⟨(R Z1734 u38 38),Z5730,(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨(R u113 Z2745 113),(R Z6514 u44 44),(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3617,(R Z7140 u44 44),Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3866,(R (R Z7479 u44 44) u110 110),(R u65 Z31 65)⟩,⟨(R u79 Z790 79),Z5032,(R u79 Z790 79),(R u79 Z790 79)⟩,⟨Z2095,(R (R Z6014 u68 68) u110 110),Z2095,Z2095⟩,⟨(R u127 Z3051 127),(R Z6720 u68 68),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u102 Z282 102),Z4176,(R Z7736 u44 44),(R u102 Z282 102)⟩,⟨(R u88 (R u84 Z1227 84) 88),(R (R Z5341 u22 22) u86 86),(R u88 (R u84 Z1227 84) 88),(R u88 (R u84 Z1227 84) 88)⟩,⟨Z2349,Z6146,Z2349,Z2349⟩,⟨(R u127 Z3249 127),(R (R Z6843 u44 44) u68 68),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨Z496,Z4490,Z496,Z496⟩,⟨Z1500,(R Z5454 u100 100),Z1500,Z1500⟩,⟨(R u122 (R u113 Z2569 113) 122),(R Z6278 u110 110),(R u122 (R u113 Z2569 113) 122),(R u122 (R u113 Z2569 113) 122)⟩,⟨Z3445,Z7006,Z3445,Z3445⟩⟩,⟨⟨Z679,(R (R Z4797 u22 22) u86 86),Z679,Z679⟩,⟨(R Z1812 u100 100),(R Z5766 u100 100),(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R u63 Z2815 63),(R Z6556 u110 110),(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3663,(R Z7168 u110 110),Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z3911 u22 22) u86 86),Z7602,(R u65 Z70 65)⟩,⟨(R (R Z889 u22 22) u26 26),(R (R Z5080 u22 22) u86 86),(R (R Z889 u22 22) u26 26),(R (R Z889 u22 22) u26 26)⟩,⟨Z2154,Z6039,Z2154,Z2154⟩,⟨(R u122 Z3100 122),(R Z6745 u68 68),(R u122 Z3100 122),(R u122 Z3100 122)⟩⟩,⟨⟨(R u79 Z343 79),(R (R Z4271 u22 22) u86 86),(R Z7763 u110 110),(R u79 Z343 79)⟩,⟨(R u122 (R u90 Z1321 90) 122),(R (R Z5362 u22 22) u86 86),(R u122 (R u90 Z1321 90) 122),(R u122 (R u90 Z1321 90) 122)⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z6174 u82 82),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u63 Z3267 63),(R (R (R Z6874 u44 44) u68 68) u110 110),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u79 Z544 79),(R Z4580 u100 100),(R u79 Z544 79),(R u79 Z544 79)⟩,⟨(R Z1550 u86 86),Z5604,(R Z1550 u86 86),(R Z1550 u86 86)⟩,⟨(R u113 Z2633 113),Z6338,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3496,(R (R Z7048 u44 44) u82 82),Z3496,Z3496⟩⟩,⟨⟨Z718,Z4908,Z718,Z718⟩,⟨(R Z1893 u38 38),Z5827,(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R (R Z2882 u24 24) u40 40),(R Z6587 u110 110),(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩,⟨Z3710,(R Z7245 u82 82),Z3710,Z3710⟩⟩⟩,⟨⟨⟨Z152,Z4040,(R (R Z7656 u92 92) u110 110),Z152⟩,⟨(R Z1045 u22 22),Z5140,(R Z1045 u22 22),(R Z1045 u22 22)⟩,⟨Z2230,Z6079,Z2230,Z2230⟩,⟨(R u127 Z3163 127),(R Z6784 u68 68),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z406,(R (R Z4300 u22 22) u86 86),(R Z7809 u44 44),Z406⟩,⟨Z1382,(R (R (R Z5380 u22 22) u86 86) u100 100),Z1382,Z1382⟩,⟨(R u49 Z2509 49),(R Z6204 u82 82),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u127 Z3300 127),(R (R Z6912 u44 44) u82 82),(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩,⟨⟨Z586,Z4682,Z586,Z586⟩,⟨(R u88 Z1646 88),Z5658,(R u88 Z1646 88),(R u88 Z1646 88)⟩,⟨(R u84 Z2691 84),(R Z6451 u92 92),(R u84 Z2691 84),(R u84 Z2691 84)⟩,⟨Z3557,Z7118,Z3557,Z3557⟩⟩,⟨⟨(R u15 Z741 15),(R (R Z4946 u22 22) u86 86),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R u104 (R u102 Z1962 102) 104),Z5915,(R u104 (R u102 Z1962 102) 104),(R u104 (R u102 Z1962 102) 104)⟩,⟨Z2912,Z6618,Z2912,Z2912⟩,⟨Z3756,(R (R Z7284 u44 44) u82 82),Z3756,Z3756⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3827,Z7445,(R u65 Z19 65)⟩,⟨(R u15 Z762 15),Z5004,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R u104 Z2065 104),(R Z5994 u68 68),(R u104 Z2065 104),(R u104 Z2065 104)⟩,⟨(R u122 (R u90 Z3009 90) 122),(R Z6683 u44 44),(R u122 (R u90 Z3009 90) 122),(R u122 (R u90 Z3009 90) 122)⟩⟩,⟨⟨(R u65 Z237 65),(R (R Z4126 u22 22) u86 86),(R Z7701 u110 110),(R u65 Z237 65)⟩,⟨(R u88 Z1161 88),(R (R Z5314 u22 22) u86 86),(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨Z2316,Z6112,Z2316,Z2316⟩,⟨(R u63 Z3232 63),(R (R Z6827 u68 68) u92 92),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨Z466,Z4424,Z466,Z466⟩,⟨Z1470,(R (R Z5409 u22 22) u86 86),Z1470,Z1470⟩,⟨(R u113 Z2536 113),(R Z6248 u92 92),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3394,Z6982,Z3394,Z3394⟩⟩,⟨⟨(R u79 Z646 79),Z4764,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R (R Z1762 u100 100) u106 106),Z5739,(R (R Z1762 u100 100) u106 106),(R (R Z1762 u100 100) u106 106)⟩,⟨(R Z2774 u38 38),Z6535,(R Z2774 u38 38),(R Z2774 u38 38)⟩,⟨Z3632,(R Z7147 u44 44),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3875,(R Z7484 u110 110),(R u1 Z36 1)⟩,⟨Z810,(R Z5038 u106 106),Z810,Z810⟩,⟨Z2108,(R Z6019 u68 68),Z2108,Z2108⟩,⟨(R u127 Z3062 127),(R (R Z6726 u44 44) u68 68),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨Z300,(R (R Z4253 u22 22) u86 86),Z7742,Z300⟩,⟨Z1247,(R (R Z5346 u22 22) u86 86),Z1247,Z1247⟩,⟨Z2355,(R Z6151 u44 44),Z2355,Z2355⟩,⟨(R u127 Z3253 127),(R Z6848 u68 68),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R Z507 u106 106),Z4504,(R Z507 u106 106),(R Z507 u106 106)⟩,⟨Z1516,Z5463,Z1516,Z1516⟩,⟨Z2594,Z6286,Z2594,Z2594⟩,⟨Z3456,Z7024,Z3456,Z3456⟩⟩,⟨⟨Z690,(R Z4849 u100 100),Z690,Z690⟩,⟨Z1817,(R (R Z5770 u100 100) u106 106),Z1817,Z1817⟩,⟨(R u127 Z2840 127),Z6561,(R u127 Z2840 127),(R u127 Z2840 127)⟩,⟨Z3670,(R (R Z7197 u44 44) u82 82),Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3980,(R Z7633 u92 92),(R u1 Z91 1)⟩,⟨(R Z941 u20 20),(R (R Z5084 u22 22) u86 86),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z2189,Z6051,Z2189,Z2189⟩,⟨(R u122 Z3111 122),(R (R Z6754 u68 68) u82 82),(R u122 Z3111 122),(R u122 Z3111 122)⟩⟩,⟨⟨Z353,(R (R (R Z4275 u22 22) u86 86) u100 100),Z7774,Z353⟩,⟨Z1341,(R (R Z5367 u22 22) u86 86),Z1341,Z1341⟩,⟨(R u127 (R u79 Z2443 79) 127),(R (R Z6186 u82 82) u92 92),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u63 Z3271 63),(R (R Z6879 u68 68) u110 110),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u79 Z555 79),Z4632,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5628,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨Z2645,Z6412,Z2645,Z2645⟩,⟨Z3505,Z7072,Z3505,Z3505⟩⟩,⟨⟨(R Z722 u110 110),(R Z4914 u106 106),(R Z722 u110 110),(R Z722 u110 110)⟩,⟨(R u102 Z1899 102),(R Z5844 u106 106),(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨Z2886,Z6592,Z2886,Z2886⟩,⟨Z3721,(R (R Z7252 u44 44) u82 82),Z3721,Z3721⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),(R (R Z4059 u22 22) u86 86),(R Z7665 u92 92),(R Z162 u20 20)⟩,⟨Z1064,Z5146,Z1064,Z1064⟩,⟨Z2240,(R Z6084 u44 44),Z2240,Z2240⟩,⟨Z3175,(R Z6790 u68 68),Z3175,Z3175⟩⟩,⟨⟨(R u1 Z420 1),(R (R Z4304 u22 22) u86 86),(R (R Z7833 u44 44) u110 110),(R u1 Z420 1)⟩,⟨(R Z1390 u92 92),(R (R Z5392 u22 22) u86 86),(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨(R u49 Z2513 49),(R (R Z6214 u44 44) u82 82),(R u49 Z2513 49),(R u49 Z2513 49)⟩,⟨Z3320,(R Z6927 u44 44),Z3320,Z3320⟩⟩,⟨⟨Z595,Z4696,Z595,Z595⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5686,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2706 49),(R (R Z6474 u44 44) u92 92),(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3579,(R Z7124 u110 110),Z3579,Z3579⟩⟩,⟨⟨(R u79 Z745 79),(R (R Z4950 u22 22) u86 86),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R (R u102 Z1975 102) u110 110),(R Z5956 u68 68),(R (R u102 Z1975 102) u110 110),(R (R u102 Z1975 102) u110 110)⟩,⟨(R u49 Z2932 49),Z6624,(R u49 Z2932 49),(R u49 Z2932 49)⟩,⟨Z3761,(R Z7290 u82 82),Z3761,Z3761⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3831,Z7451,(R u65 Z23 65)⟩,⟨(R u15 Z766 15),Z5011,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R u104 (R Z2081 u100 100) 104),(R Z5999 u68 68),(R u104 (R Z2081 u100 100) 104),(R u104 (R Z2081 u100 100) 104)⟩,⟨(R u63 Z3023 63),(R Z6695 u110 110),(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨Z247,Z4140,Z7720,Z247⟩,⟨Z1181,(R (R Z5319 u22 22) u86 86),Z1181,Z1181⟩,⟨Z2338,Z6130,Z2338,Z2338⟩,⟨(R u63 Z3237 63),(R Z6833 u68 68),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R Z480 u26 26),Z4448,(R Z480 u26 26),(R Z480 u26 26)⟩,⟨Z1490,(R (R Z5414 u22 22) u86 86),Z1490,Z1490⟩,⟨Z2541,Z6258,Z2541,Z2541⟩,⟨Z3412,Z6992,Z3412,Z3412⟩⟩,⟨⟨(R u79 Z657 79),(R (R Z4788 u22 22) u86 86),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1786,Z5746,Z1786,Z1786⟩,⟨(R (R Z2779 u22 22) u38 38),Z6540,(R (R Z2779 u22 22) u38 38),(R (R Z2779 u22 22) u38 38)⟩,⟨Z3639,(R Z7158 u44 44),Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3879,Z7586,(R u1 Z40 1)⟩,⟨(R u49 (R u1 Z831 1) 49),Z5051,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R Z2130 u106 106),(R Z6024 u68 68),(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨Z3080,(R (R Z6731 u68 68) u82 82),Z3080,Z3080⟩⟩,⟨⟨(R u15 Z309 15),(R (R Z4262 u22 22) u86 86),Z7746,(R u15 Z309 15)⟩,⟨(R Z1260 u26 26),(R (R Z5351 u22 22) u86 86),(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨Z2364,(R Z6156 u110 110),Z2364,Z2364⟩,⟨(R u127 Z3257 127),(R Z6854 u68 68),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u15 Z518 15),Z4530,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1530,Z5504,Z1530,Z1530⟩,⟨(R u49 Z2598 49),Z6312,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3464,(R Z7031 u110 110),Z3464,Z3464⟩⟩,⟨⟨Z695,Z4878,Z695,Z695⟩,⟨Z1834,(R Z5782 u100 100),Z1834,Z1834⟩,⟨(R u127 Z2849 127),Z6570,(R u127 Z2849 127),(R u127 Z2849 127)⟩,⟨Z3686,(R (R Z7228 u82 82) u92 92),Z3686,Z3686⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4000,(R Z7643 u92 92),(R u65 Z126 65)⟩,⟨(R u84 Z951 84),Z5116,(R u84 Z951 84),(R u84 Z951 84)⟩,⟨(R Z2211 u44 44),Z6063,(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨(R u63 Z3127 63),(R (R (R Z6759 u44 44) u68 68) u82 82),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),(R (R Z4284 u22 22) u86 86),(R (R Z7787 u44 44) u110 110),(R (R Z377 u24 24) u40 40)⟩,⟨Z1355,(R (R Z5371 u22 22) u86 86),Z1355,Z1355⟩,⟨(R (R Z2475 u40 40) u44 44),(R Z6194 u82 82),(R (R Z2475 u40 40) u44 44),(R (R Z2475 u40 40) u44 44)⟩,⟨(R u127 Z3291 127),Z6890,(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨Z565,(R Z4652 u106 106),Z565,Z565⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5636 u106 106),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨Z2659,Z6418,Z2659,Z2659⟩,⟨Z3524,(R Z7107 u92 92),Z3524,Z3524⟩⟩,⟨⟨(R u15 Z728 15),Z4920,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R u102 Z1906 102),Z5853,(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨(R u104 (R u88 Z2895 88) 104),Z6607,(R u104 (R u88 Z2895 88) 104),(R u104 (R u88 Z2895 88) 104)⟩,⟨Z3735,(R Z7259 u82 82),Z3735,Z3735⟩⟩⟩,⟨⟨⟨Z194,Z4074,(R (R Z7679 u44 44) u92 92),Z194⟩,⟨(R Z1074 u86 86),(R Z5153 u100 100),(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨Z2278,Z6090,Z2278,Z2278⟩,⟨(R Z3198 u58 58),(R (R Z6813 u44 44) u68 68),(R Z3198 u58 58),(R Z3198 u58 58)⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4312 u22 22) u86 86),(R (R Z7843 u44 44) u110 110),(R u65 Z434 65)⟩,⟨Z1401,(R (R Z5396 u22 22) u86 86),Z1401,Z1401⟩,⟨(R u49 Z2524 49),(R (R Z6219 u82 82) u110 110),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3326,Z6943,Z3326,Z3326⟩⟩,⟨⟨(R Z614 u92 92),Z4712,(R Z614 u92 92),(R Z614 u92 92)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5710 u100 100) u106 106),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2727 113),(R Z6483 u92 92),(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3591,Z7129,Z3591,Z3591⟩⟩,⟨⟨(R u79 Z749 79),(R Z4956 u100 100),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R Z2001 u40 40),(R (R Z5963 u68 68) u82 82),(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R u122 (R u113 Z2947 113) 122),(R Z6659 u110 110),(R u122 (R u113 Z2947 113) 122),(R u122 (R u113 Z2947 113) 122)⟩,⟨Z3765,(R Z7349 u110 110),Z3765,Z3765⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3794,(R Z7424 u92 92),(R u1 Z4 1)⟩,⟨(R u79 Z754 79),Z4983,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R u104 Z2009 104),(R Z5978 u68 68),(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨(R u113 Z2958 113),Z6668,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u1 Z212 1),(R Z4096 u106 106),Z7688,(R u1 Z212 1)⟩,⟨(R Z1150 u24 24),Z5171,(R Z1150 u24 24),(R Z1150 u24 24)⟩,⟨(R (R Z2292 u100 100) u106 106),(R Z6102 u82 82),(R (R Z2292 u100 100) u106 106),(R (R Z2292 u100 100) u106 106)⟩,⟨(R Z3203 u58 58),(R (R Z6819 u68 68) u92 92),(R Z3203 u58 58),(R Z3203 u58 58)⟩⟩,⟨⟨(R u65 Z447 65),(R Z4344 u106 106),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R (R Z1418 u20 20) u26 26),(R (R (R Z5401 u22 22) u86 86) u106 106),(R (R Z1418 u20 20) u26 26),(R (R Z1418 u20 20) u26 26)⟩,⟨(R u113 Z2529 113),(R Z6226 u82 82),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3359,Z6968,Z3359,Z3359⟩⟩,⟨⟨(R u15 Z619 15),(R (R Z4735 u22 22) u86 86),(R u15 Z619 15),(R u15 Z619 15)⟩,⟨Z1726,(R Z5725 u106 106),Z1726,Z1726⟩,⟨(R u113 Z2739 113),Z6496,(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3614,Z7135,Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3861,Z7465,(R u65 Z28 65)⟩,⟨(R u79 Z787 79),(R Z5029 u106 106),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨Z2089,(R (R Z6010 u44 44) u68 68),Z2089,Z2089⟩,⟨(R u127 Z3045 127),(R Z6713 u68 68),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R (R Z271 u22 22) u38 38),(R Z4164 u106 106),Z7730,(R (R Z271 u22 22) u38 38)⟩,⟨(R u88 Z1217 88),(R (R Z5325 u22 22) u86 86),(R u88 Z1217 88),(R u88 Z1217 88)⟩,⟨(R Z2344 u110 110),Z6138,(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨(R u63 Z3244 63),(R Z6839 u68 68),(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨Z486,(R Z4476 u100 100),Z486,Z486⟩,⟨Z1496,(R Z5433 u100 100),Z1496,Z1496⟩,⟨(R u49 Z2548 49),Z6272,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3434,Z6999,Z3434,Z3434⟩⟩,⟨⟨Z671,(R (R Z4794 u22 22) u86 86),Z671,Z671⟩,⟨Z1808,(R (R Z5761 u100 100) u106 106),Z1808,Z1808⟩,⟨(R Z2801 u86 86),(R Z6552 u44 44),(R Z2801 u86 86),(R Z2801 u86 86)⟩,⟨Z3651,(R Z7164 u44 44),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3885,Z7594,(R u1 Z45 1)⟩,⟨(R (R (R Z886 u20 20) u22 22) u26 26),(R (R Z5076 u22 22) u86 86),(R (R (R Z886 u20 20) u22 22) u26 26),(R (R (R Z886 u20 20) u22 22) u26 26)⟩,⟨Z2141,(R Z6035 u82 82),Z2141,Z2141⟩,⟨(R Z3096 u44 44),(R Z6742 u68 68),(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨(R u79 Z335 79),(R (R Z4268 u22 22) u86 86),(R (R Z7759 u44 44) u110 110),(R u79 Z335 79)⟩,⟨(R u90 Z1268 90),(R (R Z5359 u22 22) u86 86),(R u90 Z1268 90),(R u90 Z1268 90)⟩,⟨(R Z2373 u38 38),Z6163,(R Z2373 u38 38),(R Z2373 u38 38)⟩,⟨(R u127 Z3263 127),(R (R Z6869 u44 44) u68 68),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u15 Z531 15),(R Z4568 u100 100),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R u90 Z1539 90),Z5600,(R u90 Z1539 90),(R u90 Z1539 90)⟩,⟨(R u113 Z2623 113),(R Z6334 u110 110),(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3491,(R Z7043 u82 82),Z3491,Z3491⟩⟩,⟨⟨Z709,Z4897,Z709,Z709⟩,⟨Z1885,(R Z5819 u106 106),Z1885,Z1885⟩,⟨Z2860,(R Z6583 u44 44),Z2860,Z2860⟩,⟨Z3706,(R (R Z7236 u82 82) u92 92),Z3706,Z3706⟩⟩⟩,⟨⟨⟨(R Z139 u68 68),(R Z4024 u106 106),(R Z7649 u92 92),(R Z139 u68 68)⟩,⟨Z1023,(R Z5131 u106 106),Z1023,Z1023⟩,⟨Z2219,Z6070,Z2219,Z2219⟩,⟨(R u127 Z3153 127),(R (R Z6774 u44 44) u68 68),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u88 Z393 88),(R (R Z4294 u22 22) u86 86),Z7794,(R u88 Z393 88)⟩,⟨Z1364,(R (R (R Z5377 u22 22) u86 86) u100 100),Z1364,Z1364⟩,⟨(R u104 Z2497 104),(R Z6200 u82 82),(R u104 Z2497 104),(R u104 Z2497 104)⟩,⟨(R u127 Z3296 127),Z6899,(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨Z577,(R Z4672 u106 106),Z577,Z577⟩,⟨Z1629,Z5648,Z1629,Z1629⟩,⟨(R u84 Z2682 84),Z6439,(R u84 Z2682 84),(R u84 Z2682 84)⟩,⟨Z3542,(R (R Z7114 u92 92) u110 110),Z3542,Z3542⟩⟩,⟨⟨(R u15 Z735 15),(R (R (R Z4942 u22 22) u86 86) u100 100),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R u104 (R u102 Z1954 102) 104),Z5870,(R u104 (R u102 Z1954 102) 104),(R u104 (R u102 Z1954 102) 104)⟩,⟨(R u88 Z2903 88),(R Z6614 u110 110),(R u88 Z2903 88),(R u88 Z2903 88)⟩,⟨Z3746,(R (R Z7278 u44 44) u82 82),Z3746,Z3746⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3817,(R (R Z7430 u92 92) u110 110),(R u1 Z11 1)⟩,⟨(R u15 Z759 15),Z4997,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R u104 (R u102 Z2059 102) 104),(R Z5990 u68 68),(R u104 (R u102 Z2059 102) 104),(R u104 (R u102 Z2059 102) 104)⟩,⟨(R u122 Z3002 122),(R Z6679 u44 44),(R u122 Z3002 122),(R u122 Z3002 122)⟩⟩,⟨⟨(R u65 Z226 65),Z4110,Z7694,(R u65 Z226 65)⟩,⟨(R u88 Z1156 88),Z5183,(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨Z2300,Z6107,Z2300,Z2300⟩,⟨(R u122 Z3216 122),(R (R (R Z6824 u44 44) u68 68) u92 92),(R u122 Z3216 122),(R u122 Z3216 122)⟩⟩,⟨⟨Z455,Z4360,Z455,Z455⟩,⟨Z1455,(R (R Z5406 u22 22) u86 86),Z1455,Z1455⟩,⟨(R u113 Z2533 113),Z6242,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3378,(R (R Z6978 u92 92) u110 110),Z3378,Z3378⟩⟩,⟨⟨(R u15 Z634 15),Z4749,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R Z1735 u38 38),Z5731,(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨Z2750,(R Z6519 u110 110),Z2750,Z2750⟩,⟨Z3618,(R Z7141 u110 110),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3868,(R Z7480 u44 44),(R u65 Z32 65)⟩,⟨(R u79 Z791 79),Z5034,(R u79 Z791 79),(R u79 Z791 79)⟩,⟨Z2099,(R (R Z6015 u68 68) u110 110),Z2099,Z2099⟩,⟨(R u127 Z3056 127),(R Z6721 u68 68),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u102 Z288 102),Z4178,(R Z7737 u110 110),(R u102 Z288 102)⟩,⟨(R u88 Z1228 88),(R (R (R Z5342 u22 22) u86 86) u100 100),(R u88 Z1228 88),(R u88 Z1228 88)⟩,⟨Z2351,Z6147,Z2351,Z2351⟩,⟨(R u127 Z3250 127),(R (R Z6844 u68 68) u110 110),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u90 Z497 90),Z4492,(R u90 Z497 90),(R u90 Z497 90)⟩,⟨Z1503,Z5456,Z1503,Z1503⟩,⟨(R u113 Z2570 113),(R Z6280 u110 110),(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3451,Z7007,Z3451,Z3451⟩⟩,⟨⟨Z686,(R (R Z4798 u22 22) u86 86),Z686,Z686⟩,⟨(R Z1813 u100 100),(R Z5767 u100 100),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u63 Z2826 63),Z6558,(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3665,Z7170,Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R (R Z87 u68 68) u82 82),Z3922,(R Z7624 u44 44),(R (R Z87 u68 68) u82 82)⟩,⟨Z917,(R (R (R Z5081 u22 22) u86 86) u106 106),Z917,Z917⟩,⟨(R Z2158 u44 44),Z6040,(R Z2158 u44 44),(R Z2158 u44 44)⟩,⟨Z3105,(R Z6746 u68 68),Z3105,Z3105⟩⟩,⟨⟨(R u79 Z344 79),(R (R Z4272 u22 22) u86 86),(R Z7764 u110 110),(R u79 Z344 79)⟩,⟨(R u122 (R u90 Z1324 90) 122),(R (R (R Z5363 u22 22) u86 86) u100 100),(R u122 (R u90 Z1324 90) 122),(R u122 (R u90 Z1324 90) 122)⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z6176 u82 82),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u63 Z3268 63),(R (R Z6875 u44 44) u68 68),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u79 Z545 79),(R Z4588 u100 100),(R u79 Z545 79),(R u79 Z545 79)⟩,⟨Z1553,Z5607,Z1553,Z1553⟩,⟨(R u113 Z2634 113),Z6344,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3498,(R (R Z7049 u82 82) u110 110),Z3498,Z3498⟩⟩,⟨⟨(R Z719 u110 110),Z4909,(R Z719 u110 110),(R Z719 u110 110)⟩,⟨(R Z1894 u38 38),Z5828,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R (R Z2883 u24 24) u40 40),(R Z6588 u110 110),(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩,⟨Z3716,(R Z7246 u82 82),Z3716,Z3716⟩⟩⟩,⟨⟨⟨Z154,Z4048,(R Z7657 u92 92),Z154⟩,⟨(R Z1046 u22 22),(R Z5141 u106 106),(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨Z2236,Z6080,Z2236,Z2236⟩,⟨(R u127 Z3164 127),(R Z6785 u68 68),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u1 Z411 1),(R (R Z4301 u22 22) u86 86),(R Z7812 u110 110),(R u1 Z411 1)⟩,⟨Z1387,(R (R (R Z5381 u22 22) u86 86) u100 100),Z1387,Z1387⟩,⟨(R u49 Z2510 49),(R Z6210 u82 82),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3316,(R (R Z6913 u82 82) u110 110),Z3316,Z3316⟩⟩,⟨⟨(R Z587 u44 44),Z4684,(R Z587 u44 44),(R Z587 u44 44)⟩,⟨(R u88 Z1647 88),Z5659,(R u88 Z1647 88),(R u88 Z1647 88)⟩,⟨(R Z2694 u100 100),(R Z6454 u92 92),(R Z2694 u100 100),(R Z2694 u100 100)⟩,⟨Z3559,Z7119,Z3559,Z3559⟩⟩,⟨⟨(R u79 Z742 79),(R (R Z4947 u22 22) u86 86),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u104 (R u102 Z1963 102) 104),(R Z5935 u44 44),(R u104 (R u102 Z1963 102) 104),(R u104 (R u102 Z1963 102) 104)⟩,⟨(R u49 Z2927 49),Z6619,(R u49 Z2927 49),(R u49 Z2927 49)⟩,⟨Z3758,(R (R Z7285 u44 44) u82 82),Z3758,Z3758⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3828,(R Z7448 u44 44),(R u65 Z20 65)⟩,⟨(R u15 Z763 15),Z5007,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R u104 (R u102 Z2070 102) 104),(R Z5995 u68 68),(R u104 (R u102 Z2070 102) 104),(R u104 (R u102 Z2070 102) 104)⟩,⟨(R u122 (R Z3012 u106 106) 122),(R Z6690 u110 110),(R u122 (R Z3012 u106 106) 122),(R u122 (R Z3012 u106 106) 122)⟩⟩,⟨⟨(R u65 Z238 65),(R (R Z4127 u22 22) u86 86),Z7702,(R u65 Z238 65)⟩,⟨(R u88 Z1162 88),(R (R Z5315 u22 22) u86 86),(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨Z2317,Z6118,Z2317,Z2317⟩,⟨(R u63 Z3233 63),(R Z6829 u68 68),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨Z472,(R Z4432 u100 100),Z472,Z472⟩,⟨Z1471,(R (R Z5411 u22 22) u86 86),Z1471,Z1471⟩,⟨(R u113 Z2537 113),Z6254,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3395,(R Z6987 u44 44),Z3395,Z3395⟩⟩,⟨⟨(R u79 Z647 79),(R (R Z4784 u22 22) u86 86),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1765,Z5742,Z1765,Z1765⟩,⟨(R (R Z2776 u22 22) u38 38),Z6536,(R (R Z2776 u22 22) u38 38),(R (R Z2776 u22 22) u38 38)⟩,⟨Z3633,(R Z7148 u110 110),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3876,Z7486,(R u1 Z37 1)⟩,⟨(R u49 (R u1 Z821 1) 49),(R Z5041 u106 106),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z2109,(R Z6020 u68 68),Z2109,Z2109⟩,⟨(R u127 Z3063 127),(R (R Z6727 u68 68) u110 110),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u15 Z302 15),(R (R Z4254 u22 22) u86 86),(R Z7743 u44 44),(R u15 Z302 15)⟩,⟨(R Z1256 u26 26),(R (R Z5348 u22 22) u86 86),(R Z1256 u26 26),(R Z1256 u26 26)⟩,⟨Z2358,(R Z6152 u44 44),Z2358,Z2358⟩,⟨(R u127 Z3254 127),(R Z6850 u68 68),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z512,Z4506,Z512,Z512⟩,⟨(R (R Z1522 u22 22) u26 26),(R Z5469 u100 100),(R (R Z1522 u22 22) u26 26),(R (R Z1522 u22 22) u26 26)⟩,⟨(R u49 Z2595 49),Z6298,(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3458,(R (R Z7027 u44 44) u110 110),Z3458,Z3458⟩⟩,⟨⟨Z691,Z4855,Z691,Z691⟩,⟨Z1821,(R (R Z5772 u100 100) u106 106),Z1821,Z1821⟩,⟨(R u127 Z2841 127),Z6562,(R u127 Z2841 127),(R u127 Z2841 127)⟩,⟨Z3680,(R Z7216 u82 82),Z3680,Z3680⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z3986 u22 22) u86 86),(R Z7634 u92 92),(R u1 Z92 1)⟩,⟨(R u84 Z948 84),(R (R Z5085 u22 22) u86 86),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z2203,(R Z6054 u92 92),Z2203,Z2203⟩,⟨Z3114,(R (R Z6755 u68 68) u82 82),Z3114,Z3114⟩⟩,⟨⟨Z354,(R (R (R Z4276 u22 22) u86 86) u100 100),(R Z7782 u44 44),Z354⟩,⟨Z1343,(R (R Z5368 u22 22) u86 86),Z1343,Z1343⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z6190 u82 82),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u63 Z3272 63),(R Z6881 u68 68),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u79 Z556 79),Z4636,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5630,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨Z2647,Z6414,Z2647,Z2647⟩,⟨Z3517,Z7074,Z3517,Z3517⟩⟩,⟨⟨(R Z723 u110 110),Z4916,(R Z723 u110 110),(R Z723 u110 110)⟩,⟨(R u102 Z1900 102),(R Z5846 u106 106),(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨(R u88 Z2889 88),Z6594,(R u88 Z2889 88),(R u88 Z2889 88)⟩,⟨Z3722,(R (R Z7253 u82 82) u110 110),Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),(R (R Z4060 u22 22) u86 86),(R (R Z7673 u44 44) u92 92),(R Z164 u20 20)⟩,⟨(R Z1070 u86 86),Z5147,(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z2241,(R Z6086 u110 110),Z2241,Z2241⟩,⟨Z3177,(R Z6791 u68 68),Z3177,Z3177⟩⟩,⟨⟨(R u1 Z423 1),(R (R Z4306 u22 22) u86 86),(R Z7835 u44 44),(R u1 Z423 1)⟩,⟨(R Z1392 u92 92),(R (R Z5393 u22 22) u86 86),(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨(R u49 Z2514 49),(R (R Z6215 u44 44) u82 82),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3321,Z6936,Z3321,Z3321⟩⟩,⟨⟨Z604,Z4698,Z604,Z604⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5692 u106 106),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2707 49),(R (R Z6475 u44 44) u92 92),(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3582,Z7125,Z3582,Z3582⟩⟩,⟨⟨(R u79 Z746 79),(R (R Z4951 u22 22) u86 86),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1977,(R Z5959 u68 68),Z1977,Z1977⟩,⟨(R u122 (R u113 Z2940 113) 122),(R Z6654 u44 44),(R u122 (R u113 Z2940 113) 122),(R u122 (R u113 Z2940 113) 122)⟩,⟨Z3762,Z7299,Z3762,Z3762⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3832,Z7453,(R u65 Z24 65)⟩,⟨(R u15 Z767 15),(R Z5013 u100 100),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z2083,(R Z6000 u68 68),Z2083,Z2083⟩,⟨(R u63 Z3024 63),Z6701,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨Z249,Z4144,(R (R Z7723 u44 44) u110 110),Z249⟩,⟨(R u88 (R u84 Z1213 84) 88),(R (R (R Z5320 u22 22) u86 86) u106 106),(R u88 (R u84 Z1213 84) 88),(R u88 (R u84 Z1213 84) 88)⟩,⟨Z2339,Z6131,Z2339,Z2339⟩,⟨(R u63 Z3238 63),(R (R Z6834 u44 44) u68 68),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R Z482 u26 26),Z4452,(R Z482 u26 26),(R Z482 u26 26)⟩,⟨Z1491,(R (R Z5415 u22 22) u86 86),Z1491,Z1491⟩,⟨(R u49 Z2542 49),Z6260,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3417,Z6993,Z3417,Z3417⟩⟩,⟨⟨(R u79 Z658 79),(R (R (R Z4789 u22 22) u86 86) u100 100),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1787,Z5747,Z1787,Z1787⟩,⟨Z2781,Z6546,Z2781,Z2781⟩,⟨Z3641,(R Z7159 u110 110),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3880,Z7588,(R u1 Z41 1)⟩,⟨(R u113 (R u65 Z853 65) 113),Z5052,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R Z2131 u106 106),Z6030,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨Z3089,(R (R Z6736 u68 68) u92 92),Z3089,Z3089⟩⟩,⟨⟨(R u15 Z314 15),(R (R Z4263 u22 22) u86 86),(R Z7754 u44 44),(R u15 Z314 15)⟩,⟨(R u90 Z1262 90),(R (R Z5352 u22 22) u86 86),(R u90 Z1262 90),(R u90 Z1262 90)⟩,⟨Z2367,Z6158,Z2367,Z2367⟩,⟨(R u127 Z3258 127),(R (R Z6858 u44 44) u68 68),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u15 Z519 15),Z4534,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R u90 Z1532 90),(R Z5591 u106 106),(R u90 Z1532 90),(R u90 Z1532 90)⟩,⟨(R u49 Z2609 49),Z6318,(R u49 Z2609 49),(R u49 Z2609 49)⟩,⟨Z3465,(R Z7032 u110 110),Z3465,Z3465⟩⟩,⟨⟨Z702,(R Z4884 u106 106),Z702,Z702⟩,⟨(R (R Z1840 u40 40) u44 44),(R Z5783 u100 100),(R (R Z1840 u40 40) u44 44),(R (R Z1840 u40 40) u44 44)⟩,⟨(R u127 Z2850 127),Z6571,(R u127 Z2850 127),(R u127 Z2850 127)⟩,⟨Z3688,(R (R Z7229 u82 82) u92 92),Z3688,Z3688⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4002,(R Z7644 u92 92),(R u65 Z127 65)⟩,⟨(R u84 Z952 84),Z5119,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R Z2212 u44 44),Z6064,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u63 Z3128 63),(R (R (R Z6760 u68 68) u82 82) u110 110),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),(R (R (R Z4286 u22 22) u86 86) u106 106),(R Z7788 u44 44),(R (R Z378 u24 24) u40 40)⟩,⟨Z1356,(R (R Z5372 u22 22) u86 86),Z1356,Z1356⟩,⟨(R (R Z2476 u40 40) u44 44),(R Z6195 u82 82),(R (R Z2476 u40 40) u44 44),(R (R Z2476 u40 40) u44 44)⟩,⟨(R u127 Z3292 127),Z6891,(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨Z567,(R Z4656 u106 106),Z567,Z567⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z5637 u106 106),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨Z2664,Z6420,Z2664,Z2664⟩,⟨Z3536,(R Z7108 u92 92),Z3536,Z3536⟩⟩,⟨⟨(R u15 Z730 15),(R (R Z4937 u22 22) u86 86),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨Z1911,Z5860,Z1911,Z1911⟩,⟨(R u104 Z2897 104),Z6608,(R u104 Z2897 104),(R u104 Z2897 104)⟩,⟨Z3738,(R (R Z7260 u44 44) u82 82),Z3738,Z3738⟩⟩⟩,⟨⟨⟨(R u1 Z199 1),Z4076,(R (R Z7680 u44 44) u92 92),(R u1 Z199 1)⟩,⟨Z1075,(R Z5156 u100 100),Z1075,Z1075⟩,⟨Z2287,Z6091,Z2287,Z2287⟩,⟨(R Z3199 u58 58),(R (R Z6814 u68 68) u110 110),(R Z3199 u58 58),(R Z3199 u58 58)⟩⟩,⟨⟨(R u65 Z437 65),Z4320,(R (R Z7844 u44 44) u110 110),(R u65 Z437 65)⟩,⟨Z1404,(R (R (R Z5397 u22 22) u86 86) u106 106),Z1404,Z1404⟩,⟨(R u113 Z2525 113),(R (R Z6220 u82 82) u110 110),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3327,Z6944,Z3327,Z3327⟩⟩,⟨⟨(R (R Z615 u68 68) u92 92),Z4716,(R (R Z615 u68 68) u92 92),(R (R Z615 u68 68) u92 92)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5712 u100 100),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2731 113),(R Z6484 u92 92),(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3594,Z7131,Z3594,Z3594⟩⟩,⟨⟨(R u79 Z750 79),Z4958,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R Z2002 u40 40),(R (R Z5964 u68 68) u82 82),(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R u113 Z2952 113),(R Z6660 u110 110),(R u113 Z2952 113),(R u113 Z2952 113)⟩,⟨Z3769,Z7351,Z3769,Z3769⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3799,(R Z7426 u92 92),(R u1 Z5 1)⟩,⟨(R u79 Z755 79),(R Z4984 u106 106),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R u104 Z2010 104),(R Z5979 u68 68),(R u104 Z2010 104),(R u104 Z2010 104)⟩,⟨(R u122 Z2992 122),(R (R Z6674 u44 44) u110 110),(R u122 Z2992 122),(R u122 Z2992 122)⟩⟩,⟨⟨(R u1 Z213 1),Z4098,Z7691,(R u1 Z213 1)⟩,⟨(R Z1151 u24 24),(R Z5173 u106 106),(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨(R Z2293 u100 100),(R Z6103 u82 82),(R Z2293 u100 100),(R Z2293 u100 100)⟩,⟨(R u122 Z3208 122),(R (R Z6820 u68 68) u92 92),(R u122 Z3208 122),(R u122 Z3208 122)⟩⟩,⟨⟨(R u65 Z449 65),Z4348,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R (R Z1420 u20 20) u26 26),(R (R (R Z5402 u22 22) u86 86) u106 106),(R (R Z1420 u20 20) u26 26),(R (R Z1420 u20 20) u26 26)⟩,⟨(R u113 Z2530 113),(R Z6227 u82 82),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3372,(R Z6971 u92 92),Z3372,Z3372⟩⟩,⟨⟨(R u15 Z621 15),Z4738,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1727,Z5726,Z1727,Z1727⟩,⟨(R u113 Z2743 113),Z6503,(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3615,Z7137,Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3863,Z7466,(R u65 Z29 65)⟩,⟨(R u79 Z788 79),Z5030,(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z2090,(R (R Z6011 u44 44) u68 68),Z2090,Z2090⟩,⟨(R u127 Z3049 127),(R (R Z6714 u68 68) u82 82),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R (R Z272 u22 22) u38 38),Z4168,Z7733,(R (R Z272 u22 22) u38 38)⟩,⟨(R u88 (R u84 Z1225 84) 88),(R (R Z5326 u22 22) u86 86),(R u88 (R u84 Z1225 84) 88),(R u88 (R u84 Z1225 84) 88)⟩,⟨(R Z2345 u110 110),Z6139,(R Z2345 u110 110),(R Z2345 u110 110)⟩,⟨(R u63 Z3247 63),(R Z6840 u68 68),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u90 Z488 90),Z4484,(R u90 Z488 90),(R u90 Z488 90)⟩,⟨Z1497,Z5440,Z1497,Z1497⟩,⟨(R u49 Z2551 49),(R Z6274 u44 44),(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3436,(R Z7004 u44 44),Z3436,Z3436⟩⟩,⟨⟨Z677,(R (R Z4795 u22 22) u86 86),Z677,Z677⟩,⟨Z1809,(R Z5763 u100 100),Z1809,Z1809⟩,⟨Z2806,(R Z6554 u110 110),Z2806,Z2806⟩,⟨Z3654,(R Z7165 u44 44),Z3654,Z3654⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3886,Z7595,(R u65 Z66 65)⟩,⟨(R (R Z887 u20 20) u22 22),(R (R Z5077 u22 22) u86 86),(R (R Z887 u20 20) u22 22),(R (R Z887 u20 20) u22 22)⟩,⟨Z2143,(R Z6036 u82 82),Z2143,Z2143⟩,⟨(R (R Z3097 u44 44) u58 58),(R (R Z6743 u44 44) u68 68),(R (R Z3097 u44 44) u58 58),(R (R Z3097 u44 44) u58 58)⟩⟩,⟨⟨(R u79 Z340 79),(R (R Z4269 u22 22) u86 86),(R Z7760 u44 44),(R u79 Z340 79)⟩,⟨Z1287,(R (R Z5360 u22 22) u86 86),Z1287,Z1287⟩,⟨Z2401,(R Z6170 u82 82),Z2401,Z2401⟩,⟨(R u63 Z3265 63),(R (R Z6870 u68 68) u110 110),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u79 Z539 79),(R Z4572 u100 100),(R u79 Z539 79),(R u79 Z539 79)⟩,⟨Z1542,(R Z5601 u106 106),Z1542,Z1542⟩,⟨(R u113 Z2624 113),(R Z6335 u110 110),(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3493,(R Z7044 u82 82),Z3493,Z3493⟩⟩,⟨⟨Z711,Z4900,Z711,Z711⟩,⟨Z1886,Z5823,Z1886,Z1886⟩,⟨Z2870,(R Z6584 u44 44),Z2870,Z2870⟩,⟨Z3707,(R (R Z7243 u44 44) u82 82),Z3707,Z3707⟩⟩⟩,⟨⟨⟨Z146,Z4028,(R Z7650 u92 92),Z146⟩,⟨Z1037,Z5134,Z1037,Z1037⟩,⟨Z2223,Z6071,Z2223,Z2223⟩,⟨(R u127 Z3154 127),(R (R Z6781 u68 68) u92 92),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u104 (R u88 Z395 88) 104),(R (R Z4296 u22 22) u86 86),Z7805,(R u104 (R u88 Z395 88) 104)⟩,⟨Z1366,(R (R (R Z5378 u22 22) u86 86) u100 100),Z1366,Z1366⟩,⟨(R u104 Z2498 104),(R Z6202 u82 82),(R u104 Z2498 104),(R u104 Z2498 104)⟩,⟨(R u127 Z3297 127),(R (R Z6905 u82 82) u92 92),(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨Z579,Z4676,Z579,Z579⟩,⟨(R Z1630 u24 24),Z5655,(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u84 Z2686 84),Z6440,(R u84 Z2686 84),(R u84 Z2686 84)⟩,⟨Z3543,(R Z7115 u92 92),Z3543,Z3543⟩⟩,⟨⟨(R u15 Z737 15),(R (R Z4944 u22 22) u86 86),(R u15 Z737 15),(R u15 Z737 15)⟩,⟨(R u102 Z1956 102),(R Z5886 u82 82),(R u102 Z1956 102),(R u102 Z1956 102)⟩,⟨(R u104 (R u88 Z2904 88) 104),(R Z6615 u110 110),(R u104 (R u88 Z2904 88) 104),(R u104 (R u88 Z2904 88) 104)⟩,⟨Z3747,(R (R Z7279 u82 82) u110 110),Z3747,Z3747⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3823,Z7434,(R u1 Z12 1)⟩,⟨(R u15 Z760 15),Z5001,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u104 (R u102 Z2060 102) 104),(R Z5991 u68 68),(R u104 (R u102 Z2060 102) 104),(R u104 (R u102 Z2060 102) 104)⟩,⟨(R u122 (R u90 Z3004 90) 122),(R Z6680 u44 44),(R u122 (R u90 Z3004 90) 122),(R u122 (R u90 Z3004 90) 122)⟩⟩,⟨⟨(R u65 Z227 65),Z4112,Z7695,(R u65 Z227 65)⟩,⟨(R u88 Z1158 88),Z5186,(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨Z2304,Z6110,Z2304,Z2304⟩,⟨(R u122 Z3221 122),(R (R (R Z6825 u68 68) u92 92) u110 110),(R u122 Z3221 122),(R u122 Z3221 122)⟩⟩,⟨⟨Z459,Z4368,Z459,Z459⟩,⟨Z1464,(R (R Z5407 u22 22) u86 86),Z1464,Z1464⟩,⟨(R u113 Z2534 113),Z6244,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3380,(R Z6979 u92 92),Z3380,Z3380⟩⟩,⟨⟨Z643,(R (R Z4752 u22 22) u86 86),Z643,Z643⟩,⟨Z1736,(R Z5736 u106 106),Z1736,Z1736⟩,⟨Z2753,Z6524,Z2753,Z2753⟩,⟨Z3619,Z7142,Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3873,(R Z7481 u44 44),(R u65 Z34 65)⟩,⟨(R u79 Z792 79),Z5035,(R u79 Z792 79),(R u79 Z792 79)⟩,⟨Z2102,(R (R Z6016 u68 68) u110 110),Z2102,Z2102⟩,⟨(R u127 Z3057 127),(R Z6722 u68 68),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u102 Z291 102),Z4180,Z7738,(R u102 Z291 102)⟩,⟨(R u88 (R Z1232 u86 86) 88),(R (R Z5344 u22 22) u86 86),(R u88 (R Z1232 u86 86) 88),(R u88 (R Z1232 u86 86) 88)⟩,⟨Z2352,Z6148,Z2352,Z2352⟩,⟨(R u127 Z3251 127),(R Z6845 u68 68),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u90 Z499 90),Z4496,(R u90 Z499 90),(R u90 Z499 90)⟩,⟨Z1504,Z5460,Z1504,Z1504⟩,⟨(R u122 (R u113 Z2572 113) 122),Z6283,(R u122 (R u113 Z2572 113) 122),(R u122 (R u113 Z2572 113) 122)⟩,⟨Z3452,(R Z7011 u44 44),Z3452,Z3452⟩⟩,⟨⟨Z688,Z4827,Z688,Z688⟩,⟨(R Z1814 u100 100),(R (R Z5768 u100 100) u106 106),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u127 Z2834 127),Z6559,(R u127 Z2834 127),(R u127 Z2834 127)⟩,⟨Z3666,(R Z7177 u82 82),Z3666,Z3666⟩⟩⟩,⟨⟨⟨Z88,Z3950,(R Z7625 u44 44),Z88⟩,⟨Z934,(R (R Z5082 u22 22) u86 86),Z934,Z934⟩,⟨(R (R Z2160 u44 44) u58 58),Z6042,(R (R Z2160 u44 44) u58 58),(R (R Z2160 u44 44) u58 58)⟩,⟨(R u122 Z3108 122),(R (R (R Z6752 u68 68) u82 82) u92 92),(R u122 Z3108 122),(R u122 Z3108 122)⟩⟩,⟨⟨(R u79 Z346 79),(R (R (R Z4273 u22 22) u86 86) u100 100),Z7766,(R u79 Z346 79)⟩,⟨(R u122 (R u90 Z1333 90) 122),(R (R Z5365 u22 22) u86 86),(R u122 (R u90 Z1333 90) 122),(R u122 (R u90 Z1333 90) 122)⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z6182 u82 82),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u63 Z3269 63),(R (R Z6876 u44 44) u68 68),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u79 Z550 79),(R Z4624 u106 106),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z5615 u100 100),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2635 113),Z6410,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3500,(R Z7050 u82 82),Z3500,Z3500⟩⟩,⟨⟨(R Z720 u110 110),Z4910,(R Z720 u110 110),(R Z720 u110 110)⟩,⟨(R Z1896 u38 38),Z5834,(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R (R Z2884 u24 24) u40 40),Z6590,(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩,⟨Z3718,(R Z7248 u82 82),Z3718,Z3718⟩⟩⟩,⟨⟨⟨Z156,Z4052,(R Z7661 u92 92),Z156⟩,⟨(R Z1048 u22 22),Z5143,(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨Z2237,(R Z6082 u44 44),Z2237,Z2237⟩,⟨(R u127 Z3165 127),(R (R Z6788 u44 44) u68 68),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u1 Z414 1),(R (R Z4302 u22 22) u86 86),(R Z7813 u110 110),(R u1 Z414 1)⟩,⟨(R Z1388 u92 92),(R (R (R Z5390 u22 22) u86 86) u106 106),(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨(R u49 Z2511 49),(R Z6211 u82 82),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3317,(R Z6914 u82 82),Z3317,Z3317⟩⟩,⟨⟨(R Z588 u44 44),Z4692,(R Z588 u44 44),(R Z588 u44 44)⟩,⟨(R Z1655 u92 92),Z5681,(R Z1655 u92 92),(R Z1655 u92 92)⟩,⟨Z2700,(R Z6455 u92 92),Z2700,Z2700⟩,⟨Z3572,Z7120,Z3572,Z3572⟩⟩,⟨⟨(R u79 Z743 79),(R (R Z4948 u22 22) u86 86),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u104 (R u102 Z1966 102) 104),(R Z5954 u68 68),(R u104 (R u102 Z1966 102) 104),(R u104 (R u102 Z1966 102) 104)⟩,⟨(R u49 Z2929 49),Z6620,(R u49 Z2929 49),(R u49 Z2929 49)⟩,⟨Z3759,(R (R Z7287 u82 82) u110 110),Z3759,Z3759⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3829,(R Z7449 u110 110),(R u65 Z21 65)⟩,⟨(R u15 Z764 15),Z5008,(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R u104 (R u102 Z2071 102) 104),(R Z5996 u68 68),(R u104 (R u102 Z2071 102) 104),(R u104 (R u102 Z2071 102) 104)⟩,⟨Z3018,(R Z6691 u110 110),Z3018,Z3018⟩⟩,⟨⟨(R u65 Z239 65),(R (R Z4128 u22 22) u86 86),Z7709,(R u65 Z239 65)⟩,⟨Z1167,(R (R Z5316 u22 22) u86 86),Z1167,Z1167⟩,⟨Z2318,Z6127,Z2318,Z2318⟩,⟨(R u63 Z3234 63),(R Z6830 u68 68),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨Z474,Z4440,Z474,Z474⟩,⟨Z1481,(R (R Z5412 u22 22) u86 86),Z1481,Z1481⟩,⟨(R u113 Z2538 113),Z6255,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3397,Z6989,Z3397,Z3397⟩⟩,⟨⟨(R u79 Z648 79),(R (R Z4786 u22 22) u86 86),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1770,Z5743,Z1770,Z1770⟩,⟨(R (R Z2777 u22 22) u38 38),Z6538,(R (R Z2777 u22 22) u38 38),(R (R Z2777 u22 22) u38 38)⟩,⟨Z3635,Z7149,Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3877,(R Z7567 u92 92),(R u1 Z38 1)⟩,⟨(R u49 (R u1 Z827 1) 49),Z5047,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z2121,(R Z6022 u68 68),Z2121,Z2121⟩,⟨Z3068,(R Z6728 u68 68),Z3068,Z3068⟩⟩,⟨⟨(R u15 Z305 15),(R (R Z4255 u22 22) u86 86),(R Z7744 u110 110),(R u15 Z305 15)⟩,⟨(R Z1257 u26 26),(R (R Z5349 u22 22) u86 86),(R Z1257 u26 26),(R Z1257 u26 26)⟩,⟨Z2360,(R Z6154 u110 110),Z2360,Z2360⟩,⟨(R u127 Z3255 127),(R (R Z6851 u44 44) u68 68),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u15 Z513 15),(R Z4526 u106 106),(R u15 Z513 15),(R u15 Z513 15)⟩,⟨(R u90 Z1527 90),(R Z5471 u100 100),(R u90 Z1527 90),(R u90 Z1527 90)⟩,⟨(R u49 Z2596 49),Z6310,(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3460,(R Z7028 u44 44),Z3460,Z3460⟩⟩,⟨⟨Z693,Z4857,Z693,Z693⟩,⟨Z1822,(R (R Z5773 u100 100) u106 106),Z1822,Z1822⟩,⟨(R u127 Z2846 127),Z6563,(R u127 Z2846 127),(R u127 Z2846 127)⟩,⟨Z3683,(R Z7224 u82 82),Z3683,Z3683⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R (R Z3988 u22 22) u86 86),(R (R Z7638 u44 44) u92 92),(R u1 Z102 1)⟩,⟨(R u84 Z949 84),(R (R Z5086 u22 22) u86 86),(R u84 Z949 84),(R u84 Z949 84)⟩,⟨Z2204,(R Z6056 u92 92),Z2204,Z2204⟩,⟨(R Z3122 u92 92),(R (R Z6756 u68 68) u82 82),(R Z3122 u92 92),(R Z3122 u92 92)⟩⟩,⟨⟨Z364,(R (R Z4282 u22 22) u86 86),(R Z7783 u110 110),Z364⟩,⟨Z1349,(R (R Z5369 u22 22) u86 86),Z1349,Z1349⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z6191 u82 82),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u63 Z3273 63),(R Z6884 u82 82),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u79 Z557 79),Z4640,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u127 (R u79 Z1589 79) 127),Z5631,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨Z2653,Z6415,Z2653,Z2653⟩,⟨Z3519,Z7097,Z3519,Z3519⟩⟩,⟨⟨(R u15 Z726 15),Z4917,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R u102 Z1901 102),(R Z5848 u106 106),(R u102 Z1901 102),(R u102 Z1901 102)⟩,⟨(R u104 Z2891 104),Z6595,(R u104 Z2891 104),(R u104 Z2891 104)⟩,⟨Z3724,(R Z7254 u82 82),Z3724,Z3724⟩⟩⟩,⟨⟨⟨(R Z165 u20 20),Z4064,(R (R Z7674 u92 92) u110 110),(R Z165 u20 20)⟩,⟨(R Z1071 u86 86),(R Z5149 u100 100),(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨Z2274,(R Z6087 u110 110),Z2274,Z2274⟩,⟨Z3186,(R Z6808 u68 68),Z3186,Z3186⟩⟩,⟨⟨(R u1 Z424 1),(R (R Z4308 u22 22) u86 86),(R Z7837 u110 110),(R u1 Z424 1)⟩,⟨Z1393,(R (R Z5394 u22 22) u86 86),Z1393,Z1393⟩,⟨(R u49 Z2515 49),(R (R Z6216 u44 44) u82 82),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3324,Z6938,Z3324,Z3324⟩⟩,⟨⟨(R (R Z612 u68 68) u92 92),Z4700,(R (R Z612 u68 68) u92 92),(R (R Z612 u68 68) u92 92)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5704,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2712 49),(R (R Z6476 u44 44) u92 92),(R u49 Z2712 49),(R u49 Z2712 49)⟩,⟨Z3585,Z7126,Z3585,Z3585⟩⟩,⟨⟨(R u79 Z747 79),Z4953,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1989,(R Z5960 u68 68),Z1989,Z1989⟩,⟨(R u122 (R u113 Z2943 113) 122),(R Z6656 u44 44),(R u122 (R u113 Z2943 113) 122),(R u122 (R u113 Z2943 113) 122)⟩,⟨Z3763,(R Z7332 u92 92),Z3763,Z3763⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3854,Z7458,(R u65 Z25 65)⟩,⟨(R u15 Z768 15),(R (R Z5014 u100 100) u106 106),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z2084,(R Z6006 u68 68),Z2084,Z2084⟩,⟨(R u63 Z3025 63),Z6702,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨Z258,Z4146,(R Z7724 u44 44),Z258⟩,⟨(R u88 (R u84 Z1214 84) 88),(R (R Z5321 u22 22) u86 86),(R u88 (R u84 Z1214 84) 88),(R u88 (R u84 Z1214 84) 88)⟩,⟨Z2340,Z6132,Z2340,Z2340⟩,⟨(R u63 Z3239 63),(R (R Z6835 u68 68) u110 110),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R Z483 u26 26),Z4456,(R Z483 u26 26),(R Z483 u26 26)⟩,⟨Z1493,(R (R Z5416 u22 22) u86 86),Z1493,Z1493⟩,⟨(R u49 Z2544 49),Z6262,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3418,(R Z6996 u44 44),Z3418,Z3418⟩⟩,⟨⟨(R u79 Z659 79),(R (R Z4791 u22 22) u86 86),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1788,Z5748,Z1788,Z1788⟩,⟨(R u102 Z2787 102),Z6547,(R u102 Z2787 102),(R u102 Z2787 102)⟩,⟨Z3642,Z7160,Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3881,Z7591,(R u1 Z42 1)⟩,⟨(R u113 (R u65 Z856 65) 113),Z5053,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R Z2133 u106 106),Z6031,(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R (R Z3092 u44 44) u58 58),(R Z6737 u68 68),(R (R Z3092 u44 44) u58 58),(R (R Z3092 u44 44) u58 58)⟩⟩,⟨⟨(R u15 Z320 15),(R (R Z4264 u22 22) u86 86),(R Z7755 u110 110),(R u15 Z320 15)⟩,⟨(R u90 Z1264 90),(R (R (R Z5353 u22 22) u86 86) u100 100),(R u90 Z1264 90),(R u90 Z1264 90)⟩,⟨(R Z2369 u38 38),Z6159,(R Z2369 u38 38),(R Z2369 u38 38)⟩,⟨(R u127 Z3259 127),(R (R Z6859 u68 68) u110 110),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u15 Z524 15),(R Z4560 u100 100),(R u15 Z524 15),(R u15 Z524 15)⟩,⟨(R u90 Z1533 90),Z5596,(R u90 Z1533 90),(R u90 Z1533 90)⟩,⟨(R u49 Z2610 49),Z6319,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3467,Z7034,Z3467,Z3467⟩⟩,⟨⟨Z703,(R Z4885 u106 106),Z703,Z703⟩,⟨(R (R Z1843 u40 40) u44 44),(R Z5784 u100 100),(R (R Z1843 u40 40) u44 44),(R (R Z1843 u40 40) u44 44)⟩,⟨(R u127 Z2852 127),Z6579,(R u127 Z2852 127),(R u127 Z2852 127)⟩,⟨Z3697,(R (R (R Z7233 u44 44) u82 82) u92 92),Z3697,Z3697⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4004,(R Z7646 u92 92),(R u65 Z128 65)⟩,⟨Z969,(R Z5120 u106 106),Z969,Z969⟩,⟨(R Z2214 u44 44),Z6066,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R u63 Z3140 63),(R (R Z6761 u68 68) u82 82),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),(R (R (R Z4288 u22 22) u86 86) u106 106),(R Z7789 u44 44),(R (R Z379 u24 24) u40 40)⟩,⟨Z1357,(R (R (R Z5374 u22 22) u86 86) u100 100),Z1357,Z1357⟩,⟨(R Z2477 u44 44),(R Z6196 u82 82),(R Z2477 u44 44),(R Z2477 u44 44)⟩,⟨(R u127 Z3293 127),Z6892,(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨Z568,(R Z4660 u106 106),Z568,Z568⟩,⟨Z1606,Z5639,Z1606,Z1606⟩,⟨(R Z2670 u20 20),(R Z6430 u44 44),(R Z2670 u20 20),(R Z2670 u20 20)⟩,⟨Z3538,(R Z7109 u92 92),Z3538,Z3538⟩⟩,⟨⟨(R u15 Z731 15),(R (R Z4939 u22 22) u86 86),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1923,Z5863,Z1923,Z1923⟩,⟨(R u88 Z2898 88),(R Z6610 u44 44),(R u88 Z2898 88),(R u88 Z2898 88)⟩,⟨Z3741,(R (R Z7261 u82 82) u110 110),Z3741,Z3741⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),Z4078,(R (R Z7682 u92 92) u110 110),(R u1 Z200 1)⟩,⟨Z1129,(R Z5165 u106 106),Z1129,Z1129⟩,⟨(R (R Z2289 u100 100) u106 106),Z6092,(R (R Z2289 u100 100) u106 106),(R (R Z2289 u100 100) u106 106)⟩,⟨(R Z3200 u58 58),(R Z6815 u68 68),(R Z3200 u58 58),(R Z3200 u58 58)⟩⟩,⟨⟨(R u65 Z440 65),Z4324,(R Z7846 u44 44),(R u65 Z440 65)⟩,⟨Z1413,(R (R (R Z5398 u22 22) u86 86) u106 106),Z1413,Z1413⟩,⟨(R u113 Z2526 113),(R Z6222 u82 82),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3351,(R Z6959 u92 92),Z3351,Z3351⟩⟩,⟨⟨(R (R Z616 u68 68) u92 92),Z4720,(R (R Z616 u68 68) u92 92),(R (R Z616 u68 68) u92 92)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5713 u100 100),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2732 113),(R Z6486 u92 92),(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3595,(R Z7132 u44 44),Z3595,Z3595⟩⟩,⟨⟨(R u79 Z751 79),Z4964,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u104 Z2004 104),(R Z5966 u68 68),(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨(R u113 Z2953 113),Z6663,(R u113 Z2953 113),(R u113 Z2953 113)⟩,⟨Z3773,(R Z7357 u44 44),Z3773,Z3773⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3810,(R Z7428 u92 92),(R u1 Z8 1)⟩,⟨(R u79 Z757 79),Z4987,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z2029,(R Z5980 u68 68),Z2029,Z2029⟩,⟨(R u122 (R u90 Z2995 90) 122),(R (R Z6675 u44 44) u110 110),(R u122 (R u90 Z2995 90) 122),(R u122 (R u90 Z2995 90) 122)⟩⟩,⟨⟨(R u65 Z221 65),Z4100,(R Z7692 u44 44),(R u65 Z221 65)⟩,⟨(R Z1153 u24 24),(R Z5174 u106 106),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R (R Z2294 u100 100) u106 106),(R Z6104 u82 82),(R (R Z2294 u100 100) u106 106),(R (R Z2294 u100 100) u106 106)⟩,⟨(R u122 Z3210 122),(R (R Z6821 u68 68) u92 92),(R u122 Z3210 122),(R u122 Z3210 122)⟩⟩,⟨⟨(R u65 Z450 65),Z4352,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1447,(R (R Z5404 u22 22) u86 86),Z1447,Z1447⟩,⟨(R u113 Z2531 113),(R Z6228 u82 82),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3373,(R Z6973 u92 92),Z3373,Z3373⟩⟩,⟨⟨(R u15 Z622 15),Z4740,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R Z1733 u38 38),Z5728,(R Z1733 u38 38),(R Z1733 u38 38)⟩,⟨(R u113 Z2744 113),Z6512,(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3616,Z7139,Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3864,Z7476,(R u65 Z30 65)⟩,⟨(R u79 Z789 79),Z5031,(R u79 Z789 79),(R u79 Z789 79)⟩,⟨Z2093,(R (R Z6012 u44 44) u68 68),Z2093,Z2093⟩,⟨(R u127 Z3050 127),(R (R Z6719 u68 68) u92 92),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R (R Z273 u22 22) u38 38),Z4172,Z7735,(R (R Z273 u22 22) u38 38)⟩,⟨(R u88 (R u84 Z1226 84) 88),(R (R Z5340 u22 22) u86 86),(R u88 (R u84 Z1226 84) 88),(R u88 (R u84 Z1226 84) 88)⟩,⟨Z2347,Z6140,Z2347,Z2347⟩,⟨(R u127 Z3248 127),(R Z6842 u68 68),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u90 Z491 90),(R Z4488 u106 106),(R u90 Z491 90),(R u90 Z491 90)⟩,⟨Z1499,Z5441,Z1499,Z1499⟩,⟨(R u113 Z2568 113),(R Z6276 u44 44),(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨Z3437,(R Z7005 u110 110),Z3437,Z3437⟩⟩,⟨⟨Z678,(R (R Z4796 u22 22) u86 86),Z678,Z678⟩,⟨Z1811,(R Z5764 u100 100),Z1811,Z1811⟩,⟨(R u63 Z2814 63),(R Z6555 u110 110),(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3661,(R Z7167 u110 110),Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z3910 u22 22) u86 86),(R Z7600 u44 44),(R u65 Z68 65)⟩,⟨(R (R Z888 u20 20) u26 26),(R (R (R Z5078 u22 22) u86 86) u100 100),(R (R Z888 u20 20) u26 26),(R (R Z888 u20 20) u26 26)⟩,⟨Z2145,Z6038,Z2145,Z2145⟩,⟨(R u122 Z3099 122),(R (R Z6744 u68 68) u110 110),(R u122 Z3099 122),(R u122 Z3099 122)⟩⟩,⟨⟨(R u79 Z341 79),(R (R Z4270 u22 22) u86 86),(R Z7761 u44 44),(R u79 Z341 79)⟩,⟨(R u90 Z1320 90),(R (R Z5361 u22 22) u86 86),(R u90 Z1320 90),(R u90 Z1320 90)⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z6172 u82 82),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u63 Z3266 63),(R Z6871 u68 68),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u79 Z543 79),(R Z4576 u100 100),(R u79 Z543 79),(R u79 Z543 79)⟩,⟨(R u90 Z1545 90),Z5603,(R u90 Z1545 90),(R u90 Z1545 90)⟩,⟨(R u113 Z2632 113),(R Z6336 u110 110),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3495,(R Z7047 u82 82),Z3495,Z3495⟩⟩,⟨⟨Z714,(R (R Z4905 u22 22) u86 86),Z714,Z714⟩,⟨(R Z1892 u38 38),Z5824,(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R Z2880 u40 40),(R Z6586 u110 110),(R Z2880 u40 40),(R Z2880 u40 40)⟩,⟨Z3708,(R (R Z7244 u82 82) u110 110),Z3708,Z3708⟩⟩⟩,⟨⟨⟨Z148,Z4032,(R (R Z7655 u44 44) u92 92),Z148⟩,⟨Z1038,(R Z5138 u100 100),Z1038,Z1038⟩,⟨Z2224,Z6078,Z2224,Z2224⟩,⟨(R u127 Z3162 127),(R Z6783 u68 68),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u104 (R u88 Z399 88) 104),(R (R Z4298 u22 22) u86 86),(R (R Z7808 u44 44) u110 110),(R u104 (R u88 Z399 88) 104)⟩,⟨Z1367,(R (R (R Z5379 u22 22) u86 86) u100 100),Z1367,Z1367⟩,⟨(R Z2503 u110 110),(R Z6203 u82 82),(R Z2503 u110 110),(R Z2503 u110 110)⟩,⟨(R u127 Z3299 127),(R Z6907 u82 82),(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩,⟨⟨Z582,Z4680,Z582,Z582⟩,⟨(R Z1631 u24 24),(R Z5656 u106 106),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u84 Z2688 84),Z6442,(R u84 Z2688 84),(R u84 Z2688 84)⟩,⟨Z3553,(R Z7116 u92 92),Z3553,Z3553⟩⟩,⟨⟨(R u15 Z739 15),(R (R (R Z4945 u22 22) u86 86) u106 106),(R u15 Z739 15),(R u15 Z739 15)⟩,⟨(R u102 Z1960 102),Z5914,(R u102 Z1960 102),(R u102 Z1960 102)⟩,⟨(R u104 (R u88 Z2905 88) 104),(R Z6616 u110 110),(R u104 (R u88 Z2905 88) 104),(R u104 (R u88 Z2905 88) 104)⟩,⟨Z3749,(R (R (R Z7283 u44 44) u82 82) u110 110),Z3749,Z3749⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3826,Z7444,(R u1 Z18 1)⟩,⟨(R u15 Z761 15),(R Z5002 u100 100),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R u104 Z2064 104),(R Z5992 u68 68),(R u104 Z2064 104),(R u104 Z2064 104)⟩,⟨(R u122 (R u90 Z3006 90) 122),(R Z6682 u44 44),(R u122 (R u90 Z3006 90) 122),(R u122 (R u90 Z3006 90) 122)⟩⟩,⟨⟨(R u65 Z232 65),(R (R Z4125 u22 22) u86 86),(R Z7700 u44 44),(R u65 Z232 65)⟩,⟨(R u88 Z1159 88),Z5189,(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨Z2314,Z6111,Z2314,Z2314⟩,⟨(R Z3227 u110 110),(R (R Z6826 u68 68) u92 92),(R Z3227 u110 110),(R Z3227 u110 110)⟩⟩,⟨⟨Z463,Z4422,Z463,Z463⟩,⟨Z1465,(R (R Z5408 u22 22) u86 86),Z1465,Z1465⟩,⟨(R u113 Z2535 113),(R Z6246 u92 92),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3392,(R Z6980 u92 92),Z3392,Z3392⟩⟩,⟨⟨(R u79 Z645 79),Z4757,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R Z1737 u38 38),(R Z5737 u106 106),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨Z2764,Z6534,Z2764,Z2764⟩,⟨Z3620,Z7143,Z3620,Z3620⟩⟩⟩,⟨⟨⟨Z35,Z3874,(R Z7483 u110 110),Z35⟩,⟨(R u79 Z794 79),(R Z5037 u106 106),(R u79 Z794 79),(R u79 Z794 79)⟩,⟨Z2105,(R Z6018 u68 68),Z2105,Z2105⟩,⟨(R u127 Z3061 127),(R Z6725 u68 68),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R Z294 u86 86),Z4188,Z7739,(R Z294 u86 86)⟩,⟨Z1235,(R (R (R Z5345 u22 22) u86 86) u106 106),Z1235,Z1235⟩,⟨Z2354,(R Z6150 u44 44),Z2354,Z2354⟩,⟨(R u127 Z3252 127),(R Z6846 u68 68),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u90 Z502 90),Z4500,(R u90 Z502 90),(R u90 Z502 90)⟩,⟨Z1510,Z5462,Z1510,Z1510⟩,⟨(R u122 (R u113 Z2575 113) 122),Z6284,(R u122 (R u113 Z2575 113) 122),(R u122 (R u113 Z2575 113) 122)⟩,⟨Z3455,Z7013,Z3455,Z3455⟩⟩,⟨⟨Z689,Z4836,Z689,Z689⟩,⟨(R Z1815 u100 100),(R (R Z5769 u100 100) u106 106),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u127 Z2837 127),Z6560,(R u127 Z2837 127),(R u127 Z2837 127)⟩,⟨Z3668,(R Z7194 u82 82),Z3668,Z3668⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3976,Z7630,(R u1 Z89 1)⟩,⟨(R Z940 u20 20),(R (R Z5083 u22 22) u86 86),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R (R Z2162 u44 44) u58 58),Z6050,(R (R Z2162 u44 44) u58 58),(R (R Z2162 u44 44) u58 58)⟩,⟨(R u122 Z3109 122),(R (R Z6753 u68 68) u82 82),(R u122 Z3109 122),(R u122 Z3109 122)⟩⟩,⟨⟨Z349,(R (R (R Z4274 u22 22) u86 86) u100 100),(R Z7771 u44 44),Z349⟩,⟨(R (R u90 (R Z1335 u82 82) 90) u92 92),(R (R (R Z5366 u22 22) u86 86) u106 106),(R (R u90 (R Z1335 u82 82) 90) u92 92),(R (R u90 (R Z1335 u82 82) 90) u92 92)⟩,⟨(R u127 (R u79 Z2437 79) 127),(R Z6184 u82 82),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u63 Z3270 63),(R (R Z6878 u68 68) u110 110),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u79 Z551 79),Z4628,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5625 u106 106),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2636 113),Z6411,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3501,(R Z7070 u92 92),Z3501,Z3501⟩⟩,⟨⟨(R Z721 u110 110),Z4913,(R Z721 u110 110),(R Z721 u110 110)⟩,⟨Z1897,(R Z5843 u106 106),Z1897,Z1897⟩,⟨(R (R Z2885 u24 24) u40 40),Z6591,(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩,⟨Z3719,(R Z7251 u82 82),Z3719,Z3719⟩⟩⟩,⟨⟨⟨Z159,(R (R Z4058 u22 22) u86 86),(R (R Z7662 u44 44) u92 92),Z159⟩,⟨Z1063,Z5144,Z1063,Z1063⟩,⟨Z2238,(R Z6083 u44 44),Z2238,Z2238⟩,⟨(R u127 Z3166 127),(R (R Z6789 u68 68) u110 110),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u1 Z415 1),(R (R Z4303 u22 22) u86 86),Z7815,(R u1 Z415 1)⟩,⟨(R Z1389 u92 92),(R (R Z5391 u22 22) u86 86),(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨(R u49 Z2512 49),(R Z6212 u82 82),(R u49 Z2512 49),(R u49 Z2512 49)⟩,⟨Z3318,Z6921,Z3318,Z3318⟩⟩,⟨⟨(R Z590 u44 44),Z4694,(R Z590 u44 44),(R Z590 u44 44)⟩,⟨Z1659,Z5683,Z1659,Z1659⟩,⟨(R u49 Z2705 49),(R Z6460 u92 92),(R u49 Z2705 49),(R u49 Z2705 49)⟩,⟨Z3575,(R Z7123 u44 44),Z3575,Z3575⟩⟩,⟨⟨(R u79 Z744 79),(R (R Z4949 u22 22) u86 86),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u102 Z1969 102),(R Z5955 u68 68),(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨(R u49 Z2930 49),Z6623,(R u49 Z2930 49),(R u49 Z2930 49)⟩,⟨Z3760,(R (R Z7288 u82 82) u110 110),Z3760,Z3760⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3830,Z7450,(R u65 Z22 65)⟩,⟨(R u15 Z765 15),Z5009,(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R u104 (R u102 Z2072 102) 104),(R Z5998 u68 68),(R u104 (R u102 Z2072 102) 104),(R u104 (R u102 Z2072 102) 104)⟩,⟨(R u63 Z3019 63),(R Z6692 u110 110),(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨Z244,Z4132,(R Z7719 u110 110),Z244⟩,⟨Z1168,(R (R (R Z5317 u22 22) u86 86) u100 100),Z1168,Z1168⟩,⟨Z2319,Z6129,Z2319,Z2319⟩,⟨(R u63 Z3235 63),(R Z6831 u68 68),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨Z477,(R Z4444 u106 106),Z477,Z477⟩,⟨Z1482,(R (R Z5413 u22 22) u86 86),Z1482,Z1482⟩,⟨(R u113 Z2540 113),Z6256,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3399,Z6990,Z3399,Z3399⟩⟩,⟨⟨(R u79 Z656 79),(R (R Z4787 u22 22) u86 86),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1772,Z5744,Z1772,Z1772⟩,⟨(R (R Z2778 u22 22) u38 38),Z6539,(R (R Z2778 u22 22) u38 38),(R (R Z2778 u22 22) u38 38)⟩,⟨Z3637,Z7150,Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3878,(R Z7568 u92 92),(R u1 Z39 1)⟩,⟨(R u49 (R u1 Z830 1) 49),Z5050,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z2122,(R Z6023 u68 68),Z2122,Z2122⟩,⟨Z3071,(R Z6729 u68 68),Z3071,Z3071⟩⟩,⟨⟨(R u15 Z308 15),(R (R Z4256 u22 22) u86 86),Z7745,(R u15 Z308 15)⟩,⟨(R Z1259 u26 26),(R (R Z5350 u22 22) u86 86),(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨Z2361,(R Z6155 u110 110),Z2361,Z2361⟩,⟨(R u127 Z3256 127),(R (R Z6852 u68 68) u110 110),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u15 Z517 15),(R Z4528 u106 106),(R u15 Z517 15),(R u15 Z517 15)⟩,⟨Z1529,Z5484,Z1529,Z1529⟩,⟨(R u49 Z2597 49),Z6311,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3463,(R Z7029 u44 44),Z3463,Z3463⟩⟩,⟨⟨Z694,(R (R Z4861 u100 100) u106 106),Z694,Z694⟩,⟨Z1828,(R Z5779 u100 100),Z1828,Z1828⟩,⟨(R u127 Z2847 127),Z6564,(R u127 Z2847 127),(R u127 Z2847 127)⟩,⟨Z3684,(R (R Z7227 u82 82) u92 92),Z3684,Z3684⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3992,(R (R Z7639 u92 92) u110 110),(R u1 Z104 1)⟩,⟨(R u84 Z950 84),(R (R Z5087 u22 22) u86 86),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨(R Z2210 u44 44),Z6062,(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨Z3124,(R (R Z6758 u68 68) u82 82),Z3124,Z3124⟩⟩,⟨⟨(R (R Z376 u24 24) u40 40),(R (R Z4283 u22 22) u86 86),Z7784,(R (R Z376 u24 24) u40 40)⟩,⟨Z1351,(R (R Z5370 u22 22) u86 86),Z1351,Z1351⟩,⟨Z2454,(R Z6192 u82 82),Z2454,Z2454⟩,⟨(R u63 Z3274 63),(R Z6889 u92 92),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨Z562,Z4648,Z562,Z562⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5633 u106 106),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨Z2658,Z6416,Z2658,Z2658⟩,⟨Z3521,Z7105,Z3521,Z3521⟩⟩,⟨⟨(R u15 Z727 15),Z4919,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R u102 Z1905 102),(R Z5849 u106 106),(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R u88 Z2892 88),Z6596,(R u88 Z2892 88),(R u88 Z2892 88)⟩,⟨Z3733,(R Z7255 u82 82),Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R Z167 u20 20),Z4072,(R (R (R Z7678 u44 44) u92 92) u110 110),(R Z167 u20 20)⟩,⟨(R Z1072 u86 86),(R (R Z5150 u100 100) u106 106),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨Z2275,(R Z6088 u110 110),Z2275,Z2275⟩,⟨Z3197,(R Z6809 u68 68),Z3197,Z3197⟩⟩,⟨⟨(R u1 Z426 1),(R (R Z4310 u22 22) u86 86),Z7840,(R u1 Z426 1)⟩,⟨Z1400,(R (R Z5395 u22 22) u86 86),Z1400,Z1400⟩,⟨(R u49 Z2518 49),(R (R Z6218 u82 82) u110 110),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3325,(R Z6941 u44 44),Z3325,Z3325⟩⟩,⟨⟨(R Z613 u68 68),Z4708,(R Z613 u68 68),(R Z613 u68 68)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5709 u100 100),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2719 49),(R (R Z6478 u92 92) u110 110),(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3589,Z7128,Z3589,Z3589⟩⟩,⟨⟨(R u79 Z748 79),Z4955,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1990,(R (R Z5962 u68 68) u82 82),Z1990,Z1990⟩,⟨(R u122 (R u113 Z2946 113) 122),(R Z6658 u110 110),(R u122 (R u113 Z2946 113) 122),(R u122 (R u113 Z2946 113) 122)⟩,⟨Z3764,(R (R Z7338 u44 44) u92 92),Z3764,Z3764⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3858,(R Z7463 u44 44),(R u65 Z26 65)⟩,⟨(R u79 Z785 79),(R Z5017 u100 100),(R u79 Z785 79),(R u79 Z785 79)⟩,⟨Z2086,(R Z6007 u68 68),Z2086,Z2086⟩,⟨(R u63 Z3031 63),Z6703,(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨(R Z269 u38 38),(R Z4152 u100 100),(R Z7727 u110 110),(R Z269 u38 38)⟩,⟨(R u88 (R u84 Z1215 84) 88),(R (R Z5323 u22 22) u86 86),(R u88 (R u84 Z1215 84) 88),(R u88 (R u84 Z1215 84) 88)⟩,⟨(R Z2342 u110 110),Z6134,(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨(R u63 Z3241 63),(R Z6836 u68 68),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R Z484 u26 26),Z4460,(R Z484 u26 26),(R Z484 u26 26)⟩,⟨Z1494,(R (R Z5417 u22 22) u86 86),Z1494,Z1494⟩,⟨(R u49 Z2545 49),Z6263,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3420,(R Z6997 u110 110),Z3420,Z3420⟩⟩,⟨⟨(R u79 Z660 79),(R (R (R Z4792 u22 22) u86 86) u106 106),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1789,Z5749,Z1789,Z1789⟩,⟨(R u102 Z2793 102),Z6548,(R u102 Z2793 102),(R u102 Z2793 102)⟩,⟨Z3644,Z7161,Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3882,(R Z7592 u44 44),(R u1 Z43 1)⟩,⟨(R u113 (R u65 Z857 65) 113),(R (R Z5073 u22 22) u86 86),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R Z2134 u106 106),Z6032,(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨(R (R Z3094 u44 44) u58 58),(R Z6738 u68 68),(R (R Z3094 u44 44) u58 58),(R (R Z3094 u44 44) u58 58)⟩⟩,⟨⟨(R u79 Z331 79),(R (R Z4266 u22 22) u86 86),Z7756,(R u79 Z331 79)⟩,⟨(R u90 Z1265 90),(R (R Z5355 u22 22) u86 86),(R u90 Z1265 90),(R u90 Z1265 90)⟩,⟨(R Z2370 u38 38),Z6160,(R Z2370 u38 38),(R Z2370 u38 38)⟩,⟨(R u127 Z3260 127),(R Z6860 u68 68),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u15 Z525 15),(R (R Z4562 u100 100) u106 106),(R u15 Z525 15),(R u15 Z525 15)⟩,⟨Z1536,Z5597,Z1536,Z1536⟩,⟨(R u113 Z2621 113),Z6328,(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3488,(R (R Z7041 u82 82) u92 92),Z3488,Z3488⟩⟩,⟨⟨Z705,(R Z4888 u106 106),Z705,Z705⟩,⟨(R (R Z1844 u40 40) u44 44),(R Z5785 u100 100),(R (R Z1844 u40 40) u44 44),(R (R Z1844 u40 40) u44 44)⟩,⟨Z2855,Z6580,Z2855,Z2855⟩,⟨Z3701,(R (R (R Z7234 u82 82) u92 92) u110 110),Z3701,Z3701⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4012 u100 100),(R (R Z7647 u44 44) u92 92),(R u65 Z129 65)⟩,⟨(R u88 (R u84 Z1003 84) 88),Z5125,(R u88 (R u84 Z1003 84) 88),(R u88 (R u84 Z1003 84) 88)⟩,⟨Z2217,Z6067,Z2217,Z2217⟩,⟨(R u127 Z3151 127),(R (R Z6767 u68 68) u92 92),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u88 Z382 88),(R (R Z4290 u22 22) u86 86),(R Z7791 u110 110),(R u88 Z382 88)⟩,⟨Z1361,(R (R (R (R Z5375 u22 22) u86 86) u100 100) u106 106),Z1361,Z1361⟩,⟨(R Z2478 u40 40),(R Z6198 u82 82),(R Z2478 u40 40),(R Z2478 u40 40)⟩,⟨(R u127 Z3294 127),(R Z6896 u44 44),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨Z573,(R Z4662 u106 106),Z573,Z573⟩,⟨(R Z1627 u24 24),Z5643,(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R Z2671 u20 20),(R Z6434 u110 110),(R Z2671 u20 20),(R Z2671 u20 20)⟩,⟨Z3539,(R Z7110 u92 92),Z3539,Z3539⟩⟩,⟨⟨(R u15 Z732 15),(R (R Z4940 u22 22) u86 86),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R u104 (R u102 Z1951 102) 104),Z5864,(R u104 (R u102 Z1951 102) 104),(R u104 (R u102 Z1951 102) 104)⟩,⟨(R u88 Z2900 88),(R Z6611 u44 44),(R u88 Z2900 88),(R u88 Z2900 88)⟩,⟨Z3742,(R Z7262 u82 82),Z3742,Z3742⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),(R Z4084 u100 100),(R (R Z7683 u92 92) u110 110),(R u1 Z201 1)⟩,⟨Z1141,Z5166,Z1141,Z1141⟩,⟨(R (R Z2290 u100 100) u106 106),Z6094,(R (R Z2290 u100 100) u106 106),(R (R Z2290 u100 100) u106 106)⟩,⟨Z3201,(R Z6816 u68 68),Z3201,Z3201⟩⟩,⟨⟨(R u65 Z441 65),(R Z4332 u100 100),(R Z7849 u110 110),(R u65 Z441 65)⟩,⟨(R (R Z1415 u20 20) u26 26),(R (R (R Z5399 u22 22) u86 86) u106 106),(R (R Z1415 u20 20) u26 26),(R (R Z1415 u20 20) u26 26)⟩,⟨(R u113 Z2527 113),(R Z6223 u82 82),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3352,Z6960,Z3352,Z3352⟩⟩,⟨⟨(R (R Z617 u68 68) u92 92),Z4724,(R (R Z617 u68 68) u92 92),(R (R Z617 u68 68) u92 92)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5715 u100 100),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2733 113),Z6494,(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3602,(R Z7133 u110 110),Z3602,Z3602⟩⟩,⟨⟨(R u79 Z752 79),Z4965,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R u104 Z2006 104),(R Z5967 u68 68),(R u104 Z2006 104),(R u104 Z2006 104)⟩,⟨(R u113 Z2955 113),Z6664,(R u113 Z2955 113),(R u113 Z2955 113)⟩,⟨Z3774,(R Z7365 u44 44),Z3774,Z3774⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30739 ok30739)
