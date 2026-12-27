import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s22749 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1597480) (lf 57349) (lf 57349)) (node (lf 1368103) (lf 136353804124246) (lf 1368103) (lf 1368103)) (node (lf 12470404365078690807826) (lf 1044912086343712780) (lf 12470404365078690807826) (lf 12470404365078690807826)) (lf 66528306077753)) (node (node (lf 1138699) (lf 136347495235608) (lf 1138699) (lf 1138699)) (node (lf 11289920815357227335731) (lf 1098983321835044876) (lf 11289920815357227335731) (lf 11289920815357227335731)) (node (lf 2105565) (lf 9002812842170206535722) (lf 2105565) (lf 2105565)) (lf 1056863)) (node (node (lf 5570256915) (lf 963880281889751068) (lf 5570256915) (lf 5570256915)) (node (lf 31339772813353) (lf 6375899196) (lf 31339772813353) (lf 31339772813353)) (node (lf 136905372803301) (lf 127550328864828) (lf 136905372803301) (lf 136905372803301)) (lf 3522847)) (node (node (lf 12550627467) (lf 1135017069340753972) (lf 12550627467) (lf 12550627467)) (node (lf 96718788228421268288241696) (lf 630578719186059272) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (lf 17248952557) (lf 3424599))) (node (node (node (lf 1204363) (lf 16644333688) (lf 1204363) (lf 1204363)) (node (lf 57727112241161) (lf 747672311309844488) (lf 57727112241161) (lf 57727112241161)) (node (lf 16376365204) (lf 801722102096216084) (lf 16376365204) (lf 16376365204)) (lf 1153058410315284712)) (node (node (lf 13624369291) (lf 12482723864) (lf 13624369291) (lf 13624369291)) (node (lf 3825639475) (lf 81370236518420) (lf 3825639475) (lf 3825639475)) (node (lf 1990887) (lf 891810587452407858) (lf 1990887) (lf 1990887)) (lf 8658067577)) (node (node (lf 83417800140907063963435012) (lf 98960341893160) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 66524816023593) (lf 6376063044) (lf 66524816023593) (lf 66524816023593)) (node (lf 7181262891) (lf 1099008059235991620) (lf 7181262891) (lf 7181262891)) (lf 3227955)) (node (node (lf 121506572230805) (lf 927843783054721082) (lf 121506572230805) (lf 121506572230805)) (node (lf 12027736550504854511682) (lf 6789167505832317108232) (lf 12027736550504854511682) (lf 12027736550504854511682)) (lf 16577880275) (lf 3514795))) (node (node (node (lf 10000343173) (lf 900818891184701456) (lf 10000343173) (lf 10000343173)) (node (lf 15771984011) (lf 945830694914506760) (lf 15771984011) (lf 15771984011)) (node (lf 1549304248486510616) (lf 1098959680723976212) (lf 1549304248486510616) (lf 1549304248486510616)) (lf 16846315739)) (node (node (lf 3154255887) (lf 810733698323644444) (lf 3154255887) (lf 3154255887)) (node (lf 7852171285) (lf 93464864194602) (lf 7852171285) (lf 7852171285)) (node (lf 15906709733) (lf 990893079265771576) (lf 15906709733) (lf 15906709733)) (lf 3285391)) (node (node (lf 3691192343) (lf 138546787123240) (lf 3691192343) (lf 3691192343)) (node (lf 138001260044443) (lf 1098987168514957382) (lf 138001260044443) (lf 138001260044443)) (lf 1639378441600868458) (lf 3408193)) (node (node (lf 188431) (lf 9150666026733141884986) (lf 188431) (lf 188431)) (node (lf 13490512009) (lf 74771354583048) (lf 13490512009) (lf 13490512009)) (lf 139104664576181) (lf 3482023))) (node (node (node (lf 13356032135) (lf 119856431841296) (lf 13356032135) (lf 13356032135)) (node (lf 11745419407) (lf 860288693293219852) (lf 11745419407) (lf 11745419407)) (node (lf 68725718605853) (lf 828753595465138214) (lf 68725718605853) (lf 68725718605853)) (lf 114852675792889672121417788)) (node (node (lf 1224988445433233416) (lf 6863008536317934354460) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 93696104730989123407757334) (lf 1098983324385181746) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 16577781959) (lf 1062950674377670712) (lf 16577781959) (lf 16577781959)) (lf 3277077)) (node (node (lf 84626873552489231146975240) (lf 819754092523339828) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 11658630518499585720348) (lf 127556167467096) (lf 11658630518499585720348) (lf 11658630518499585720348)) (lf 16040911023) (lf 3293511)) (node (node (lf 4362346525) (lf 14362935382) (lf 4362346525) (lf 4362346525)) (node (lf 13893198023) (lf 6789068428839538032652) (lf 13893198023) (lf 13893198023)) (lf 7986896983) (lf 3375485)))) (node (node (node (node (lf 155655) (lf 12483584058) (lf 155655) (lf 155655)) (node (lf 100617059360903) (lf 136355548954736) (lf 100617059360903) (lf 100617059360903)) (node (lf 16309215443) (lf 1044912086343942156) (lf 16309215443) (lf 16309215443)) (lf 113643749955258445950943288)) (node (node (lf 5033271307) (lf 98960341893144) (lf 5033271307) (lf 5033271307)) (node (lf 100617462112403) (lf 860280997248581652) (lf 100617462112403) (lf 100617462112403)) (node (lf 876645) (lf 93463052255274) (lf 876645) (lf 876645)) (lf 2105595)) (node (node (lf 12013707411) (lf 117658213859356) (lf 12013707411) (lf 12013707411)) (node (lf 35737953558553) (lf 127550328660028) (lf 35737953558553) (lf 35737953558553)) (node (lf 1117024664621465828) (lf 1098999263142838332) (lf 1117024664621465828) (lf 1117024664621465828)) (lf 3260709)) (node (node (lf 1286173) (lf 131953475846196) (lf 1286173) (lf 1286173)) (node (lf 581699) (lf 6789068426640514777096) (lf 581699) (lf 581699)) (lf 2105585) (lf 3277145))) (node (node (node (lf 1597587) (lf 79169132363792) (lf 1597587) (lf 1597587)) (node (lf 57728185999369) (lf 828737102455177224) (lf 57728185999369) (lf 57728185999369)) (node (lf 103367511432038939215151126) (lf 828743699860488212) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 1153058410315186360)) (node (node (lf 15944059559947) (lf 524312) (lf 15944059559947) (lf 15944059559947)) (node (lf 33538661834773) (lf 1062954525352886292) (lf 33538661834773) (lf 33538661834773)) (node (lf 1990819) (lf 1044932977064706098) (lf 1990819) (lf 1990819)) (lf 8658034753)) (node (node (lf 10182836931262867980292) (lf 837769590141796392) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 12416630964) (lf 129755190755396) (lf 12416630964) (lf 12416630964)) (node (lf 15906726059) (lf 1062977062656868440) (lf 15906726059) (lf 15906726059)) (lf 3359031)) (node (node (lf 121506840682637) (lf 13423296570) (lf 121506840682637) (lf 121506840682637)) (node (lf 98531217821735768159698950) (lf 801715504489578504) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 16309182643) (lf 3342691))) (node (node (node (lf 1543577607) (lf 102264245534736) (lf 1543577607) (lf 1543577607)) (node (lf 1941675) (lf 1044940126038065160) (lf 1941675) (lf 1941675)) (node (lf 67626072694859) (lf 1062930883168206868) (lf 67626072694859) (lf 67626072694859)) (lf 16846119099)) (node (node (lf 9731956871) (lf 10469310492) (lf 9731956871) (lf 9731956871)) (node (lf 134702591025301) (lf 1044940128319766570) (lf 134702591025301) (lf 134702591025301)) (node (lf 1892455) (lf 891813885987291192) (lf 1892455) (lf 1892455)) (lf 3211529)) (node (node (lf 14429642899) (lf 13825065000) (lf 14429642899) (lf 14429642899)) (node (lf 1126004372998013082) (lf 1044946177043005514) (lf 1126004372998013082) (lf 1126004372998013082)) (lf 16175177963) (lf 3522881)) (node (node (lf 1319063) (lf 136352864600128) (lf 1319063) (lf 1319063)) (node (lf 12175328519692063694914) (lf 74772696760328) (lf 12175328519692063694914) (lf 12175328519692063694914)) (lf 139104933028021) (lf 3277173))) (node (node (node (lf 22541129293831) (lf 85764591550488) (lf 22541129293831) (lf 22541129293831)) (node (lf 1433745) (lf 105012756250636) (lf 1433745) (lf 1433745)) (node (lf 191323345494044) (lf 9002839861568947552294) (lf 191323345494044) (lf 191323345494044)) (lf 141304224719085)) (node (node (lf 9731956877) (lf 102265050841116) (lf 9731956877) (lf 9731956877)) (node (lf 101717107859607) (lf 101161445589048) (lf 101717107859607) (lf 101717107859607)) (node (lf 1908841) (lf 9003002001051137835064) (lf 1908841) (lf 1908841)) (lf 3408153)) (node (node (lf 84628054252200188107194376) (lf 900822192135553076) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 11658900736126696718364) (lf 134148203995224) (lf 11658900736126696718364) (lf 11658900736126696718364)) (lf 62129856946281) (lf 3244363)) (node (node (lf 10805813393) (lf 16913072252) (lf 10805813393) (lf 10805813393)) (node (lf 16040714383) (lf 6789149493632830849036) (lf 16040714383) (lf 16040714383)) (lf 16712130791) (lf 3539325)))) (node (node (node (node (lf 1138821) (lf 1638563) (lf 1138821) (lf 1138821)) (node (lf 1035923583015338118) (lf 105012488036360) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 14832787605) (lf 747678906567671828) (lf 14832787605) (lf 14832787605)) (lf 113643749955257345633878072)) (node (node (lf 5033517067) (lf 1116991671687872536) (lf 5033517067) (lf 5033517067)) (node (lf 102816619585683) (lf 105013293056020) (lf 102816619585683) (lf 102816619585683)) (node (lf 942187) (lf 1044928579018194986) (lf 942187) (lf 942187)) (lf 2056439)) (node (node (lf 12013756563) (lf 138548935098396) (lf 12013756563) (lf 12013756563)) (node (lf 66524279136281) (lf 108864469516356) (lf 66524279136281) (lf 66524279136281)) (node (lf 1117024664621449416) (lf 945866977925742660) (lf 1117024664621449416) (lf 1117024664621449416)) (lf 3424553)) (node (node (lf 33537050976269) (lf 900822192269770806) (lf 33537050976269) (lf 33537050976269)) (node (lf 1663171) (lf 8707529810309797806088) (lf 1663171) (lf 1663171)) (lf 7852679219) (lf 3391835))) (node (node (node (lf 4630585349) (lf 702640711002193936) (lf 4630585349) (lf 4630585349)) (node (lf 1342130966965370923) (lf 74773166522376) (lf 1342130966965370923) (lf 1342130966965370923)) (node (lf 118211594469526) (lf 8707691946493453205524) (lf 118211594469526) (lf 118211594469526)) (lf 8389615707)) (node (node (lf 1206980094170578948) (lf 113263120072728) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 64324987412501) (lf 860288695038050342) (lf 64324987412501) (lf 64324987412501)) (node (lf 7047258181) (lf 9002920932959310135346) (lf 7047258181) (lf 7047258181)) (lf 2105597)) (node (node (lf 12147925139) (lf 1116992771199516712) (lf 12147925139) (lf 12147925139)) (node (lf 16644513972) (lf 909835982755938374) (lf 16644513972) (lf 16644513972)) (lf 16846250155) (lf 3440955)) (node (node (lf 990879889489084564) (lf 117660227125306) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 127008023109831) (lf 828737102790721544) (lf 127008023109831) (lf 127008023109831)) (lf 13724936103172250681396) (lf 3178861))) (node (node (node (lf 9597689991) (lf 9664200720) (lf 9597689991) (lf 9597689991)) (node (lf 25841409253391) (lf 1098983321566609416) (lf 25841409253391) (lf 25841409253391)) (node (lf 121510733439179) (lf 1098959680724205588) (lf 121510733439179) (lf 121510733439179)) (lf 68727732019261)) (node (node (lf 11745222791) (lf 6862999529118679597084) (lf 11745222791) (lf 11745222791)) (node (lf 134152566751380) (lf 105015306321970) (lf 134152566751380) (lf 134152566751380)) (node (lf 7986798663) (lf 990893079265837112) (lf 7986798663) (lf 7986798663)) (lf 3244301)) (node (node (lf 48929945346069) (lf 16643981352) (lf 48929945346069) (lf 48929945346069)) (node (lf 68723839311931) (lf 1098989367538212938) (lf 68723839311931) (lf 68723839311931)) (lf 1135039063399416036) (lf 3227973)) (node (node (lf 1564827) (lf 14630469696) (lf 1564827) (lf 1564827)) (node (lf 99740291233317385788735498) (lf 74772696825864) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (lf 16980549861) (lf 3375481))) (node (node (node (lf 9740061023700435124228) (lf 10469212184) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 1466419) (lf 945860934504169484) (lf 1466419) (lf 1466419)) (node (lf 16980353243) (lf 1098969576328626214) (lf 16980353243) (lf 16980353243)) (lf 9445872513900345131228)) (node (node (lf 10805715085) (lf 9297996768450533867548) (lf 10805715085) (lf 10805715085)) (node (lf 135801968320663) (lf 909828286174543928) (lf 135801968320663) (lf 135801968320663)) (node (lf 62129454227497) (lf 5906137148) (lf 62129454227497) (lf 62129454227497)) (lf 3375389)) (node (node (lf 3959644179) (lf 109963242897460) (lf 3959644179) (lf 3959644179)) (node (lf 516151) (lf 1062977062656868447) (lf 516151) (lf 516151)) (lf 1657395039200723052) (lf 3359055)) (node (node (lf 1400995) (lf 981902379933450326) (lf 1400995) (lf 1400995)) (node (lf 13893181585) (lf 801717704049704972) (lf 13893181585) (lf 13893181585)) (lf 16577880247) (lf 107212047581200)))) (node (node (node (node (lf 1138823) (lf 14362632278) (lf 1138823) (lf 1138823)) (node (lf 2751782921) (lf 860264503768612872) (lf 2751782921) (lf 2751782921)) (node (lf 14765670548) (lf 765693304540315668) (lf 14765670548) (lf 14765670548)) (lf 141303956283625)) (node (node (lf 13624254603) (lf 12214255640) (lf 13624254603) (lf 13624254603)) (node (lf 8929043885775664726162) (lf 909808494965243924) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 1990885) (lf 9002839868166017318962) (lf 1990885) (lf 1990885)) (lf 2023615)) (node (node (lf 1220629) (lf 9298239962830412316700) (lf 1220629) (lf 1220629)) (node (lf 31339638497305) (lf 115461539381316) (lf 31339638497305) (lf 31339638497305)) (node (lf 7315742795) (lf 127550328864836) (lf 7315742795) (lf 7315742795)) (lf 3309867)) (node (node (lf 85837127537679366701088780) (lf 12214337590) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 1459221259480481796) (lf 747672309497905160) (lf 1459221259480481796) (lf 1459221259480481796)) (lf 16577896691) (lf 3244381))) (node (node (node (lf 172037) (lf 9150287701274697891856) (lf 172037) (lf 172037)) (node (lf 11745452171) (lf 891787499385962504) (lf 11745452171) (lf 11745452171)) (node (lf 66526426882073) (lf 909808493555843092) (lf 66526426882073) (lf 66526426882073)) (lf 16980599027)) (node (node (lf 9731940485) (lf 16107044888) (lf 9731940485) (lf 9731940485)) (node (lf 64325255864341) (lf 990883183862710310) (lf 64325255864341) (lf 64325255864341)) (node (lf 893029) (lf 101159633649720) (lf 893029) (lf 893029)) (lf 3162371)) (node (node (lf 12147925125) (lf 1135009369000722472) (lf 12147925125) (lf 12147925125)) (node (lf 94905178124558541550600218) (lf 1044943978019749958) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (lf 68727060930667) (lf 3244349)) (node (node (lf 270359) (lf 138550948364346) (lf 270359) (lf 270359)) (node (lf 8486430125394151096454) (lf 8117396129536604045320) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 139104933028083) (lf 3285391))) (node (node (node (lf 11208351879) (lf 963880281084444688) (lf 11208351879) (lf 11208351879)) (node (lf 11142328850567594819598) (lf 747674510333100044) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 138003542139035) (lf 801731997163995174) (lf 138003542139035) (lf 138003542139035)) (lf 68727329366077)) (node (node (lf 1187857) (lf 7896017197248293535772) (lf 1187857) (lf 1187857)) (node (lf 31339772698647) (lf 105015306551346) (lf 31339772698647) (lf 31339772698647)) (node (lf 15638257863) (lf 891813887195267128) (lf 15638257863) (lf 15638257863)) (lf 3440913)) (node (node (lf 31337759285257) (lf 11677466670) (lf 31337759285257) (lf 31337759285257)) (node (lf 35738221977629) (lf 1044950569250971730) (lf 35738221977629) (lf 35738221977629)) (lf 7449731119) (lf 3162439)) (node (node (lf 855771900466610318) (lf 1135020364117164096) (lf 855771900466610318) (lf 855771900466610318)) (node (lf 1053962173196812426) (lf 990866690986934280) (lf 1053962173196812426) (lf 1053962173196812426)) (lf 2023543) (lf 3506553))) (node (node (node (lf 900799099506311300) (lf 100059182333976) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 63225878454323) (lf 990868890211549196) (lf 63225878454323) (lf 63225878454323)) (node (lf 16980353181) (lf 1098969576328691750) (lf 16980353181) (lf 16980353181)) (lf 1139548161054703836)) (node (node (lf 1319057) (lf 1080949679992602652) (lf 1319057) (lf 1319057)) (node (lf 9076653869361651826838) (lf 1044936275599810616) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 13282160193960349040680) (lf 108857557303356) (lf 13282160193960349040680) (lf 13282160193960349040680)) (lf 3522845)) (node (node (lf 10537361547) (lf 1135006070465888308) (lf 10537361547) (lf 10537361547)) (node (lf 1564847) (lf 1099008059235991647) (lf 1564847) (lf 1564847)) (lf 16175194345) (lf 3195219)) (node (node (lf 160535408967720) (lf 136353267253326) (lf 160535408967720) (lf 160535408967720)) (node (lf 1646737) (lf 828739303156154380) (lf 1646737) (lf 1646737)) (lf 2039929) (lf 1597464))))) (node (node (node (node (node (lf 90117) (lf 11678277678) (lf 90117) (lf 90117)) (node (lf 30239724216359) (lf 131956025983066) (lf 30239724216359) (lf 30239724216359)) (node (lf 12470512451469747699730) (lf 945832893065232396) (lf 12470512451469747699730) (lf 12470512451469747699730)) (lf 66528305946681)) (node (node (lf 1006739467) (lf 11677319192) (lf 1006739467) (lf 1006739467)) (node (lf 11289920813158069854226) (lf 1098955282677751820) (lf 11289920813158069854226) (lf 11289920813158069854226)) (node (lf 1810593) (lf 828755794488393770) (lf 1810593) (lf 1810593)) (lf 974959)) (node (node (lf 5570453523) (lf 1117002669220626460) (lf 5570453523) (lf 5570453523)) (node (lf 31339772813337) (lf 108858027065404) (lf 31339772813337) (lf 31339772813337)) (node (lf 136904835899593) (lf 129749620555836) (lf 136904835899593) (lf 136904835899593)) (lf 3178789)) (node (node (lf 14698111115) (lf 113261777895476) (lf 14698111115) (lf 14698111115)) (node (lf 11806492703664705601568) (lf 8559919828922833928200) (lf 11806492703664705601568) (lf 11806492703664705601568)) (lf 1974509) (lf 3490135))) (node (node (node (lf 1335435) (lf 16912769148) (lf 1335435) (lf 1335435)) (node (lf 3825541129) (lf 860280996443275272) (lf 3825541129) (lf 3825541129)) (node (lf 1761367) (lf 8560090972305744085012) (lf 1761367) (lf 1761367)) (lf 9445854497302812360888)) (node (node (lf 13624500363) (lf 1116994970222805016) (lf 13624500363) (lf 13624500363)) (node (lf 31339638579221) (lf 990873288258060308) (lf 31339638579221) (lf 31339638579221)) (node (lf 1892515) (lf 909824986230325298) (lf 1892515) (lf 1892515)) (lf 8658067569)) (node (node (lf 10182728842672787832836) (lf 109963242799144) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 66524816023577) (lf 120952655151172) (lf 66524816023577) (lf 66524816023577)) (node (lf 16040960235) (lf 1044946171204403274) (lf 16040960235) (lf 16040960235)) (lf 3277107)) (node (node (lf 121506572230797) (lf 1080966172667019322) (lf 121506572230797) (lf 121506572230797)) (node (lf 12027664488512300269574) (lf 765686707470549000) (lf 12027664488512300269574) (lf 12027664488512300269574)) (lf 16577880243) (lf 3162467))) (node (node (node (lf 10000375941) (lf 98965710602256) (lf 10000375941) (lf 10000375941)) (node (lf 129204361715851) (lf 105012487979016) (lf 129204361715851) (lf 129204361715851)) (node (lf 1794139) (lf 945837291111743508) (lf 1794139) (lf 1794139)) (lf 16846315707)) (node (node (lf 5301739535) (lf 837755296490520604) (lf 5301739535) (lf 5301739535)) (node (lf 101716973740181) (lf 105014769516586) (lf 101716973740181) (lf 101716973740181)) (node (lf 16443580645) (lf 1044936275599523896) (lf 16443580645) (lf 16443580645)) (lf 3293443)) (node (node (lf 5838675991) (lf 1638440) (lf 5838675991) (lf 5838675991)) (node (lf 855786745484361882) (lf 945866978798223434) (lf 855786745484361882) (lf 855786745484361882)) (lf 1639378441399517284) (lf 3440961)) (node (node (lf 778255) (lf 9298239979323086733370) (lf 778255) (lf 778255)) (node (lf 15638012041) (lf 891787497708158984) (lf 15638012041) (lf 15638012041)) (lf 16443662517) (lf 3506545))) (node (node (node (lf 7305658333200028598407) (lf 131951059927056) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 16040452263) (lf 828739303625916428) (lf 16040452263) (lf 16040452263)) (node (lf 191323345494106) (lf 828753596807315494) (lf 191323345494106) (lf 191323345494106)) (lf 139105067245805)) (node (node (lf 1224996691971784716) (lf 100066027552796) (lf 1224996691971784716) (lf 1224996691971784716)) (node (lf 101717107957927) (lf 1098976173398679602) (lf 101717107957927) (lf 101717107957927)) (node (lf 16577781927) (lf 1098979471933505592) (lf 16577781927) (lf 16577781927)) (lf 3293461)) (node (node (lf 84628054252200188107210772) (lf 100067638165556) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 11658900736126696767540) (lf 127550328922200) (lf 11658900736126696767540) (lf 11658900736126696767540)) (lf 16040714415) (lf 3342663)) (node (node (lf 2214797329) (lf 14631370842) (lf 2214797329) (lf 2214797329)) (node (lf 16040714443) (lf 666609714691473420) (lf 16040714443) (lf 16040714443)) (lf 7986896951) (lf 3391869)))) (node (node (node (node (lf 155659) (lf 1335360) (lf 155659) (lf 155659)) (node (lf 127005875364007) (lf 138554572243056) (lf 127005875364007) (lf 127005875364007)) (node (lf 14430134419) (lf 8560280119092047478796) (lf 14430134419) (lf 14430134419)) (lf 113643749955258445950812216)) (node (node (lf 2885804043) (lf 109963242799128) (lf 2885804043) (lf 2885804043)) (node (lf 133602945179827) (lf 860285395295158292) (lf 133602945179827) (lf 133602945179827)) (node (lf 942181) (lf 909820588183748650) (lf 942181) (lf 942181)) (lf 2105591)) (node (node (lf 14161191059) (lf 119857237147676) (lf 14161191059) (lf 14161191059)) (node (lf 66524816023607) (lf 127556167467068) (lf 66524816023607) (lf 66524816023607)) (node (lf 1080992019110461640) (lf 1062977062656868412) (lf 1080992019110461640) (lf 1080992019110461640)) (lf 3309861)) (node (node (lf 15944730714125) (lf 136351522422836) (lf 15944730714125) (lf 15944730714125)) (node (lf 614467) (lf 666607515668217864) (lf 614467) (lf 614467)) (lf 1990771) (lf 3293529))) (node (node (node (lf 7158066364012550996100) (lf 109960826650640) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 10920940896786378440712) (lf 860288693024784392) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 118211661586583) (lf 828743701202665492) (lf 118211661586583) (lf 118211661586583)) (lf 1153058410180968632)) (node (node (lf 9887580933094851559428) (lf 136347495432216) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 64325524299827) (lf 1062930883168428052) (lf 64325524299827) (lf 64325524299827)) (node (lf 8929278100447367282850) (lf 1062947375842623538) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 8657969217)) (node (node (lf 10182836931263069331460) (lf 100059853537320) (lf 10182836931263069331460) (lf 10182836931263069331460)) (node (lf 136351858475188) (lf 129749620613188) (lf 136351858475188) (lf 136351858475188)) (node (lf 16040943819) (lf 9003056064037875679324) (lf 16040943819) (lf 16040943819)) (lf 3424567)) (node (node (lf 121506572181645) (lf 963880283903017018) (lf 121506572181645) (lf 121506572181645)) (node (lf 118211393167559) (lf 801715505026449416) (lf 118211393167559) (lf 118211393167559)) (lf 2007157) (lf 3178857))) (node (node (node (lf 2617319431) (lf 7896044212248988041232) (lf 2617319431) (lf 2617319431)) (node (lf 1941645) (lf 1044909887320743944) (lf 1941645) (lf 1941645)) (node (lf 50033349713947) (lf 1098959680724041748) (lf 50033349713947) (lf 50033349713947)) (lf 9298289549712696230074)) (node (node (lf 13892722831) (lf 1116978477548240924) (lf 13892722831) (lf 13892722831)) (node (lf 101167217918100) (lf 1098983323848310826) (lf 101167217918100) (lf 101167217918100)) (node (lf 7047274567) (lf 909828284765208632) (lf 7047274567) (lf 7047274567)) (lf 3227913)) (node (node (lf 12282159239) (lf 14362001448) (lf 12282159239) (lf 12282159239)) (node (lf 9224227823600260169882) (lf 1044946171204460618) (lf 9224227823600260169882) (lf 9224227823600260169882)) (lf 16980484331) (lf 3547567)) (node (node (lf 1319055) (lf 138551887888448) (lf 1319055) (lf 1319055)) (node (lf 12175256455500754599946) (lf 1044909887320457224) (lf 12175256455500754599946) (lf 12175256455500754599946)) (lf 16712114405) (lf 3309941))) (node (node (node (lf 13745036271621) (lf 837755296490422296) (lf 13745036271621) (lf 13745036271621)) (node (lf 1974447) (lf 76972189843468) (lf 1974447) (lf 1974447)) (node (lf 1810651) (lf 91264028999718) (lf 1810651) (lf 1810651)) (lf 141304224719069)) (node (node (lf 1187983) (lf 7600896313666168111132) (lf 1187983) (lf 1187983)) (node (lf 135802102669479) (lf 105015709040696) (lf 135802102669479) (lf 135802102669479)) (node (lf 66528037642343) (lf 8707908139066776682552) (lf 66528037642343) (lf 66528037642343)) (lf 3424537)) (node (node (lf 1946378259) (lf 102266661453876) (lf 1946378259) (lf 1946378259)) (node (lf 1564735) (lf 1044956066809110620) (lf 1564735) (lf 1564735)) (lf 70926084186217) (lf 3260747)) (node (node (lf 1319069) (lf 963883583377424462) (lf 1319069) (lf 1319069)) (node (lf 1071970524325265550) (lf 747674508521160716) (lf 1071970524325265550) (lf 1071970524325265550)) (lf 16712130775) (lf 3359103)))) (node (node (node (node (lf 1204357) (lf 1638595) (lf 1204357) (lf 1204357)) (node (lf 1035927981061849222) (lf 105012756471820) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 16443400341) (lf 8560036929110215540756) (lf 16443400341) (lf 16443400341)) (lf 136905775554793)) (node (node (lf 9597722763) (lf 1135006070465789976) (lf 9597722763) (lf 9597722763)) (node (lf 133603213598867) (lf 105013293121556) (lf 133603213598867) (lf 133603213598867)) (node (lf 13060808272824844976194) (lf 828760191998033970) (lf 13060808272824844976194) (lf 13060808272824844976194)) (lf 2056431)) (node (node (lf 14161240211) (lf 9150512887853136592924) (lf 14161240211) (lf 14161240211)) (node (lf 35737953542185) (lf 108858027065412) (lf 35737953542185) (lf 35737953542185)) (node (lf 1925227) (lf 111056580591684) (lf 1925227) (lf 1925227)) (lf 3162411)) (node (node (lf 51129237020685) (lf 102266795671606) (lf 51129237020685) (lf 51129237020685)) (node (lf 1728707) (lf 9002677715489687502856) (lf 1728707) (lf 1728707)) (lf 7986896947) (lf 3473755))) (node (node (node (lf 1409392645) (lf 900805697044971536) (lf 1409392645) (lf 1409392645)) (node (lf 1342130966160039946) (lf 105012487815176) (lf 1342130966160039946) (lf 1342130966160039946)) (node (lf 135254360342678) (lf 9002839851673342902292) (lf 135254360342678) (lf 135254360342678)) (lf 8389615675)) (node (node (lf 1206980094371930116) (lf 136352864600088) (lf 1206980094371930116) (lf 1206980094371930116)) (node (lf 4094107701) (lf 105014501081126) (lf 4094107701) (lf 4094107701)) (node (lf 860261) (lf 1098976173398622258) (lf 860261) (lf 860261)) (lf 17249018097)) (node (node (lf 99516339626117) (lf 102258876825640) (lf 99516339626117) (lf 99516339626117)) (node (lf 1531963) (lf 945864779774967878) (lf 1531963) (lf 1531963)) (lf 15772246187) (lf 3473723)) (node (node (lf 990879889489084556) (lf 119859250413626) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 118211393151111) (lf 7305739390291907379208) (lf 118211393151111) (lf 118211393151111)) (lf 13724918087124272316468) (lf 3244397))) (node (node (node (lf 10134560903) (lf 963849490866372624) (lf 10134560903) (lf 10134560903)) (node (lf 61026049810471) (lf 1098953083654496264) (lf 61026049810471) (lf 61026049810471)) (node (lf 138003542139091) (lf 9003056024455457079316) (lf 138003542139091) (lf 138003542139091)) (lf 70926889558077)) (node (node (lf 13892706439) (lf 810733699129049116) (lf 13892706439) (lf 13892706439)) (node (lf 134152768102548) (lf 105015306387506) (lf 134152768102548) (lf 134152768102548)) (node (lf 6912794663) (lf 1044936275599589432) (lf 6912794663) (lf 6912794663)) (lf 3293453)) (node (node (lf 48929945346057) (lf 16912449576) (lf 48929945346057) (lf 48929945346057)) (node (lf 33539064504349) (lf 115455096979538) (lf 33539064504349) (lf 33539064504349)) (lf 1957999) (lf 3260741)) (node (node (lf 1237135) (lf 16107044928) (lf 1237135) (lf 1237135)) (node (lf 1053962173398212802) (lf 1044909887320522760) (lf 1053962173398212802) (lf 1053962173398212802)) (lf 16980549813) (lf 3424633))) (node (node (node (lf 9740061028098481635332) (lf 1116978477548142616) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 32439284441139) (lf 945832893937762316) (lf 32439284441139) (lf 32439284441139)) (node (lf 14832853149) (lf 945847186716393510) (lf 14832853149) (lf 14832853149)) (lf 1153060609606975724)) (node (node (lf 1187981) (lf 109961632284700) (lf 1187981) (lf 1187981)) (node (lf 7010591510958326464662) (lf 101160975851576) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 66528037642281) (lf 127550328700988) (lf 66528037642281) (lf 66528037642281)) (lf 3391773)) (node (node (lf 6107127827) (lf 12080119860) (lf 6107127827) (lf 6107127827)) (node (lf 516143) (lf 1099005865245966440) (lf 516143) (lf 516143)) (lf 1657395039200723048) (lf 3457359)) (node (node (lf 1466531) (lf 1135043458961997944) (lf 1466531) (lf 1466531)) (node (lf 1974479) (lf 9002812825677532119052) (lf 1974479) (lf 1974479)) (lf 16577781975) (lf 10939924496)))) (node (node (node (node (lf 1204359) (lf 14631067738) (lf 1204359) (lf 1204359)) (node (lf 7046766631) (lf 630578720997998600) (lf 7046766631) (lf 7046766631)) (node (lf 134155184259220) (lf 9002776801278559600660) (lf 134155184259220) (lf 134155184259220)) (lf 141303956283577)) (node (node (lf 11476787339) (lf 1116992771199516696) (lf 11476787339) (lf 11476787339)) (node (lf 8929061900174174208146) (lf 945860935041040404) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 1876163) (lf 97861098766386) (lf 1876163) (lf 1876163)) (lf 1958079)) (node (node (lf 15944596496403) (lf 9298275991627431346204) (lf 15944596496403) (lf 15944596496403)) (node (lf 66524279119913) (lf 115455096930372) (lf 66524279119913) (lf 66524279119913)) (node (lf 7315742763) (lf 129749620555844) (lf 7315742763) (lf 7315742763)) (lf 3359023)) (node (node (lf 85837127663781805736280084) (lf 1116992771199598646) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 1459221259480481796) (lf 747672310840082440) (lf 1459221259480481796) (lf 1459221259480481796)) (lf 16846332147) (lf 3277149))) (node (node (node (lf 4630683653) (lf 9664004112) (lf 4630683653) (lf 4630683653)) (node (lf 15772016811) (lf 909832137216704520) (lf 15772016811) (lf 15772016811)) (node (lf 189124053770326) (lf 81369766526996) (lf 189124053770326) (lf 189124053770326)) (lf 16980599019)) (node (node (lf 10537279629) (lf 16643981336) (lf 10537279629) (lf 10537279629)) (node (lf 4094074901) (lf 1044926379995160614) (lf 4094074901) (lf 4094074901)) (node (lf 7852564549) (lf 891813885987225656) (lf 7852564549) (lf 7852564549)) (lf 3187075)) (node (node (lf 810733704834072708) (lf 13422297128) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 102816351084699) (lf 1044943972181205062) (lf 102816351084699) (lf 102816351084699)) (lf 68727060930661) (lf 3277117)) (node (node (lf 270351) (lf 9150512904345811009594) (lf 270351) (lf 270351)) (node (lf 8486466154191170060422) (lf 8560117987306438590472) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 16712114419) (lf 3375473))) (node (node (node (lf 13355835527) (lf 1117002668415320080) (lf 13355835527) (lf 13355835527)) (node (lf 11745452199) (lf 765688908842614796) (lf 11745452199) (lf 11745452199)) (node (lf 1126020867820241050) (lf 801731997700866086) (lf 1126020867820241050) (lf 1126020867820241050)) (lf 68727329235005)) (node (node (lf 9346855575561) (lf 8043591149838238384156) (lf 9346855575561) (lf 9346855575561)) (node (lf 65424767508519) (lf 1044940128856637490) (lf 65424767508519) (lf 65424767508519)) (node (lf 15638257831) (lf 909828285704781880) (lf 15638257831) (lf 15638257831)) (lf 3457297)) (node (node (lf 48929945329673) (lf 13423198254) (lf 48929945329673) (lf 48929945329673)) (node (lf 68723839311925) (lf 1062964968028889170) (lf 68723839311925) (lf 68723839311925)) (lf 16175194347) (lf 3211591)) (node (node (lf 1318945) (lf 1135039055815114816) (lf 1318945) (lf 1318945)) (node (lf 1695823) (lf 1044909887320686600) (lf 1695823) (lf 1695823)) (lf 8121147507) (lf 3539321))) (node (node (node (lf 109960357789828) (lf 4295295000) (lf 109960357789828) (lf 109960357789828)) (node (lf 63225610002451) (lf 1044940126306500620) (lf 63225610002451) (lf 63225610002451)) (node (lf 778331) (lf 891803991590617126) (lf 778331) (lf 778331)) (lf 1153060609204256988)) (node (node (lf 1204243) (lf 1116978477548437532) (lf 1204243) (lf 1204243)) (node (lf 9076653868811560468630) (lf 1098983324787834936) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 13282196222757368004648) (lf 1044943972181000252) (lf 13282196222757368004648) (lf 13282196222757368004648)) (lf 3359007)) (node (node (lf 12550643867) (lf 13423247412) (lf 12550643867) (lf 12550643867)) (node (lf 70922862567481) (lf 6124949611188743929864) (lf 70922862567481) (lf 70922862567481)) (lf 1974511) (lf 3277139)) (node (node (lf 160535408869380) (lf 138552290541646) (lf 160535408869380) (lf 160535408869380)) (node (lf 131955221397648) (lf 8117396131735627300876) (lf 131955221397648) (lf 131955221397648)) (lf 66528440393833) (lf 10940022812))))) (node (node (node (node (node (lf 155653) (lf 12080144436) (lf 155653) (lf 155653)) (node (lf 30239724199943) (lf 136354072559706) (lf 30239724199943) (lf 30239724199943)) (node (lf 12470512453668770955282) (lf 76971720081420) (lf 12470512453668770955282) (lf 12470512453668770955282)) (lf 70926621024345)) (node (node (lf 1812045835) (lf 819754091852234776) (lf 1812045835) (lf 1812045835)) (node (lf 11289920815357093109778) (lf 860278798225293332) (lf 11289920815357093109778) (lf 11289920815357093109778)) (node (lf 17181671584) (lf 828755795830571050) (lf 17181671584) (lf 17181671584)) (lf 909407)) (node (node (lf 10134659219) (lf 1135017067730141212) (lf 10134659219) (lf 10134659219)) (node (lf 66524279136309) (lf 12818513980) (lf 66524279136309) (lf 66524279136309)) (node (lf 136905372803273) (lf 134148203937852) (lf 136905372803273) (lf 136905372803273)) (lf 3195173)) (node (node (lf 14698373275) (lf 117659824472116) (lf 14698373275) (lf 14698373275)) (node (lf 11806492703664705568800) (lf 6124985639985762959368) (lf 11806492703664705568800) (lf 11806492703664705568800)) (lf 17248952553) (lf 3178841))) (node (node (node (lf 1597579) (lf 702640708586242064) (lf 1597579) (lf 1597579)) (node (lf 7046897705) (lf 860285394489851912) (lf 7046897705) (lf 7046897705)) (node (lf 48934106587207) (lf 9002812830075578630164) (lf 48934106587207) (lf 48934106587207)) (lf 1153058410315284664)) (node (node (lf 7453250302387237781643) (lf 1135009369000722456) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 64325255864371) (lf 1044940126843371540) (lf 64325255864371) (lf 64325255864371)) (node (lf 1990891) (lf 945853783786160178) (lf 1990891) (lf 1990891)) (lf 8658067521)) (node (node (lf 10182836931263069331474) (lf 12080021544) (lf 10182836931263069331474) (lf 10182836931263069331474)) (node (lf 66524279021593) (lf 127556167467076) (lf 66524279021593) (lf 66524279021593)) (node (lf 16846266603) (lf 1044956066809086040) (lf 16846266603) (lf 16846266603)) (lf 3309875)) (node (node (lf 88521223348365) (lf 1116994970222854202) (lf 88521223348365) (lf 88521223348365)) (node (lf 12027736546106338197510) (lf 765686708007419912) (lf 12027736546106338197510) (lf 12027736546106338197510)) (lf 16846315731) (lf 3195235))) (node (node (node (lf 81373256810629) (lf 837748699823554576) (lf 81373256810629) (lf 81373256810629)) (node (lf 8633913991695749628042) (lf 74773166751752) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 67626206978123) (lf 81369766592532) (lf 67626206978123) (lf 67626206978123)) (lf 16846250203)) (node (node (lf 5301985295) (lf 85766202261532) (lf 5301985295) (lf 5301985295)) (node (lf 134702591025331) (lf 93464864260138) (lf 134702591025331) (lf 134702591025331)) (node (lf 16443613413) (lf 1062950674377441336) (lf 16443613413) (lf 16443613413)) (lf 3318163)) (node (node (lf 5838921751) (lf 113263120072744) (lf 5838921751) (lf 5838921751)) (node (lf 1126004372998078634) (lf 111057050468426) (lf 1126004372998078634) (lf 1126004372998078634)) (lf 1639378441600868452) (lf 3473729)) (node (node (lf 86441664369572614215221262) (lf 9298276008120105762874) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 127556839325832) (lf 909801896486076424) (lf 127556839325832) (lf 127556839325832)) (lf 139104933028069) (lf 3539313))) (node (node (node (lf 1122313) (lf 136349106503696) (lf 1122313) (lf 1122313)) (node (lf 96218744414351) (lf 105012756185100) (lf 96218744414351) (lf 96218744414351)) (node (lf 191321265094684) (lf 8117396146029278461990) (lf 191321265094684) (lf 191321265094684)) (lf 139105067245789)) (node (node (lf 1224996691971784712) (lf 837755296893321244) (lf 1224996691971784712) (lf 1224996691971784712)) (node (lf 101717107957911) (lf 101159298105400) (lf 101717107957911) (lf 101717107957911)) (node (lf 15503777959) (lf 8560280143281303289912) (lf 15503777959) (lf 15503777959)) (lf 3326229)) (node (node (lf 84628054252196339615170568) (lf 9150404814656219037748) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 11658900736126696767516) (lf 129749620613208) (lf 11658900736126696767516) (lf 11658900736126696767516)) (lf 8855513644349823500462) (lf 3162443)) (node (node (lf 4362346521) (lf 16107765872) (lf 4362346521) (lf 4362346521)) (node (lf 13893197967) (lf 666609715228344332) (lf 13893197967) (lf 13893197967)) (lf 7986667575) (lf 3416479)))) (node (node (node (node (lf 9518817189505810874372) (lf 548928) (lf 9518817189505810874372) (lf 9518817189505810874372)) (node (lf 819750800901554310) (lf 138555109113976) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 8929206034056095482002) (lf 6789149498030877360148) (lf 8929206034056095482002) (lf 8929206034056095482002)) (lf 113643491687329514818043960)) (node (node (lf 5033287691) (lf 12080021528) (lf 5033287691) (lf 5033287691)) (node (lf 102816485367955) (lf 801722103908155412) (lf 102816485367955) (lf 102816485367955)) (node (lf 876647) (lf 1044928579018129450) (lf 876647) (lf 876647)) (lf 2105583)) (node (node (lf 12013723795) (lf 131951865233436) (lf 12013723795) (lf 12013723795)) (node (lf 31339772715033) (lf 129749620613180) (lf 31339772715033) (lf 31339772715033)) (node (lf 1117020816129425608) (lf 1099005860212703292) (lf 1117020816129425608) (lf 1117020816129425608)) (lf 3326245)) (node (node (lf 18143888187405) (lf 138550545711156) (lf 18143888187405) (lf 18143888187405)) (node (lf 680003) (lf 666607516205088776) (lf 680003) (lf 680003)) (lf 8255348851) (lf 3342681))) (node (node (node (lf 872488965) (lf 9663873040) (lf 872488965) (lf 872488965)) (node (lf 1400875) (lf 828737104602660872) (lf 1400875) (lf 1400875)) (node (lf 135804116066455) (lf 8117396136133673811988) (lf 135804116066455) (lf 135804116066455)) (lf 2056315)) (node (node (lf 1206973497100812292) (lf 138546787123224) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 3557187605) (lf 1098983322371915796) (lf 3557187605) (lf 3557187605)) (node (lf 1876069) (lf 1098976173398458418) (lf 1876069) (lf 1876069)) (lf 17249050873)) (node (node (lf 99516339626131) (lf 109963377033256) (lf 99516339626131) (lf 99516339626131)) (node (lf 136351858475188) (lf 134153237332036) (lf 136351858475188) (lf 136351858475188)) (lf 16040943787) (lf 3359035)) (node (node (lf 720662262378037388) (lf 1135017069743407162) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 127008023060679) (lf 9002812823478508863496) (lf 127008023060679) (lf 127008023060679)) (lf 68727597867123) (lf 3211625))) (node (node (node (lf 4764803079) (lf 9150422809263519252496) (lf 4764803079) (lf 4764803079)) (node (lf 15839084684) (lf 1062954524547579912) (lf 15839084684) (lf 15839084684)) (node (lf 104576584825608357357961242) (lf 9002902902068126203924) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 2072701)) (node (node (lf 11745222795) (lf 1134992876326158364) (lf 11745222795) (lf 11745222795)) (node (lf 134152768102578) (lf 1098971775352168490) (lf 134152768102578) (lf 134152768102578)) (node (lf 7047274535) (lf 945857082321043512) (lf 7047274535) (lf 7047274535)) (lf 3293449)) (node (node (lf 14429642887) (lf 14630469672) (lf 14429642887) (lf 14429642887)) (node (lf 35738222026805) (lf 1062960569982378058) (lf 35738222026805) (lf 35738222026805)) (lf 16980517101) (lf 3178821)) (node (node (lf 1269911) (lf 13825065024) (lf 1269911) (lf 1269911)) (node (lf 12175328513094792527882) (lf 1062924286098374664) (lf 12175328513094792527882) (lf 12175328513094792527882)) (lf 136905641205941) (lf 3342709))) (node (node (node (lf 22541666230281) (lf 85766202163224) (lf 22541666230281) (lf 22541666230281)) (node (lf 1974417) (lf 891789698409218060) (lf 1974417) (lf 1974417)) (node (lf 16980353243) (lf 91265371176998) (lf 16980353243) (lf 16980353243)) (lf 141304224653533)) (node (node (lf 9731940489) (lf 8855274910680699322396) (lf 9731940489) (lf 9731940489)) (node (lf 100617327796375) (lf 101161445654584) (lf 100617327796375) (lf 100617327796375)) (node (lf 62129454243881) (lf 9003056044246666379320) (lf 62129454243881) (lf 62129454243881)) (lf 3473689)) (node (node (lf 3959660571) (lf 8855274923874838855732) (lf 3959660571) (lf 3959660571)) (node (lf 532543) (lf 1062970465587028060) (lf 532543) (lf 532543)) (lf 13577380161132323242088) (lf 3293515)) (node (node (lf 1319057) (lf 981897981886939214) (lf 1319057) (lf 1319057)) (node (lf 1695945) (lf 8560036924712169029644) (lf 1695945) (lf 1695945)) (lf 16712130743) (lf 3383707)))) (node (node (node (node (lf 1335429) (lf 13825761358) (lf 1335429) (lf 1335429)) (node (lf 8486322024707295297670) (lf 12818571332) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 16443482261) (lf 9002758786880050085908) (lf 16443482261) (lf 16443482261)) (lf 136905775554745)) (node (node (lf 10403029131) (lf 100059853537304) (lf 10403029131) (lf 10403029131)) (node (lf 6863008549520194945170) (lf 81370236354580) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 1892581) (lf 828760192534904882) (lf 1892581) (lf 1892581)) (lf 2056383)) (node (node (lf 14161436819) (lf 9298086840443081441308) (lf 14161436819) (lf 14161436819)) (node (lf 35737953542169) (lf 111063492804676) (lf 35737953542169) (lf 35737953542169)) (node (lf 7449976939) (lf 115454627168324) (lf 7449976939) (lf 7449976939)) (lf 3244331)) (node (node (lf 51131384569877) (lf 9297996782744185028662) (lf 51131384569877) (lf 51131384569877)) (node (lf 178127595151426) (lf 6789149491433807593480) (lf 178127595151426) (lf 178127595151426)) (lf 8255332403) (lf 3490139))) (node (node (node (lf 106501) (lf 85771570872336) (lf 106501) (lf 106501)) (node (lf 1342130966965346314) (lf 74773166587912) (lf 1342130966965346314) (lf 1342130966965346314)) (node (lf 135254360244374) (lf 81368424349716) (lf 135254360244374) (lf 135254360244374)) (lf 8255332411)) (node (node (lf 9731940491) (lf 13825064984) (lf 9731940491) (lf 9731940491)) (node (lf 3825639445) (lf 91265841004582) (lf 3825639445) (lf 3825639445)) (node (lf 7852630117) (lf 9003056040948131495986) (lf 7852630117) (lf 7852630117)) (lf 2105593)) (node (node (lf 10537312389) (lf 12482723880) (lf 10537312389) (lf 10537312389)) (node (lf 33539064487979) (lf 108858027212870) (lf 33539064487979) (lf 33539064487979)) (lf 9224444023324234301610) (lf 3506491)) (node (node (lf 990878240020267148) (lf 131953878499386) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 8486466157489772093634) (lf 7748461248061741924360) (lf 8486466157489772093634) (lf 8486466157489772093634)) (lf 13724936101522781798452) (lf 3309933))) (node (node (node (lf 11208302727) (lf 1134986279256588304) (lf 11208302727) (lf 11208302727)) (node (lf 11142112669538808283150) (lf 860268902083624972) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 138003542139083) (lf 9003074038853966594068) (lf 138003542139083) (lf 138003542139083)) (lf 70926889492573)) (node (node (lf 13892968591) (lf 900818891990007836) (lf 13892968591) (lf 13892968591)) (node (lf 1499191) (lf 97862910771250) (lf 1499191) (lf 1499191)) (node (lf 16040927463) (lf 1062950674377506872) (lf 16040927463) (lf 16040927463)) (lf 3326221)) (node (node (lf 31338296188949) (lf 1135043453861691432) (lf 31338296188949) (lf 31338296188949)) (node (lf 68723570860085) (lf 990907373118521426) (lf 68723570860085) (lf 68723570860085)) (lf 7584211023) (lf 3293509)) (node (node (lf 1564823) (lf 16643981376) (lf 1564823) (lf 1564823)) (node (lf 981897982089117834) (lf 1062924286098440200) (lf 981897982089117834) (lf 981897982089117834)) (lf 16443547829) (lf 3449251))) (node (node (node (lf 79174032212100) (lf 1134992876326060056) (lf 79174032212100) (lf 79174032212100)) (node (lf 63225610018867) (lf 105012756414476) (lf 63225610018867) (lf 63225610018867)) (node (lf 2072797) (lf 1044926379994939430) (lf 2072797) (lf 2072797)) (lf 1153060609606975708)) (node (node (lf 10805715081) (lf 10469507100) (lf 10805715081) (lf 10805715081)) (node (lf 9076653869361651925158) (lf 105015709204536) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 13282196226605860044900) (lf 129749620391996) (lf 13282196226605860044900) (lf 13282196226605860044900)) (lf 3473693)) (node (node (lf 6107389979) (lf 1080962874132135988) (lf 6107389979) (lf 6107389979)) (node (lf 1564859) (lf 1099005860212703327) (lf 1564859) (lf 1564859)) (lf 1657395039200706664) (lf 3490127)) (node (node (lf 6778429481) (lf 117661569302606) (lf 6778429481) (lf 6778429481)) (node (lf 1695889) (lf 828739301277106188) (lf 1695889) (lf 1695889)) (lf 16577781943) (lf 927848735286345744)))) (node (node (node (node (lf 1335431) (lf 16107462768) (lf 1335431) (lf 1335431)) (node (lf 31338833174537) (lf 860268901815189512) (lf 31338833174537) (lf 31338833174537)) (node (lf 16376283284) (lf 6789203541226405904404) (lf 16376283284) (lf 16376283284)) (lf 136905641238713)) (node (node (lf 13624270987) (lf 102258876825624) (lf 13624270987) (lf 13624270987)) (node (lf 8929061901273685835922) (lf 945837291984273428) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 1876131) (lf 1044932977064640562) (lf 1876131) (lf 1876131)) (lf 1153058960071049406)) (node (node (lf 29139004465171) (lf 819754091852234792) (lf 29139004465171) (lf 29139004465171)) (node (lf 66524279119897) (lf 5906137151) (lf 66524279119897) (lf 66524279119897)) (node (lf 7449960491) (lf 1062977062656868420) (lf 7449960491) (lf 7449960491)) (lf 3506479)) (node (node (lf 85837127663781805736280076) (lf 109963645550650) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 1459221259480481796) (lf 8560036922513145774088) (lf 1459221259480481796) (lf 1459221259480481796)) (lf 16443662547) (lf 3342685))) (node (node (node (lf 565253) (lf 1116971880478474256) (lf 565253) (lf 565253)) (node (lf 12550758539) (lf 909801897895477256) (lf 12550758539) (lf 12550758539)) (node (lf 189121973370904) (lf 1044916484390223892) (lf 189121973370904) (lf 189121973370904)) (lf 16980599003)) (node (node (lf 10537246853) (lf 16912449560) (lf 10537246853) (lf 10537246853)) (node (lf 7852236853) (lf 1098983323579875366) (lf 7852236853) (lf 7852236853)) (node (lf 958565) (lf 945857082320977976) (lf 958565) (lf 958565)) (lf 3195139)) (node (node (lf 1237015) (lf 524328) (lf 1237015) (lf 1237015)) (node (lf 138001260109995) (lf 1062958376529264710) (lf 138001260109995) (lf 138001260109995)) (lf 13429788193594314408036) (lf 3350935)) (node (node (lf 778273) (lf 9298086856935755857978) (lf 778273) (lf 778273)) (node (lf 8486466157489704943750) (lf 8707691939896383438856) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 136905641320629) (lf 3441009))) (node (node (node (lf 11208417415) (lf 1135017066924834832) (lf 11208417415) (lf 11208417415)) (node (lf 11745452175) (lf 860285394758287372) (lf 11745452175) (lf 11745452175)) (node (lf 1126020867820175514) (lf 9002812839971183280166) (lf 1126020867820175514) (lf 1126020867820175514)) (lf 68726792364093)) (node (node (lf 18143082815497) (lf 8855247889082935050268) (lf 18143082815497) (lf 18143082815497)) (node (lf 65424633258023) (lf 1044932977064927282) (lf 65424633258023) (lf 65424633258023)) (node (lf 16040911047) (lf 990893079266000952) (lf 16040911047) (lf 16040911047)) (lf 3490065)) (node (node (lf 48932092846101) (lf 927851486078681134) (lf 48932092846101) (lf 48932092846101)) (node (lf 68723839311901) (lf 1098993770618060882) (lf 68723839311901) (lf 68723839311901)) (lf 16175194343) (lf 3227975)) (node (node (lf 2214830105) (lf 1135043453861691456) (lf 2214830105) (lf 2214830105)) (node (lf 12322920488879339945998) (lf 1062924286098604040) (lf 12322920488879339945998) (lf 12322920488879339945998)) (lf 8121147479) (lf 3187075))) (node (node (node (lf 109960827576454) (lf 13422100504) (lf 109960827576454) (lf 109960827576454)) (node (lf 63225878437907) (lf 1044912086343999500) (lf 63225878437907) (lf 63225878437907)) (node (lf 778327) (lf 1044926379995103270) (lf 778327) (lf 778327)) (lf 1056887)) (node (node (lf 3422724115) (lf 1134992876326354972) (lf 3422724115) (lf 3422724115)) (node (lf 1515577) (lf 1098979471933562936) (lf 1515577) (lf 1515577)) (node (lf 136905372803303) (lf 1044946171204288572) (lf 136905372803303) (lf 136905372803303)) (lf 3473695)) (node (node (lf 14698127515) (lf 963880283500363828) (lf 14698127515) (lf 14698127515)) (node (lf 11806208975238779568160) (lf 6789032397843495747592) (lf 11806208975238779568160) (lf 11806208975238779568160)) (lf 16175177961) (lf 3293523)) (node (node (lf 1315106070263562244) (lf 119861129461846) (lf 1315106070263562244) (lf 1315106070263562244)) (node (lf 1728595) (lf 8560117989505461846028) (lf 1728595) (lf 1728595)) (lf 66528440295513) (lf 1335336))))) (node (node (node (node (node (lf 90119) (lf 12215148598) (lf 90119) (lf 90119)) (node (lf 10847144912192706764806) (lf 138553095848026) (lf 10847144912192706764806) (lf 10847144912192706764806)) (node (lf 14698602707) (lf 1044912086343778316) (lf 14698602707) (lf 14698602707)) (lf 66527500640313)) (node (node (lf 2885787659) (lf 837768490630152216) (lf 2885787659) (lf 2885787659)) (node (lf 102816619602099) (lf 747678908379611156) (lf 102816619602099) (lf 102816619602099)) (node (lf 843877) (lf 8560118005998136262698) (lf 843877) (lf 843877)) (lf 115457138689183988937637950)) (node (node (lf 10403094675) (lf 113260167282716) (lf 10403094675) (lf 10403094675)) (node (lf 35737953558569) (lf 120952655151164) (lf 35737953558569) (lf 35737953558569)) (node (lf 9150666052579048063176) (lf 1044956066809086012) (lf 9150666052579048063176) (lf 9150666052579048063176)) (lf 3227941)) (node (node (lf 8043618171440365453450) (lf 119858847760436) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 565315) (lf 6567707497755597504520) (lf 565315) (lf 565315)) (lf 1974505) (lf 3211609))) (node (node (node (lf 1335443) (lf 837748699420622864) (lf 1335443) (lf 1335443)) (node (lf 7046766601) (lf 801715506838388744) (lf 7046766601) (lf 7046766601)) (node (lf 65426915254343) (lf 828743699323617300) (lf 65426915254343) (lf 65426915254343)) (lf 1121531563521933496)) (node (node (lf 1155085) (lf 13422297112) (lf 1155085) (lf 1155085)) (node (lf 4094074931) (lf 1044916484390510612) (lf 4094074931) (lf 4094074931)) (node (lf 1925283) (lf 97862441009202) (lf 1925283) (lf 1925283)) (lf 8658034801)) (node (node (lf 10182836929063844724740) (lf 1135006070465789992) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 136901614297269) (lf 127550328922180) (lf 136901614297269) (lf 136901614297269)) (node (lf 15906726091) (lf 1098999263142838360) (lf 15906726091) (lf 15906726091)) (lf 3326259)) (node (node (lf 121506840682645) (lf 1135009369000771642) (lf 121506840682645) (lf 121506840682645)) (node (lf 12027736550504384708614) (lf 6789203534629336137736) (lf 12027736550504384708614) (lf 12027736550504384708614)) (lf 16846315699) (lf 3309923))) (node (node (node (lf 1105927) (lf 900822189719633936) (lf 1105927) (lf 1105927)) (node (lf 1400973) (lf 990866691188293640) (lf 1400973) (lf 1400973)) (node (lf 51133398212635) (lf 1044916484390289428) (lf 51133398212635) (lf 51133398212635)) (lf 16846250171)) (node (node (lf 9731956875) (lf 109961632088092) (lf 9731956875) (lf 9731956875)) (node (lf 134702322573461) (lf 891817740988891178) (lf 134702322573461) (lf 134702322573461)) (node (lf 134156258181349) (lf 1098979471933276216) (lf 134156258181349) (lf 134156258181349)) (lf 3178761)) (node (node (lf 12282159251) (lf 136352864600104) (lf 12282159251) (lf 12282159251)) (node (lf 1126004372998078618) (lf 990902975072010314) (lf 1126004372998078618) (lf 1126004372998078618)) (lf 139104396091627) (lf 3506497)) (node (node (lf 1319067) (lf 1638464) (lf 1319067) (lf 1319067)) (node (lf 1663051) (lf 945830694041911304) (lf 1663051) (lf 1663051)) (lf 16980582645) (lf 3178869))) (node (node (node (lf 13745036271623) (lf 138548129792016) (lf 13745036271623) (lf 13745036271623)) (node (lf 8781505959233624260750) (lf 76972189777932) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1567320846287716380) (lf 8560118003799113007142) (lf 1567320846287716380) (lf 1567320846287716380)) (lf 139105067180253)) (node (node (lf 1224996691971768328) (lf 900822190524940316) (lf 1224996691971768328) (lf 1224996691971768328)) (node (lf 135802102669491) (lf 105015708975160) (lf 135802102669491) (lf 135802102669491)) (node (lf 9076870068535266164902) (lf 8707854095871248138296) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3375385)) (node (node (lf 84628054252200188107210760) (lf 837768491032854580) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 11658900734477227950108) (lf 134153237332056) (lf 11658900734477227950108) (lf 11658900734477227950108)) (lf 1974385) (lf 3195211)) (node (node (lf 4362346513) (lf 16644636792) (lf 4362346513) (lf 4362346513)) (node (lf 16040714439) (lf 9002677717688710758412) (lf 16040714439) (lf 16040714439)) (lf 16712130803) (lf 3506557)))) (node (node (node (node (lf 1106053) (lf 1597504) (lf 1106053) (lf 1106053)) (node (lf 1035927981531652258) (lf 8043744299713359953998) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 16443482323) (lf 747678906030800916) (lf 16443482323) (lf 16443482323)) (lf 113643749955258445145505848)) (node (node (lf 2885902347) (lf 1080962874132037656) (lf 2885902347) (lf 2885902347)) (node (lf 133603213615283) (lf 828743701672427540) (lf 133603213615283) (lf 133603213615283)) (node (lf 942183) (lf 93464394498090) (lf 942183) (lf 942183)) (lf 2105535)) (node (node (lf 14161207443) (lf 136349911810076) (lf 14161207443) (lf 14161207443)) (node (lf 66524279136297) (lf 134148203995196) (lf 66524279136297) (lf 66524279136297)) (node (lf 1117024664621465800) (lf 945864778902454340) (lf 1117024664621465800) (lf 1117024664621465800)) (lf 3162407)) (node (node (lf 33537319477261) (lf 837769590544482358) (lf 33537319477261) (lf 33537319477261)) (node (lf 1630403) (lf 8559955857719852957704) (lf 1630403) (lf 1630403)) (lf 7852679251) (lf 3359067))) (node (node (node (lf 73733) (lf 6862891436130552741904) (lf 73733) (lf 73733)) (node (lf 1342104577880973322) (lf 105012487749640) (lf 1342104577880973322) (lf 1342104577880973322)) (node (lf 135254360342726) (lf 8560117993903508357140) (lf 135254360342726) (lf 135254360342726)) (lf 8389615731)) (node (node (lf 1206980094371930122) (lf 1638424) (lf 1206980094371930122) (lf 1206980094371930122)) (node (lf 7852171315) (lf 860285396503117862) (lf 7852171315) (lf 7852171315)) (node (lf 7315726437) (lf 9002902918560800620594) (lf 7315726437) (lf 7315726437)) (lf 17249050865)) (node (node (lf 10537312403) (lf 12214255656) (lf 10537312403) (lf 10537312403)) (node (lf 16644513974) (lf 134148203995204) (lf 16644513974) (lf 16644513974)) (lf 16846250187) (lf 3391803)) (node (node (lf 8117288054694580748428) (lf 113262180548666) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 118210990497927) (lf 828737102253850632) (lf 118210990497927) (lf 118210990497927)) (lf 68727597867061) (lf 3309929))) (node (node (node (lf 4765048839) (lf 109960826978320) (lf 4765048839) (lf 4765048839)) (node (lf 1433647) (lf 1062924286098661384) (lf 1433647) (lf 1433647)) (node (lf 104576584825608357357895706) (lf 1062930883168370708) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 68727732084845)) (node (node (lf 13892706443) (lf 95667980976156) (lf 13892706443) (lf 13892706443)) (node (lf 1098979476296319124) (lf 860288695843356722) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 7449927751) (lf 101160975892536) (lf 7449927751) (lf 7449927751)) (lf 3178765)) (node (node (lf 14429905047) (lf 16107044904) (lf 14429905047) (lf 14429905047)) (node (lf 35738222026781) (lf 1098989372571549770) (lf 35738222026781) (lf 35738222026781)) (lf 16980484325) (lf 3195205)) (node (node (lf 1269903) (lf 14362001472) (lf 1269903) (lf 1269903)) (node (lf 12175328519691862294538) (lf 1098953083654209544) (lf 12175328519691862294538) (lf 12175328519691862294538)) (lf 16712114357) (lf 3252619))) (node (node (node (lf 79790579942186610048679940) (lf 109961631989784) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 16107552912) (lf 909804096918732812) (lf 16107552912) (lf 16107552912)) (node (lf 14832853149) (lf 1044926379994873894) (lf 14832853149) (lf 14832853149)) (lf 139104664527069)) (node (node (lf 9731940489) (lf 9150422815860589019164) (lf 9731940489) (lf 9731940489)) (node (lf 135801968418983) (lf 891813887665029176) (lf 135801968418983) (lf 135801968418983)) (node (lf 66528037642341) (lf 9003074058645175894072) (lf 66528037642341) (lf 66528037642341)) (lf 3490073)) (node (node (lf 6107144219) (lf 9297996781644673400884) (lf 6107144219) (lf 6107144219)) (node (lf 516155) (lf 1062977068226936936) (lf 516155) (lf 516155)) (lf 1657386792662171752) (lf 3342667)) (node (node (lf 1368227) (lf 1117005970708299854) (lf 1368227) (lf 1368227)) (node (lf 16174932169) (lf 765688907030675468) (lf 16174932169) (lf 16174932169)) (lf 16577880279) (lf 3506559)))) (node (node (node (node (lf 1597573) (lf 13826023502) (lf 1597573) (lf 1597573)) (node (lf 3825541159) (lf 127556167467103) (lf 3825541159) (lf 3825541159)) (node (lf 16376365266) (lf 6789167512429386874900) (lf 16376365266) (lf 16376365266)) (lf 136905775456441)) (node (node (lf 11476770955) (lf 109963377033240) (lf 11476770955) (lf 11476770955)) (node (lf 8929061901273753084066) (lf 891794096455729172) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 1925349) (lf 8560118010396182773810) (lf 1925349) (lf 1925349)) (lf 2023663)) (node (node (lf 7748434236364146507923) (lf 9150666010240467468316) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 66524816023605) (lf 111057050353732) (lf 66524816023605) (lf 66524816023605)) (node (lf 8255283307) (lf 1062964968028782660) (lf 8255283307) (lf 8255283307)) (lf 3260715)) (node (node (lf 51131384569869) (lf 109963377115190) (lf 51131384569869) (lf 51131384569869)) (node (lf 178125514752004) (lf 747672308961034248) (lf 178125514752004) (lf 178125514752004)) (lf 7718199347) (lf 3178845))) (node (node (node (lf 4630618117) (lf 7895909104260166680592) (lf 4630618117) (lf 4630618117)) (node (lf 12550791339) (lf 891817738707189768) (lf 12550791339) (lf 12550791339)) (node (lf 1108003719927611542) (lf 891794094777925652) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 8255135803)) (node (node (lf 10537246859) (lf 14630469656) (lf 10537246859) (lf 10537246859)) (node (lf 7852204085) (lf 945860936248999974) (lf 7852204085) (lf 7852204085)) (node (lf 7315693637) (lf 9003074055346641010738) (lf 7315693637) (lf 7315693637)) (lf 2105585)) (node (node (lf 12147990677) (lf 1080966172666970152) (lf 12147990677) (lf 12147990677)) (node (lf 94905178124558541550665754) (lf 990900776048754758) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (lf 1941613) (lf 3178813)) (node (node (lf 990879889489035404) (lf 136351925076026) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 7896134315035445444742) (lf 828737104132898824) (lf 7896134315035445444742) (lf 7896134315035445444742)) (lf 13724936103172250566708) (lf 3342701))) (node (node (node (lf 13355786375) (lf 13422952464) (lf 13355786375) (lf 13355786375)) (node (lf 11142328850567594852366) (lf 666609717040283660) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 121510733373595) (lf 765703200681836582) (lf 121510733373595) (lf 121510733373595)) (lf 68727329366109)) (node (node (lf 7600842263877932630150) (lf 98966515908636) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 31339772796967) (lf 891817741525762098) (lf 31339772796967) (lf 31339772796967)) (node (lf 16577798375) (lf 1098979471933341752) (lf 16577798375) (lf 16577798375)) (lf 3375377)) (node (node (lf 48930482233365) (lf 102266258800686) (lf 48930482233365) (lf 48930482233365)) (node (lf 68723570860061) (lf 1044950575089516626) (lf 68723570860061) (lf 68723570860061)) (lf 7584210991) (lf 3342661)) (node (node (lf 1564815) (lf 16912449600) (lf 1564815) (lf 1564815)) (node (lf 1053955576127045770) (lf 1098953083654275080) (lf 1053955576127045770) (lf 1053955576127045770)) (lf 9298276040563618513076) (lf 3473785))) (node (node (node (lf 900799099506311300) (lf 98959536488472) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 32439150206995) (lf 76972190007308) (lf 32439150206995) (lf 32439150206995)) (node (lf 1810589) (lf 1062940778772856870) (lf 1810589) (lf 1810589)) (lf 1153060609606910172)) (node (node (lf 1187977) (lf 927827290380304412) (lf 1187977) (lf 1187977)) (node (lf 9076653869361651925142) (lf 1044940129259290680) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 108807751488355205487820840) (lf 134148203774012) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (lf 3490077)) (node (node (lf 10537361555) (lf 1116991671687970868) (lf 10537361555) (lf 10537361555)) (node (lf 1564855) (lf 1099008064269221996) (lf 1564855) (lf 1564855)) (lf 132507192107241) (lf 3162451)) (node (node (lf 160532187643908) (lf 119860592590926) (lf 160532187643908) (lf 160532187643908)) (node (lf 1974473) (lf 828739301813977100) (lf 1974473) (lf 1974473)) (lf 16577650871) (lf 1335320)))) (node (node (node (node (lf 1597575) (lf 16107724912) (lf 1597575) (lf 1597575)) (node (lf 57728185999399) (lf 666607518017028104) (lf 57728185999399) (lf 57728185999399)) (node (lf 134155184259220) (lf 801722101559345172) (lf 134155184259220) (lf 134155184259220)) (lf 141303956185273)) (node (node (lf 11476885643) (lf 109963645501464) (lf 11476885643) (lf 11476885643)) (node (lf 1482805) (lf 105013293285396) (lf 1482805) (lf 1482805)) (node (lf 1925351) (lf 1098976173398392882) (lf 1925351) (lf 1925351)) (lf 2105473)) (node (node (lf 29139004497941) (lf 837768490630152232) (lf 29139004497941) (lf 29139004497941)) (node (lf 35737953443865) (lf 12818513988) (lf 35737953443865) (lf 35737953443865)) (node (lf 8255266859) (lf 1099005860212703300) (lf 8255266859) (lf 8255266859)) (lf 3162419)) (node (node (lf 86322065875085) (lf 12482773050) (lf 86322065875085) (lf 86322065875085)) (node (lf 1630279) (lf 9002758780282980319240) (lf 1630279) (lf 1630279)) (lf 16443662515) (lf 3318163))) (node (node (node (lf 9463472261) (lf 810727102059282448) (lf 9463472261) (lf 9463472261)) (node (lf 15772115115) (lf 945860934235734024) (lf 15772115115) (lf 15772115115)) (node (lf 1549304248486510616) (lf 1062930883168141332) (lf 1549304248486510616) (lf 1549304248486510616)) (lf 16980598971)) (node (node (lf 702640716170477700) (lf 981897974504865816) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 64325524299797) (lf 1098969576328912934) (lf 64325524299797) (lf 64325524299797)) (node (lf 827461) (lf 101160975827000) (lf 827461) (lf 827461)) (lf 3219847)) (node (node (lf 1677910035) (lf 136347495432232) (lf 1677910035) (lf 1677910035)) (node (lf 138001260109979) (lf 1062958370959122502) (lf 138001260109979) (lf 138001260109979)) (lf 1639371844329750628) (lf 3375425)) (node (node (lf 221199) (lf 9150566947541339553850) (lf 221199) (lf 221199)) (node (lf 15638012103) (lf 9002839845076273135624) (lf 15638012103) (lf 15638012103)) (lf 16980549875) (lf 3457393))) (node (node (node (lf 13355901063) (lf 117657408552976) (lf 13355901063) (lf 13355901063)) (node (lf 16040452267) (lf 801717705861644300) (lf 16040452267) (lf 16040452267)) (node (lf 1810525) (lf 828753594928267302) (lf 1810525) (lf 1810525)) (lf 114852675792889672658288700)) (node (node (lf 10035172900632860393480) (lf 9297969746852769595420) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 93696104730989123407855638) (lf 1098976173398417458) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 16040911015) (lf 1044936275599753272) (lf 16040911015) (lf 16040911015)) (lf 3522833)) (node (node (lf 48932092846089) (lf 131953073193006) (lf 48932092846089) (lf 48932092846089)) (node (lf 68723570810909) (lf 120952655151192) (lf 68723570810909) (lf 68723570810909)) (lf 16040943791) (lf 3260743)) (node (node (lf 2214830097) (lf 13826064462) (lf 2214830097) (lf 2214830097)) (node (lf 12322920488879339913230) (lf 9003056017858387312648) (lf 12322920488879339913230) (lf 12322920488879339913230)) (lf 8121147447) (lf 3219847))) (node (node (node (lf 109960827576452) (lf 327704) (lf 109960827576452) (lf 109960827576452)) (node (lf 11289668611578937106450) (lf 1062926485121916940) (lf 11289668611578937106450) (lf 11289668611578937106450)) (node (lf 778319) (lf 9003056034351061729318) (lf 778319) (lf 778319)) (lf 1056879)) (node (node (lf 5570207763) (lf 13423050780) (lf 5570207763) (lf 5570207763)) (node (lf 35737953558581) (lf 12818350140) (lf 35737953558581) (lf 35737953558581)) (node (lf 136904835915977) (lf 1044950569250865212) (lf 136904835915977) (lf 136904835915977)) (lf 3490079)) (node (node (lf 12550627475) (lf 1080973873812209716) (lf 12550627475) (lf 12550627475)) (node (lf 11806492703664705601592) (lf 630578718649188360) (lf 11806492703664705601592) (lf 11806492703664705601592)) (lf 16175177961) (lf 3342675)) (node (node (lf 160535408967684) (lf 131955757547606) (lf 160535408967684) (lf 160535408967684)) (node (lf 12470512453668972421186) (lf 76970377838604) (lf 12470512453668972421186) (lf 12470512453668972421186)) (lf 66528306077785) (lf 548904))))))
set_option maxRecDepth 524288 in
private def p22749 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xe3c1de43b9871e0ee21dac38f07690ede1c783b687af0e441eb43d987220f62713c38f1c4d06de0f981b69b2b0ddc6ca42e983de0ba271ac0411c2204ea719c4c30bad1bae3ea86ea9c63350410984db0789084627282109c5f00ec6d04df79bee3682716c7c70b651c463ea87108f071e843c1472b8faa1caa715c17b03591f2e2d98da10eaa1f2a0c1c6e30f9501fe0c1807e9c53015403083c49c4f018427283bc9c4b07cc31f8639053934d606880cd0055265e23a8484925b060469a4897932e225c43e83091259225e18f8896932f229c4cb830d1275388e0b6819a8df31d2c37c4e218c7e0d1270fc4db0a191f4e3ea87d29c3b387470f887b061621e270fc323062224aa70ec325061e0c8444a4e1b89b6142270cc055008201d2455c68b0d2219c21cdc3870076049c6fb839a910322ac4404e1782f202dc0d64e158d5e1534339499b8be60eb421a493f916601b442d434786ea0d1a498c05500e922ae455831f061224c2455c93f061a266a440c89b11020c1c4554e13802e007c03a4e11803601d226fc4e309be1a724dbc9d5121e0d3c4db4da98a3636a22adc6af0ab5225e44b8307114d1b363cf86cc9c1f1fe418f880e9ac707bc26d820e8e37358c38d4e0d818209621a4c3750691382e1ba863f069138260bd81b29c0f12c427d4e058ac2157c2554441884a11024bbc08704692596258839a912335743674305860a22444bb8961064625924bbc309062225da448c3051122221418588889c071a4434486289c0300dc1ce4dff812208d21cec4b70739366625b851b070e021c01b8d988eab1e7c3aa4dfd81fe00e41608d7d1bf71b8409346e38f3e1b8a6fcc5850af21a726fbc7570dcb1cf43724df5893e12843254d4189ca35026f9c4c109b637426f8c6950d261a4410582fb03a6099a6f7c55706e6030412b43818d4a0e0233dc0bb016e19ec02c802a9bdb12d40178da29aaf12d46ab4deb8972146c0438da71bd308cc6f3cd5d0e0537966e886ad0d39185e30b861f0d39378e04882328e3f1f7438f4de1844608646304d21897a12e46904ddf895616e42a84ddd822a103216fc37105bd376e256874e873300c41cc4dd9871e016c06a83bc842307bc03082630421375e1718d409bab02641ea4dd38fda1c6a379c7e50de507062ef81c09ba318ec31c84aa9b9f07bc1084dcd81320f5a6a0c1ef1a81372e29783d707a6008c32084aa9b93130c2e385089b8f130c30e85089b8b155c2b94dc381320f620e0c3710406155c12c81c105c1370631b8175066d156e2ad869c9b7f11dc2424dbd86ea192434e4dbb89fe18820dbc5a9022a0a620dac1b5038e06da6d4c4931b52150a6dcc0fd025136de18f830d133136d625981fc9b67134c02783a69b5707ec6c8c0710d931c14256c7df0d9101e61e1807881eb12b407a8cdf0986333c671803d1b2236aa6d8c03f01de02fa315c63f0d39189e315868b0c4d36be3d987069b5b089c0fd4d9b8cae150a362c7590e9903d66678d9b01ea338c25683950eaa1b143858dab9b4632fa1cac387072936a63d887dd0f45369e01a81fe9b4b146429f4da3857a07fa6d0c3870739367e28d853e9b3b19642a04d9b807a333a6c7c3990a8630ae3a887b38f9e1eca57ac54519b51c4e15e86bb8cb216d207acd910d76333c01e84ad093a125457a81ff03f6086c1138c63176e0154108826101ea30ac15d8cbe8937363c38940f5893a126c020802b1abe03d403a46bb999e00f41c384ad0732131467080810032333c01e84ad093a12543a687550d761b14389870b03f6086c631821104b6093c3bd8c849b231c2c3628755199e00f46c84d99846a1c4c35d8d978e9a0e726cac5f7029e0bda6c9c0f700f136461c384ad07391d963b28d8f8fba1d326c6c56707f5362e3b287dd0e05362601b8d87897e07ea6c2c0ef00ed360e25d803b073936062d38649053535fe07f81289afb12f416081fe9af717dc0a784329af30e342c780ff080935de09486e18e121ee43704d758c26186434e4d73832602ca6b8c1430bba059c3078d6b8dde1e843ec407f8c7a116a03ec07f001e01f22a2c3911ad50ba626d82e900ba084a2a0c545091215026b7cd5f027535b628c85429ad714cc05183d69ad3191c1a24d5f820e04140ec470f89f6357c3874d2d8ac60faa33dc19f034a02dc0ec81051a5919e633c86890cf534b60f780bf0056067c0d28d2c9acf017c0154d3b83e60b1c69d47618f3e1d826a8cd510e25359634385730fd6358e3f687ba9ac31f743b247598d761d626afc7dd0f5535763ee87129ab719742a14d598eb61d9a3bdc51b04651b06360877a8f5b132c1d246bf8d7e1eb26abc6590a851c8e36087228eb71afc3ad4d558eda1c626a9c7651aa31f743d84d4f8d4615ca6a6c5870a151db6362876c9a971f7438747218e421c563e787148db71f0436d4d49829205340154d478296051c0154d4582fa116a6a1c0c101c9350603082129a7f1cb43f687e087070db41c14d3d8586042414c43059a7a34fc18e8305112934fe69e899b060622aa69ec31705fe0c5444d4d3b8212167c14c4d39839207340d94d37857a33a2699c2e3065934c66998d31056e0a8464f4d358d1e1a2411e83489a670acc6994d319a6234ce15e82a7193134c664982af198d34be02c8d2d80ba07621cbc387072d) (q (ReplayFast.packedGroup 6 0x3a5a788c37901ee3c262c3826e95633c245588f0f9e1e0c1c18688889e1f21dc18489209e1b0ddc1944f0b8d1e1a643104f099e062abc1bb8f0785423c161948ab09e070dd41bb82971d8a167c54282c115793c061bb83791dff01541064efd8aae15c276cc4391db13bee1b786330f493be677c897106a225a277cc35506b6267277bc7290e7d3bd63558e5f83ce397a779c03d072a3bc673581fa8b47169c2d14eef807207da776c5bf0ba2381275cc4e91d720f12775c5290aa13a0e0628e828d9301cc36481fc9acf07640878d669dd30614324845a9dcf1ab42e386249dcb1ad431240c7818e03240154ee388ee3b8635a8e2c9c8b39141c24edf82da3b7631983369db717d417d41458bca05141704ed98286177421447318e561cc276bc5550ae11bd63dc86f482271774305410f8226043c0ec4ed586ea05ec0ec4ed382f60d2275fc1451d7d3a3614f8ec51a611cbe39787408a231e94746450f8a1e12542884ed1846e0d22747ce8f01c53b3e20384329d9b13142eb4ecb8096081a764c11f03ba066a75bceb703353b1e02080769b8309cc6e04ec582120a52761c14f08693b060bd81b09d7f179416f4ebd803604ea75dc6f703353ae603280e4937f18cc31889be9d6f1bdc39a4eb58d7e124a3b6c3df07ba132c3b683ce9d67101c6bd4eb182e20cda757c0ad0daa1d5a756c00d0e3102e608e80b89d571afc3a74ea98c8e08fc1a44e8186ea3a02753c0411b3600aa752cd9b00e93a8e08c85ab07fa1072750c17d08de06ca74fc6b11c613a763dc856e9d37098417c4e9983c601b40724e978ace09ba74ace6b1b41382e11b8e0a9cdf05b4737417782ee05e40154e6f86ae39ba749c5891b7d3a460ec82ed04cd3a3e36d86fc9d1b1eec2b84e8b82ee04bc0d84e898daa1eda743c6b10c7e19da742c5ef0d393a0e2ac83dc9d03190c1a385a38b461a7212bc55904ad39fe27d8e7d8d7e1c123b6c76d0dfd39ee01b80b09cf3015c03b4e778c8e0d2273ac4750ced39ce35c870303fd265e35889969cab0d7472a4e718d2e099a737c633067139b63d487409cd71c343ab4e699ba61b5a733c23b0a6939966a382f88dbf03141ef416b8dbe038a05cc16b033502d605c80b50055390e2aa8e429cc7030472f4e61808602fa72fc3831c8a038a72ec5571c9238fc2b846f98df21fa272dc1750c6e0ce272cc0551b9d395e26d8dce82cf050c0b34e558d4a0e0a729c17d08b939462aa83dc877713941dd4e4f82de1184318844e9c9b12e4725ce370cff36bc2a14575830a192422e456f8aea19fc2b74e4983c2391e35583829c8b1b743a34e4381860f72720c7b90ae538fe3a487c49c7b07b42424e3b8de61ba2718c1ed132d38b60f584849c1b1bbc3a34df381ee01f26f1c55904b1377e07286df0ae5372e36087529b771ddc7164da38c6211326cdc05100a607626cbc00d0dfd363e0e286868dbf1b7c3e24d7d803201d23e5c4bb0f9535ce2608e1a9ae30eac21a4d43818603924b2c1150b520a6a330c65f096a198233dc0430cf5220625d8d968fdf13146ef47ed870e363a187c1ef1c61070618781c08fd710e46b847e5806635ca389c4bd0e251f8e25a8d9a8fbf00c44b2455b8c76156a3eec3731c191f5670e88808f9f07bc6f9438186da0e021cec38707390e661c383988f9314846f147ad87121eb23e0c0391af91efe25e8da28f430e446e5479f8bd236ea1c2c36d0709095e1b9825687a30e2c1e8479583ce350a1d0c38907410e9e1c483a685c30dc4170425986e6096212ac37304a90f361c583cc86ff0db41bf437d86da0df23a5c03b072d100e1c6840287470e241d143a587120e921d4c38907510ffe1c683fe88030e34200444f88f6113a1eec47f07b91bee3a586fa8e931d2c3a446df8e961b7a0e2c7a103891bde3d086f68eeb1e843ba473d8f421e5236ec7a10db91bbe3d086ee8e1b1cf438646d58e7a1b52393c73d0e4d00363cf800c8f171e7c3c546d38f3e1b4a3bec79f0ef91ee63e087be8ee71f043b947818faa1e023d4c7e50fc51e463f287908e5f1f9439747a58fda1e92361c7ed0d851e3e3f6878e8ee31fb43b8472d8fda1cb2394c7ed0e511e9e3dc87c88f371ee43cd47898f721e2239dc7b90e751e663e787988ed31f3c3b447398f9e1ce2368c7cf0da11e1e3ef87868f471f743d146b98fba1ae23bbc7dd0eed1a1e3f786868f4b1fac34344938f4a124a3d1c7a309251c063d484928dff1e9c24941c58dfe071237ec6fd03891bee38081c48d871bec0e2400d8d86003235ec6bd00191ae635c800c9c7312d46d1433786de0cda19cc36f0671113623d844c885311f421443df88fe0f7a1e5c38b07950f3e1c583ce87930e2c1e44405871a1012710c3751c41375e2728dd69bff14846ff4dd5872237526eec5a91bb9370e1c88dc29b070e1c6c14e378972369a6dfc1eb1b7d36060f98d809b830dbc6e04dcd872237326d9c3891b6535a61ba8d6884cf0de413343d587220f521e9c39107a534f60f98d3c85eb0ddc17a42f986ee0be217dc37705f50d2e1ba834a868b0dd41a2434386ea0d0a109c1ef0425083e0f7820e842b07bc10a429583e60a5214cc1f3053110361c9840c841b07bc10643bb871e0eea179c37705e50bde1bb82f6853b07cc14e429783e60a5a14dc1f3053509160f88244877b) (ReplayFast.packedGroup 6 0xdd41bc8245159207fc5858703066a35743ac8dff074a2d241ed83d683ab258c0ea82751476124c294497d893e1542249c96312fa17e41bb83791e02083c26484931446089c2e78a50944700f4511449386f2258c1bb820f092a3c045968a330b92089c249497d8bf20ddc1bc8f01041e3e04264897d14662b4c1138e7f1ebd25f601e897d144707f438286bf1c0d14a64b18a3b146e14a451d8f7f12fb00f41c3837506ee0de4113820d041e3c047c08f6f0032127c51282450b22288c0ff87030eb21e8c2908f6a8a53258c294896315ae25f40fe4ad78e0a1afc4b18f471622132c56b84fa967b0b4c3ef82cc95af0ddc300832f15d528de4b181d504ea28ec7998963165a13142e984930a53089c7ba449392c63d1c58884cb0a6e0ddc1bc81f90e061c2c3828d5d0d9a1afc27d84f90ace1a9c2a8849f0a4e14a410a8b151586011c02a87c91466155c017849300e125f60178f748fbf0dd41bb871b82120a72089c143022635ac0b144939dfa1c6c3ee439b9e1e24720eaca3b1e8e07541cd8b3916220e1c01e8f010fbe28da1cdcad70736124c1bb8305065a2bda249c68f0d3209ec311439b8d1e1a641cd862106ee0caa1cdc03d07121a3c34c862313163c043ef8a510c0228aa0eaca3b1e8e2cf40ea803914763d1c1c3839b1672124c3efc22703fa1c2c3aa87de89273d1c7b6439b89260e6c7898f7f044a3c047868a2a873703f47b4839b02b62d8237fc03902b2088c36441d594763d1c77886ff00ca3c647b48aa503aa1a6421a83c516c225f4212841316ad3c6601e8a3b1e8e2ce41138f668dff1bfc789cf0114911bfe77884931e8e0dd41bb83791efe089437f820d041e3c0400c849f048a0f14511833512d13bc67a38b3d96222b5e5928f7509960ddc113802f03fa1c1435f84fb158f17e4182832d15d529ee25285d694770a7c7bc8a3b15a629361538afe94770a7c24982a705421bfc01e8da11de23c0451746ff9e020ddc37f832915ed1bfe1138a2e89273de456d8ef3044e3c04512427b86ee3c6213ac27504f60a7c7bc84930dfe0abc56d46ff853e3de47a3837706f20abc56b4493855e2b4a13dcf4706f209ec5888b2509963c04519804d044e00bc0fe870b0e0a1b3435f80711e2613e213dc2751efa164413d8a4d0926089c77944939e8e2cf437f84931476146c7b18ac6949b09ec53d8a4d1ed300f47bd4a7b84f616441ba837706f23dfc113820d041e3c042498019093e146c1228a2284f72dbc7808a4904f629ec7b48e369efb3df47c08ada9efb3df47c0c37506ee0de47c0820c9eff00f47b3ce9503f909d61ba837706f209d47b38f7d1efe3e0600d829d0942083a7bfc37706f208327becf4706ee0de45698ad795ae083401e8055144a3dee1138f649ef30dd41bb8379052e0a54250801b04293dde1ba8377165a3c145694f6786ea0ddc5928b7316de2b6c1c3803d0b3e0a5c14e82c7053e0b1400980fb00422a9457b81ff0e161b8c3aa8129024e38040c4815914f602fc0778a4884eb0dd41bb83791ece2c945b783871e02292413d8a7b07321d343ab870d1c6e09d4106820f0032127c26482450f46146c564427b9e8e2ce4026803d06ee0de47bb8b49041e0dd41bc849f099209ec564809704893dde7a38b39009a00f47a38b3906ee0de41078f770ec61c340ff82a716153dde24f84c91b9a0f6c1d24f73810e02b27b3cf671ee63dd67808a329ee73dcc526cf0114993dce37f8f7294773c0451d4f73807a3dac7b8c7590e9a3682249c6ff070e3dbc249875b1ed73d1c1bb8379041a083c78080470032127c51b8a3b07ae0f6c3d646ff807a0e1c7b785191e6609d47b586fe9edf3d1c1bb83790992132c10a8055146d3db67808a3684eb0dd41bb827904ea264a7b3c2271ecd09ee28d838706ea0ddc0488da10e9a1e8c35c827d04f6264a7b3cf471ece3bcc5884f6b8eaa36827b4c70b0eaa0e627b3c4cb009a00bc7b381fb0e061c2c38287590d9a1afc1d3807309f610e458f4ef1805e3bc27b3c02f1ecb0e2477887de9ec70dd41bc8f618a66028c1224f5f805e0abc6da4eb59d6a13ea7aece7d09f13d6e28d87a29eb314841e64f57893e0f5a7aac6c10ebd3d4e2598e7f1b693d3634783770d323d327a8c47f018a07127a7c073095a1c140fd4f4d865e0ca42e78620957b03f41568abc9b1b0f6c06c8d8c9e9710941d04f498efa1c2a7a3c37706f2139403082149e8b0ddc1bc8d629e8714143104f418a4e370a559c4b903fe36bc6b6496392c62aca79fc0771e7b006405f4963807a12fc4b1829f1e613cee0af80729e73022438586d301613cde1f085449e6b12cc799c03d1e633a540ff4f2f89960e82796c4511b853cae0488521079d3ca604480b09e4f18741974f2586ae267a791c37506ee3c8608a85a905393c7e29385509e3b234c0564f1b8006001411a872105093c1e1bc8f089e0b167c14b496f869e25ba781c0870161237e28d897691a71b4438348d191a623441a888de9bfb17fc4c54abd824e1b846da4ab789962ac602683a6872f00f41cb4aaf8b2e040c2014a8582ba049a4b1c37506ee2ac44b18aaf052e06dc7628f030b3e2adc5428961123a2af46fe831f1e09258e1bb8f0715620ddc4b14f199e160caa558c37706522ac278bc4bd0b223c562d987cd8f9a1c340ff4f1381b2))) (q (ReplayFast.packedGroup 6 0x60e2c781831afd1fae19287ea9c83167c14d4e1d8b8e0cc2703c5d30ce9060e0c185b484af031412b4787887a1e1c3a74d9781fe163c6cb4dfb8da21b2a6eec6ab0aaa079c6dac3851b5f39043a24d8d9cda197a6c2c0551ad701045c0c0f700e92dde1c98ddc96c3149c1e944798d6211e47164b5d8c9206141a44b5786ba0d5c44e4b4f8a32055625b8154877701841dd4b498d6618a2315c6af0c552c4675584f895f7136c5304ad184b6373a3bec4d907711c963be8724955317fc21d4aa5857e06446bf4a9b8942084a548c2bb032235dc0ff4a8b8a4e0f5a544c53307b12a0673e81fa94eb12441e84a718a320f340568d8d0a7d02b604480ac82030e3408080850d710f36044851907992996265804d07492986171821294bb13347654a55899613ea521c2e3053128fe6fd8e36944700641eb473983fe0d9c39c8706942f00d40178b80942308f40c083428e471c8c24581f90e06357438f8a108e470a0478d87230e1207da38bc039066a03f411a87171aba1c8c3818285091607fa509ca5d11c20a9c5324a11850209fc248800b0469264e03789931422238415382ad1521284625f803d15162b4415d8f30932b12fc01e81fe932701bc5348ad303aa2a4c4c982d715d60ddc194832f0b9e0b424c9c0fd055a00e41258b29048e12e457f8ac303fe0cd4381871f04fd263e72a86c30e7d101608185970809238e005828491c312fc79947db8e921f6a380c2850e4e1c023e6c71f0e6d1bc6354860b0fb61d241c245b38d520e122c6c3e1013211441ea444f86ea0ddc4c7899506ba2382221c8e313320d3c4c9419d86ba3c92046c3bf0a0d01be13881d500de12fc25e8f77165a0a7c16282c715d62a4c10b803906223bbc38586e3024e057458f406f889e1f34221806f007a3c8c0ea808d1e0e285c5ab819d0582163410b8a108b1b0b047bf419d807a07545b9896315ee067454d450d89421264286441f807e3cfa195c013004202fa0cec37506ee0a7c15a82970b3e2bea0aacda1185614fa046cf07154901be3e6806f01e62952037c1d5011a085c06c844f007a1f3415a81fd0e161c2437186cd0f4e01bc19581550622075401e80d9042e0ad40fe870b0d9a01bc371819d024d0c4607d8a22833b03b40ae8a4282ab3c8c1ba837701da28fc07f858f1afe049c2d985b502aa0c44191819d06ae263a0cec5ab1e4609c41ba837706220c8c4c7816d083e117c0ce86f10e5a0cdc76f858d0b690cae0ea803d042e0ad40fe870b0dc63c8c53880ff024e057453a408d889e00f43e684431e460cac0798a1314e22954530808d12c62a0250ec47d08050236160808d03f90cae0ea8219065629540768a1c865700f4791832b142629c4530896315020b04508c08d0f81258e1ba837714210cae0ea821906560b044b1432b81da0caa508c59f058a0a5a195c37714562944524861d058a0caa4b1c1d5043200f479181ff01da28440468a3e889f1f342218f2304e2075450a8a6916322a4c01c8a8912c62d24588808d03fa0864554408d8b1e03fc1c681d506d61c0c38587090eee1b8c3d38403080a35fc09385b30b6a10e42ee81430c6211840b781dd0d42183c3f587d900961cf40e286b9011a113a588c0d9007229a458881d4969303641388a89007207547bb8b2d058a2bac588c21703fa1c2c366806f155303b4519406f809605640374a89853e0b047bb496384962ca457f80391e462c641ba837703fe1c2c38486e30f4e1aec596859f053a004c0108d7f031202fa35dc58f0d751f360ea837506ee34ec3ef8ec50b160a7c16187cd14d22bac10b81f90e121e9c57f8b2d04961c4c59447cd86ee0dd4762829f007a1f341bb83751d8a0b0c14f82711512258c5548ae70c062c12554c03d1d2a1efa4b1c03d03aa2a6c4b14a8986ee00f41ba8ec5053e07545448a9b842e3d9a544c37706ea3b14161829f0fbe162c13885b312c5110e0ea837506ee086c588803d08862a6c76244439622110c52a803d03aa086c1ba837715122ab42cf829715370a7c5a44a899e462a6c01e838703aa13341ba837706f2163c5a7829f052a0a5c01084a5048a2a2444087a30a36092c55444439622110c5a7c03d03aa086c5a4ce951b692ce60098021159703cc05f4443962200f40ea84cd04363c8c1ba837706f20a7c1608295052e03ec010858b094a167c1228a8115962d740fd83870e061ddc3d184050a3614842218b771e822d3a588c27106ea0ddc588829f1d8a3ddc1608a9296233c8c58c838d14d20754266821b06ea0ddc1bc8b11052a3b1414b80fb00422a4c2c584a5007209146da8ac30e061ddc3d184050a3614842218b291e822c52588c1d504362c440fc4b25807e3612588ca691622092c5944b1183aa086c26687050d7e1c243d38a69162213dc2b380f315ad2c461bb8b11165a0b1470e8aea96233c8c58c858f0e262bfa3f1c51b0fc52b6e6d7853e95af0de41374ac98a3614645648f6316912b3e26584f895673a246b64a3b86ee0cba51bc65d1565258e1bb8afb1a762b3a0eac9631e8a0752512c4a50489288e07f837506ee3c8c14e859f16b914a6043808915863d8c58a449b806236846ed80708927126c6d041d583aa09d625984bf164907564b18a3b03aa3c047a38b39164a2924026803d06ee0de4106820f1f02006424f84c915b6) (q (ReplayFast.packedGroup 6 0x1a2434886249f43053c7618d7b1f3e3e82652c5d30cf1276628084fd1ba104ae3ba871c824b04ac00281249343130424f85250c2e142207ec0ff01fa3292461c351118523de47b89a106ae2762818c8c512820d5c499491986a224620c1c4bd03053fd60f18ff4881317bc20446df8ab21b7a80ec0311f0d3eae2fb8faa9f3f13947cf4f938a563e4a6b3c38f1acd3a461bc8e909ef3337c10d8c6287cf0f9c7bc4711a03a40c438889d4a0630c8419288a88e230c7c45d422b84561c443a1502da05a2322817c9d3136a0d3c486502d926a0d3c49e502b8a560f4a2b2c09f067604440c344d589aa159222dc1cd08b540a66d084630f331e643a8502797d606446034f7f897e3dfa623cc6b043633ca608cd1f043631e2603cc110436311a5f5cbeb0436301a5c1c1e10ae12dee62f8219175d251e49d8947064621f22b8c5712011087e5c1821f16f5409643f893d061224ba811cbdb04362e6a71fce470ae338fc2b84f5981223d62810c07f151531a6111821918d1407e104832e98cf319c197501d90fe2544191893c9cd739ac1cb501b85a6319e17182d0973b319c80d8225042e2e7280dd01b1775319e11182270432319a80dc21b17294066266821b1ea51f2e01887caa02f16442da50158e9a35841e750138b1e16d2808d0111796086c5cb50118432089c637500f8982142a806cbb70432318a724c9c7063e22ba68cc4af096e34625c6c039171907f625c81fc9b5f1aac6d78e48a017079419190098d560e12779c4bf1de515c63558570a00f056c61350058b92188a801c5c90c49271608a841c923708dc769444d8c6205bc230844c91df246c1a8835d11dd246e48d834f138940062628f4690ab20c442a4fe38d3614b41228fe3013607627ffc355133d081e0278206908b04dc0da4831905e20c41ab88449ffb07242424ffb88ea19d27fcc35306aa23f2729c46f1ca53fde01f80be9fab3f544eb482f86a20d744174e078d261a3423a8e069feb07940ee88309fe7148c2a84ff1984e0ab46494fef8a9e12aa7d7c04f1f5d01de01f80769fdb042c20b4feb802a008c05f4f3d801e3cf233ec0350cf93fa61a9899c8e671ee4399423d847a02927f1c09f1fc53f9e1a888e8937b0d3c4de49a386a2239a4bacd4b14b923e62cf829891bb23744ba89a306a623e27f2c04d1b5700bc6d54c7b809a012c63d4fe38a5a09127f0c4dd07690326064814b00c5276e4ed88f906ae268a308ccc7184e0ac4649439387261842478c34d06b20d6c4784fd9803209124b6c59f1fb123767f088dd069e25b27f0c359069a23b27efc52b07ad025604a809303b13f76007801101ad3f6e27483c49fb33f0420e4d278c02349a7ebc16f03893f5623089d088e311c40c34fd38eea1d1a7e8c4d50a153f3e00e83b89f9b0c544c547cd8f9a0d9a7e5cefb0e7d3f2617b82f50296373a7e3c04302753f160f781f305e91f863f0865e9f8713542844eb79dbe0d5c0b68eb69b2300bc6c88dac87270e4c1c7842e9f8307cc1c985a9095519f625c81fa8c23352421a460d8c2219f43064409881210ba7dfc4091af53ef606b81d88df318c40b7865f0df2066a7ddc0ff1aed38ee71d81609f73053c17d4fb78d1a1a5c3104fb5838e116a35ec475084112b625686bc9f671a6c34b82fb067607627d8c65d0cb233a2327c64f0f493ebe26983a89f5b00bc6d6804d1b213eae0a782f89f5300f40fe438183c20d741c047918f221d02469c035015e234c0fd4fa7823e05820dccd8b079d05a601c81fa82cb05a40dc81649f4b0b044704fa380ba084a7d0c96505f53e7e0308dce9f3b012c24d4f9b8bbe05046c74f9980aa014c17d41678872059a059c109053102be0598003015d3e5e1e1807c9bb7376c1cc4f9583d206b27c9c3e31b993e4602b83b89623164407e82848fa32c446d0460b8fa2182a51fc499092a0b8c530801b053919ee0f7867a91030e1c4404717806a28fa154c2a90e2d044e21c81128fdb12dc3f64a1380de284a55ec03915791bfe15a86fe9cbb1aac72e4e6383ce398a7bdc4d51ef53e3e01a81fa9e8b00e47a24e2f896238ba315c3750c553e361648f0c954b00cc5524f8b806e36827a8c4b71ad90dce1b98f5094bb088452e4a17807a285a76fc3571dbd39560f08e549d4307ac7504e01870e38027c4c4b107311dee043877a9f0f12ec6d04ec38bee3b0a7c2c4d509ae1a72568c4db15a13e0e11b8b5c9f03017c1db4f7d839a07240d74f7b8a4613042554f7989ba0ee202dc05b03b12bde0ea821b042e2bda509ca1314d13dd62d1829a82c707940b14f6f83de0e3c2728dd09edb07840f381e510493dae061855507bd115e050845707b13da635686209ecf173c313418380720b040c14f63884a2aba7afc2c505313d6e2ce840c9e8f167c2eb4d77807235dc0fe4f45856a07f27a0c0011b411d863b0870a9b5b00bc6d64a9180722a42542c0ff15093cfe02a8e7e9e67389c1e24f3185c60a6400d8a608d93012c3644c2b895e3d6a3f1c3870fc630ac7004f25804204ea791c05517013c6e084813a9d2b3a546d04f198e3e0a026d6c4b31b593c4e258822709f53c3e10d84fa9e0f042414d4f018966369a77ec59f02120b1c14d4ef1832e02c2777c2e31a753aae6e584049d2b1d5c36a80b09cff00fc736c0ef00e935fe02784d30749) (ReplayFast.packedGroup 6 0x492519c5f71f711cc611f8647069509ce1aa82731b821cc475f404b809628ca0c7c18f1c4d28ce10e8f3a88ab14bc22a83d8942b0f842804977a0e61d7a1f2c09d07ca0f524b1c455206924de2c3850e9267136c6a649298b1e3c5248ec3e10771239615782bd0582307a2a1c543055a0aec64f454398820a9c61243dd818607841b6847f201237743a38fd70e8a1ee43a387750dba1aac0f38ed70aaa030c25783dd01c6146405485431aa6418a468c5431aa237fa407c2271f590c46188800c8ff323444788ff911c91f7e0448ef086232c141888ad90f630a9c4704723898215f42a8431186ea0ddc1888b6711c20a7c1608ec5153d0c4603784bf06ea16ac77e8a9f06222a4458246fb8b460a72329c4990aa106ee1308dce821712fc7c540e78082042a070c0e10376039a307c6a70e861d143e987b92086183a294c37102821bea28fc1cd068d14760618ef48a2317c417c82fb05160cc2244ce6901c9113e2f6862886f7127c252829b1f910dae161833086c7203c405802a86c31fe43fb802a85bb0b747e688ba85bb0c5c191888c85b71a943548a0c85b3040c8324281896607e213fc52707b109d625f84b319a5094e260855104a3127c24b8508840b128c24e850883ef07c4741418f9af63502055cec31f3e3eaa006caff123a0a7c0ea837506f200345618f610492091c58a8b2914d2146425c8e370a5200d4725870b0c9a19643698b2d006602c4549818906ae0b24163844f21662baa006c91d053e07541ba8377001a0cd45698f2100de2c6401a80ab165a258c77e8aeb1526085c0fb870b0dc62a1458f40ab801a0cd4569806f006a0ddc1ba8f211632247414f87bf0e161b8c5528a930586042457587df163d003648e837506ee09fc5698f2100de2c6401a800d0586258c13a8a93165a1c2c3718aa4801b0ddc1ba827f15a63c8458c838d00de00d4294891d053e075450a836b15d6085c0fb87030e161c246ae86d30e7608bc11a825304a2147c140820505b60b64006810101f60a742cf8b2d0156063c0e2868706f6194c1b140ab86ce02ac1b0865303ce363a140c1d515d6085c1ba8377125109fe48e829f03aa09fc1408aeb042e0b5c0fc84890e450a0613f891d06f20a043d88275006a00bc53489931466092c07682c9165209bc596851b0ace14f213ac91d053e0ddc0ff87bf04ea3c9c5964281923a0a7c38f8511091212440ff8005050909fe48e829f03aa1c0c6ae871f04fe2bac28882dd09220a14140800b040608ba13fc2d71e32001413f42dd8e060b74288c71f1aba247414f8977046a264c00582c9216a0a1216ec7030e3e247414f81d50922147428f851b05020b741ba8933165228541b585110b0624da288c6ab0a2124765638a4d158e07541bb8f0d15d6085c16b891c958f0dd41bb8ad31eee01bc7628297006a2a4c2c582c1158e3c52019c033032202c227cc4cd09f11f7e1ba8377052a0b1c3ef8b2d0b16422a85bc37506ee0b0c14a50b58b222cb2859c2d715a542c628d8542a15f021c35c4eaf9d5e0e62856c5871b8d295625982271b5a39f452a50ab82fa07ac23781b0a15317ac21750a78b0e18a2852c5cb0b7612aa840c03f2101428e3cc8464a13b13142a84185830a19241a347e98fd21d241c147db8fb618221c8c391098a427203dc04100f52d0e2088b428c83190432284aaa10b12ec84250a184b63e7a84fc70d0f19427629384aaa137101c4fb5099806e0f2c3b28da0a12f0af44705095806a1efa849c47f08f6024429083d0a0df41dc837907ea1231ad4825508f8eb23cbc59a508d96b610445554ded9bda2c02554c70b0f162aa2845c6031e292aa6590847d15512206797875911010f2e23f847b079542262088a72a10f10445a950859b42372c841c58f08f611f41ff507f88f641fa840c099005541f623d847d0b1e41f41ce507f8cae118a83ecdcb07fd41ee3bb8784a0f31e243af43ab88fe11f44a189490756252a83bc47f08f614641e4507582b610f2797c47f08fa3cba839c78908790f2e04483caa0e311ec23e80ff080141be6b08796a0db092c541410b821600aa835c759156d41a602683a2a0cf0a7c47041719aba023c11a81710d7141962cb8282a0c714641e74071805a01c2830c70d1b5914f632c84b50a7904ae062812a9e33085c16b81f70e461c0c2488f18a0bf0ddc2f6869c8fd7078c03687ea9513028c544450180c2417a27ec50109fa12aa10acd2f04292106445806d1081417e27283b8a0bb17cc21a505b8b460a5a78ac4bd1e29231e463806d10dd16862d285a10d39416626d8212a0af07740ef882c9a7f1a843198e6f1a7e197a6e1c8af10ae01b44a145998b36166434e45339b86191c2998348a0ab04bc09a8d34825b04b40998d349bc703146f150538982141a828c5e90bce12aa7f7c54b1fdd39160f38e44a09f079c06186ab0aaa377a826c5dd0872183a825c5eb0c4141260f3806d1c8b39140724e0d9c1a4022823c4ff0a063742822c5550186377a73cc3c11cf1410e3418572a08317ac21a503f89c21a7281ecf850a0d156677c8558a07715542ab895c9eb71ad42424e8383de099a738ce7105f526b62108f5b08311b860f383828ab3272c1a689ac82571564741812b04b1048637081209f9f128c7e750398aaa38fa81bc4f31bb940d629783d2a067)))) (q (q (ReplayFast.packedGroup 6 0x3af60078ebc9c5338a41094f97856e23827aac0f71f2d2d5e2128b571eaa2aba80bc26d00f924ee2bf850e90fb21f418c8313114d21f643e831512754056020813aa027136c2854ab395661f7a802c61d126d049601d8124a007099c1374d7d84363bca5abc4251b65268e25e82af202d238e2fc8936863b238c48242dd85ba2754454831d12e5238e4d188f290d72d5c435835110d91c7e0088d7c8b9b00fc75245bd8b9a16f425545b59f3e3b0a2c8c591096a196428d85b50f8e357438f88e28a4314841cb4ffd96ba0a727ebcfd7029210c27fcc4c30c3a3d1a7f7c63108c20dfa011c16f00450e0623083809fd7077c37c405b80be016a7edc50309fe12aa6d1c177035d034e069802a8f2302f405b8d48870305bc6d1879107013f5e2178ec30bde0a627e5c26b1ec1394e25c87570ea21c343d9899521620a7c3268a7a9bf711ac24281c91d9d038e07280e3009a00b404480731bf602c22e2c4db03de394a26ec4dd207d005e00b85c49f73005c7f740e7802e039a7cdc01721493dee00b90808c83005c3204f17802e41520bbc01702ed3bb600b904693b3005c4ec4ea7802e4142096c0170259399600b8e649d3b005c7bd4e99802e3bb2063c017018d381600b8e049cc7005c75340b5802e02d233dc0170cf51f3e00b87ce9bcb005c6f247ef802e1fba6e8c0171ba1351e00b8d469a93005c6a4402b802e00aa255c017095516962d284530819394e00b8d750a624292710c6570a81364610c8bd29b0f086c6174d3583a21a72405c499101525b61ae8fb8904700f46c34821821242da40ec017049e007469a481786e23e6a405c4a112d91be623086f89013089c6c84027869a3fe200ac02708f20052013c01d049e2024013826e90133a7c00a47fd849e09ba3f9c5d31c39129e1578f16804f07c47eb8014804711847644015802a007412784a704de0074411880910161ff43f986a5004e398c3a380a70dba008c0328794894f09b400e824f093a129c0f8826f0aa203cc12647fd90460d4440441f3826e0cc2011c1ef03e209342bf90110ff900560f88817049a07cc0f8834302f6008c00a8aca903700dc7814817893a129c40b48198a6e029c126481589e615ca403c39f1fb5200e0618e449003079418f8db48ff7030c7bb47d783ce40222efc5cf065112a674e87d686df0c842798db486c312a424e880083ef079c81c402786a21b8200ec80304d2200c00e826b004e0fea00ec7f3100600747f581f70ff60d844118803004e20542aa81df03e238844058809069e38fc29b824c86c3200c01388150186202c3fe8e550e8e1b7474c87f6803b009c23b801c86170c7c824401d803a07de1fb881c804f03542b181f6803b1fcc01184a707ae205423f855501860c2c00e81f70d1a38b200ec1f303de28cc40c8027003a008c0f88015039e074c17d85d90d2217b4729834b10420d8440d88090d4e050c0f1836f0c6e05d46c7430b902a155423f81eb0fe607cc0f781f1100e3ff413381cf090a11e4770869f0d12208c410880b0696177c0f3830b070a3f2c4044ffd8d1a36fa55ec15b15793f5e2a6824d04da3faa7dec63d0ce93ee62308dde9c77078c03681609c47077471d8e229f5b31c410c8bce9c4307cc0f88e209f53157c1334f778d5239127b4c0170b8e1a448238f689e8715546da4f3b83563c6604c8e609e1f13342598f0e9b1b17a4273437f8d4a36341bf4f1586b6244227ec0170c86191c27e4f0d80621fb24bcc35712f136d63558db49c1b13042a8416383ca38340b14ef58d663d0a718c6ad1c613bc635690049dbf1a4c33a498f86da05bc4c74ec58bda0be23f8c0310fe13ade1238ed29d071a4433a44ad895a01ca739c1e5201110de34b84369cd31ddc3e390129c470d5c7114e4b838e0d22709c4310d163ff2707c8e119a11c862cb87209bff110421281030b2e41ec20140cb81960faa6fbc8e11781066e0f0816f0335377e31886a50cbd376e0ef8eb6925300d44944dc18bda3b926a9c2231efd1cbe3978ede9aa312fc7d44d2d8bda0bd2103cd4b040d1c860818335050a1c846ff4b6782f60d0a4b7c2b3132923c620a8c44903f00d40448e72902f160c2a8481392de23c2400cee30bad005e40080f7002d200670980168a3f0a1c17a82f30d22147a00bc01710251fd615b8f7e8fe3376c039438f8d5a400a00bc017103e0fe41f6838f078a13a440087f11bba205a3f8c6ab0fea1fc42aa81e51b6920067078800903f0e3c1e28587103d1fae0f2831f2011081e26982068a43024429090148a871a44339436389e6262a014c8e50a85009635380c30aaa13cc6ef401f8d4e13cc3f540178052007c012801706c52cb60e681c903612ca606a8d2c92df0d743fc48f18ff223c44b7466d857a150a333c66d0cce1a72545c3e1151508f60c0823c92570c54181892a963f148c292869c963302547de4b15856e0acc68249db85920cc24e1c6ad0c5124662e684c691db276c48c88ed06ba270a48cc34f123129ee24b8a7a960b0524548409d8136027429a4aff8d2e1a3431445c58b7217142554aeb915a0d5444e49a786be269a56cc40b08392b4e0a48432958f17fc63c4ac3871e0eb47df84aa954b16741c848e3866a238c11a4a9f9eb235543e44a938cde4272548c5eb086529a611b8266949b1b141cb41259bee) (q (ReplayFast.packedGroup 6 0x24e28a7c66309be1fba227c6b5089d21ee19883290d6a17b431048798c7e3e1217fc87905fe21ea311c6990d1e188a495d1531f350c6618c892a9b1b082c6c64f4da2ae3d32873cb1f21cd3d36446831f12e50f5e7a6914f07c60f5a881c8f90b3e04440869103052d25fe4c5892309e625fa8aec8b913fe10e4504515b952619bc53d5159884211d43299130a29b1aac40148959fea4532180c31906260c0444a452f8a5614bc30b8250a2af0c6418988a8a09341241cb50e78b8e4272818c52b21cd3c3e53d909c9c5707a47154a819e1e222e2598a8090fb40c443e888b12e13f361918fcca2ab417c87649c5821227128a9c5310a5a186a8a8cfb70d6a189c89f905f0651453e7a6861aa29b047c37c4dfd858237f28a5c3770bda2c7a4bec49512f9211623b8844a28300f48a04919923243ca8a4d1431c19451e35690ea9eaf0f847ab8f90a1df1ad43104a2586ee43ba322c8e119a617fc66b43d79fbe0f5c1ea86450c35199e2a585f11c0e199a19dc33b144a0a7289cc23b2271451649a893d06a2254a8a1c49f092e142a724ce49128516f62de90f6a28300d401c8be4a27f1a443448620a25b44b4486512f951206147b050498d8a35fa812d12f2279128625090488b4b169430b4899913240924a3c94313ce13cc4f248a7914e251a89ec90d09e6243a89dc1df004944e610584aaa26f28344ea835d121d44d64868a0b06ba274a329c4a50ca544ce41688650872217a708c0131c2144c6210841d08d61032897d12d09e628344ea8381140944b650589d30702280a895c4f310c944a64db902f09e640b2611d12905760a9c6115129993a0ab461e51278d4a200a6aac7c91aaa3caa7fec41d05a204547fe840ca24b0a1c1a250bb8e3e010403a8e6506d63e622c8c1c9035913f635984fc85570aac2c8498f83c2263a405c5252175190e252880a851f190c1474f5f8b3e3d7a7fcc2c51ff1137e10084de9d5f00c4757498f88f6263a7d0c5f71f4134fe1ab8d3e9343148c4d051238352068c2e6423f85760af4619417f82fe08fa890cb5d16ed36de790841c913336dc44c488b863e222a88fc2f71f8a351a4cec99d06ae272a88dc323118940c643e89229ccb3f1473249a79de6333a4bcc8e1199d08fe00a823f069124e608881d891870c7c4358938851f0a3c1a2489991520c1c44c45af918616ba49cc31f22362292461d03106ba0d3c49c45af919a230c46242938d4216bc304423f847e0a4c1a3496792f2259a013c027134d38566a4843293b300544ec861d1c2943f64ec90fc821f106408789ac8b4b1694210511d91aa25c41ae8980a2370d3c43a4c4f989e1a72050c0a107a944664708cf0a04707841c246778d2619da63ed023044e086463e4b978446085c5cb5117a22e08941118bcaa22f330c1138baea2134424112821718dd44565c58219181d444e0ea8219145d44460ea821703aa0864515510f9bc22ec2886ccdf044e2eda5cdc223042e2e6a76dc201041e137e0ea84de91673e0445949c98c620dfa459cf9f1db60ed22dac5b51465229e4e488a7064222ca885cc6104422ec2884cc5f0436330a052c1cd014a351a883c34902fe43241a250fb8406378a0a4c14921f54416630821b19a5440e1ba81d8a203005400b86729abf357c087841c9f3b12fc10c8f9ca1ff0c9418f88fa93930c9418f89c88b4b169420e487590d621d287ec6af0ce543ee20584309a5f191c3218fda97bb136c69790dc86970d2c3218bdca1f3375429a50f78d2e1a3431250f5826200aa392c725155d43ce7538620a1e305bc318881689cf139c255421589be0852877c5f10d3943b626f82129faf06dc7eb4e858a4a190c2554c4f9d0a17cc2554bdd8c8e12aa5c8c37909ba37622facc4f172205745ee43b989ba0ee22f8c5f50be212aa874c24f003a15842af8f9b1f6d439e297869c8c37185430d869ca1cb168c69e4d05a1ce057c87240d78136035a300d0e90c0234343018d008c0318043038d04a1d73a9c31150e9998e330c2ff8cbe9de343843488ef0989f057c0ac8c4ea1cf2e2c0ae8bc8a1cb056461d5007975e401c65f50e3840207542d182ef163e12aa870c5c921bf1ab433950dd842605dc6a381d8a1b7073c0e581b0a1b306a40d181d898cf319c19850d7998e0b0461347d189961f42149c2930955435633485988fa312c43e840f19692189c2628ea681d303c407481d89b77390414b81471b7519c66e88670a1a7381c6f2420785aa081a6ddcec505f2135c28344039b76100a868c4b9097a3152867c035015941e683c843aa19b1e2421d50cb9f3642d20dcc519037143262d18298a18f1a3c34c86249fa315e47e850c58cba1502468c51b11a108ae115838488bb190422e43418682091227ec37509fa1a72861c0891e3915d64b2857516ed207e1c4804f103d06060c090c182fe00aa85fc4c11e3d42f634584849487207413345a9822a16a452150bb8f9e383285cc5eb0c5142de1e0843483f312e40fc50b59d4e1892859c19f1add429602d83b8a11712c46d0508180aa395a78ece37006a3c7283dc4a10932142a832c4d30f45415638286bf159d414612d824ca093126428446c9805e0864364485d8b0e386a427ce1b05f520be427882f10b9411e72b826b1c35410e5bb841ca07f08640fd5039844e3bca81ac61d0661) (ReplayFast.packedGroup 6 0xff481289510bfe42924bac8e119e5259e50b90f512e922961f68f3290272bac1a6835b11491fe610d8b84804f259c3fc8813004d1f2e3e5913b1935259e40989670ff1034e69d81b70831033e06780d29be300542a7854b20ba171c35684751ff6108431f863921e618f47838df0a24325cc47a8353133d31ae63582191781239e1a688e692eb07ec779870319e631ac4ba8bc0a0bb41742e98330a0bb18f41984edf8d1a3b7a31ec4750d62265c35e84171ff619d40e481310c7a18e4206899b20ba0ec48b04965a2422592086c10d0df5458e4e3835911fd3a0e3458e82935b446447089aca2c338f41fd5021a0422d828a8c4df1f7144ee50b84a6980b13046024bab9756086462d4b999732086c5e951259de60032333c3770a9e199a031c3bf00c52e9610c8ba4944b35041088a249707232449e8b83129d2b1e5638c748ceb00542a78dd10ce944762d38ed29a8f076419f898085f7351c17d4c0b8322302a886c60f1ce543d625f84bd0966347a852cef319ed37c6260801504921ac433a8df10f9e38f46e8832f214a13fc1fd50e9868a0d0c34481c7090937c600a82490a9e1ac433a8e3d1ba237c413750a587ea213e2b1826e8be317c4427482f90d616bc036882e9b03409c1374d459b023512627c68b189d31e6443889306a222225ebcbd7043231e2627c6910d2e313a706c843124a26244c1913b11ad13762df866309ba3ee20c3c187081926864d08e0ca0b7185487350278ac635045944873864221ca645c64722490ae648f88c1069e2482152c51b0a32322a151c2a305720a9460f42a398820a8c64f4e8180b6076485280cf0055026e02d81d9013600aa114ce8104513ec60848f749e27167c6964a23876a0edc24f8a229cfb32e462f8baf198613346d68e7d1e2533be7d88cef0cb6339a80cc33d203113f6359801509fa3dd27b2c2bd19ad3b6e0d58e6089cf139c88e4ca78b06329a052c1d301491526097819f00b600aa078c57f0a9203c268ccff115ce416a653cca70b0e409c1358edb0e21329e813826b1f3e161c6538cdf176e33846678cd9006234641868f64a1c7334c1138bb0994f161c813826b1db6329c871826d07e6457c8a989e710ae370c3fd4edb8d662bfc701905f1db5438e8138587078a43861358f9ea19b0cac7e34ad3853a3c845694ca588ea3292813c58707ee2e744a14adb817a02dc73248ef812a02fa456c4b915b607fa418c83110cd0e6e1cd80be8e370b3438d82d28737026412085348603173c17fc30105fe0e6a43acef3197121ae4358875115a0d3c452451191de144280cc5310c954036109826689c314042704fff88ea19e258ac5d305b9272e58a89ca9f03085c5cc42438486099a5f6c8e119a52e467138b911f512f6e7c284aa97372e6c80644e19f560ed47c084e105f1158e2b18bda861b4434112830c97b7035413342299cee12aa10fcbdb043e08a410e8bec9f93082c8714fa38be20bd27cccfc91ac533ae25884b719d53be626185089deb3f6c738c52d0a6235d25f4cec31b192f6e5fe8b7d04422fa24b0d0e10d220e3a442c1cf04cd009603681e3004916de3a985ff219916c62db848b0b610c6609c90f4861b088c5ed42ff86320bfa180c301061a22241838884861b0c7c186896086f7395c00d837a9b1b35047d1904099c735ec6a0842f0862138c7d14ca7815608347cf820f029a4172602c4d90a1527760888348939732fc15e8ce29303043414d441ba19206dc084841a9273409c623492b8df60a7424c8ff2923316bc476916109e6144234ccfff13ad15661a6835b1371144649c89a506ae2772273c55913960d7c47943d787ae0ddc194832f0b9e0f5c1bb832f01ee1a641bc807d1dea09ba1ebc0f700fa0f0400a8f5507ae0cbc19889190b8617541fb826f0a22139c1eb8331053e23841eb833112320b1407b807d07ee174c2ea855104920cbc28883ed13b60f0403285131d860bf4495915322be45748a69132925733c46538c8f180a311404382a892330f5c07b807d12320fdc738491987ae0cc407b807d07820cbc7618e112262190c16843d781ee01f41e08e11002a3d5435a83f71dc609bc87489190c2a173c8738329202a36341eb892b0499246607b807d07ee09bc35a8e11002a3d548a8904b0c42179c8988981049208ec48c43d781ee01f41e08ec31c221c7c7aa803f1df201d41eb8f989ce30cc419780f71eaa09bc80c8e710492131a273c24d04ba096c27351238b9244fc8704ef98e3e00fc89180be930303dc7088f5500820b2470c881d1f6e099a488c9e9138e0d7447f49059372275c1a789108ab30d6c1ac8904851f3be42ac8980830f0a3c0c351618b5e23b427988ee936b26d44e98351141542ee899915322ba37748af45119e7e09bc708871f002a00fc1238d47103a14447028266a03309bc19780151c3242ec738823b0be1139e7028267047617c42734e719c221c7c00a80411c320b0c6a3881d1ce13a966ee88b4834f00d480c41a18082069c0d08ea4a2bf273c454843913a9455e0a1898ea2a727e44fa8439116926f61ae89bc9a27344c4b988d706ba263278ac21b18ed344e68989d706be23d2689c3591e2926b66538d151a261c84647493991de23ea324c5d5095516460e685908aeb0aec4ca43d7883210844d6857512ca19241eb410d821a))) (q (ReplayFast.packedGroup 6 0x43dc413897d04de092435a8ee1090a452c75e81cb2019209e32983bd049214dc00a862720663f6c85f888d133a35a46e08826933b08fc4ce488d8c4e42fc00a86531fb6140c81990f712fa09bc1bc853713ba22341a48d691d7a073441386b522aa3b124eecf071a6226766e08d8108ee009c4ce49c1923e249c1a88920937716fc331866922a126b61598f6491bb08fc7838d3083a3074446e49a19d1a08fa4aacf3d158d04b600a812c8677027c19d491387823d5a2f9c5f31225090e35a90b8819b0334121492f817638aa496c1ef17b9245e2cf8dba91ef07bc86e48dd838e42ca448c6ad220102ce11f80b31a6122367428ed2907f1f3c0cb819517c120f60438f03112208ca41cc0111e4920a609a812f0055209e14c89dd052d1f3e6138cc103262fd2349c2631f9119ee08480b3223a0a52322d02d127a25244a781f7107518863588ffa88db1ac42368fbc836f123c31083bd026e06da310c2d3077b123c1de460f8402075433d43bd8c1e0b741de82531316262449284f317d9183e0db83bd0ca6183c6988f0702f602cc1248ed30d221a4c13781eb1d22074c74d4611856e3422307c1b7049623ea20dc98d12e60d444b5423f84fe08fc86b43bd88f206da1d5c8e119710a8e69b8cc084ff0ad415982b7188106de0db83bd083609fc24782a31c2209bc1d58d9522b10eae329829b1f06410c1e08ec285470ef416e841b04a609fc24782490546106c13f83bd036e123c13782530ca60f1421084810906183c7d583aa8c1f0ddc10882ed05de098431041b7877a0b7420d825304fe123c12481b7054700a4151898b0aa2191407a43bd84fe123c16942a39ad2009c300898b054618421d5c46b208509fe247841b04a60ef413f860f0212405468983aa8c1f123c6988249131643a43e7427f891e106c124826f059a042413f82870c1e1c7c0208e191cca1a5c521460f84a614dc18e83aba22e18044a8427f891e0b34084826f04920ef420d86530e3609fc0208e1914861a343498e4b090909fe124841b0ca6123c38d8b5d077a092c41c827f1b02094c1e28d41173a0eaa1dec41b04a6123c329897d104e0b7475e841108d609243078d7b1c6a0f141f683bc8c1f02cc3078d3104fe262c32289ac904f106c129848f002a0a7c413871f1c22010470c8e61005609241378a4300a61a5c17c87d512f219140d3c8e1034e334a413c45f0836094c08c848f0a6e0fb412582cd04e220fc143831d222e1804413882912aa376c41e431d8b5e2464288886b11da15bc192831c907f094c1e287d51a8223dc3008e7c907324b45ae848503960fb45b0823c834f2fdc0d38c60906f0294179482599d233742ff8ce48c1f34c4508860e8f9f009c300460f804e18044c5441b8836123c2a786b1002a092416982cd021209bc41b8e071ff604e441c8e248837123c2a786b1002a092416e826f06f2183c6988997106e11d40e5856104ce082c20d460f8d6200544c58997106e3fec0ed81c903960fb42b0863f1336099c3e7860111ba0ae444686a709e620fc412860f0709223644689a11249244e1d6842e91f711dc0da48539bb2389c133484d9faa23d2425c867106a118443048398416290a41bc6b11ba23fea414c9bb134a27040fb884c904f20e447d891703ee244a412c825087220dc429834f109520964138829069e2092139c953129a252c497893504e62492575c37505292b1e00a832b1ef5137633484dc916728cc4594609882e18242064549834a152255ec6630cd240f2304cfed084104b60968608934301b4706499d9306262442181f712e525c62408b1f0aa108be19a822e92d330845578c428c7b3bcc62245c1802a170431e4967816e235605e802a8b83198c33485c122a121ee0218fc71e36041c1a148559f8e4334082810701d11f2e4b48971069e23523a4ca1105f518260e781cb035906de80081b70839123e6f88609091d18866a38d3503b1185630a87ca8c1345244d083f915ad123e2478df10c121ad477186210b9e416c1ba80268c43182477186b5091e37c41eb82490c42412c7db85e70bda1d247fe81310272215413783f91221215652188a512211d2635a86210bda3edc89f8f0b1dc6441c013460984960f5c42a82491be2123c78782c5108a14dc84e8d690e9112a635384f3095218223a4c2fd0e910eae4a8894911920eac41d8953129a253c43f892f018615540ef86a121e1215629b824907ae37c4247887b0496211442a82fd122223de422829f0a6e0fb41e288f7226e259c4a491350aaa2e0a4b3c96718f923de6a0818f0822406a42ac2fd08420b0c874874991da21ac18e89190add0c763e187c50eea1d247398855133a0c7242ac3ed07f20f1447b8855073e3daa4b3c8e118222b1c2ff8d908f970af45ef821918fd185615e822704362e7a247c3d70c2a37c44d0848e8c2b444c892448f92ce0f5c24786150d6a1f2c89290e68f97185435a911321cd123e4b386b50bf20f5c124824b227e3edc310904b20be179c43d829f1ffa25d41618a1711c22e147a98cf71782123c3e549679be2094c6f883d70ca6259c76682c505920a7c4ba911911c22e145e08c9b157a30d24b3c331049637c41eb8aeb12ce0b541974967a022259a575c32f053e211417e8aea970b23841138bc095d725d488c894707da0f14452818f1d66) (q (ReplayFast.packedGroup 6 0x1a1c47a899f06a625cc0ce8905002a0cbc33388f28d0f267c0ce890511ea0d4c4b985c91ffe18840789032833b06747f388f48c1f380c57f91548c0f313c21744f7a0c21d5a264c5251ae90ae6653850e846715fc6024101842e3d12045c08b18ba2f7c10c821b175a3d5465a40db87b60fea030c061123901c60268070811f0154592408b81b6022c65a84db04d609a40b88cb7097204045d6802f011e3684656408f811632d426d80db04d609a40b88cb702022eb40478bf3005e096c640851b0972093c570874d0eae357438687c9046607fc65880810052010c78c81a5033e24b20b8c0cd201d023e0458be91969022e0458171175a089c06d8269011e32dc06682cd1a62248a047c171175a036c12d8c81049e36b43818d5d0116089c28d82310666327c1668d31138211e415c408b82e22eb411384b301b6096c640824f15c62b7c1358dad091e1c0c65b8d5d0a361c541198007011e022c2c8880903c63a3c0a98cb282e313a406d826b04d205c465b80f1019a0b3469884298c4e25fa0b8c0db04d2015412d8c81049e0f5c64c8075007e01045f98c25056a37aa06dc0db175a040607b8e191811036e264860f196a2b8c56f817109ee36b43818759044e00bc2598389099601344078a551842299455b80dd01b61a9c2aa85dd0872050c08087c30d0e3b5c28b87a30c5e19fa080c783038a040421441718c1e32d46d687030eb200bc5718adf17e6092c1238cb71902146c7cf8caf071201344078c2114ca2adc0b881e30186050c74744c98c1e32d42648bad188613de7cf8cae8993183c65a8c45193208942598e591e7e13245f98f8f0e0a1afc27b8607196531163078cb51f3e32bc62183d7175930260148c08988712cc11390551b5930862598227009a1642307c60f053e30264708cac8c1f30245f98e57003632b4608860f1d7930268408bad17d330245f48cb70e2a1c643aa8397195930266048f08982300a44704c0997d232dc25c8269181202240438cb1225e3202604c0d91d5e32b238ac24f04b61c525f4c57f17be088c2478c9897bf3bcc656492189b2353238ac77b190104960ad81248da33af4028800f03a206946cd4357810e1c5436887b311be02c41ab90b0918b08a47e348c191820d7c1ae8920918323041ad88c497bb146c3f64bdb848e14d25e9c3e107892e46356914f228d270e75389c29653091c80145438d16150a4ddc015137524b6130892c87770eec59449fd88fa11ec4fe42eb88fe155417547998f323682074c10501d12e1601a8f391f1d2e0e164832c963f375405081ae8d5f31c41578c58826704cc02245778932125479845478d5e130c33185470aee43545ed46f183ca10e42ee83230de12c46191910c95d706ac42a4ae7877e1df2563c5cf0e2127762cf84aa924b0ddc3ea43159e9a24f443f8315124926ee77690de9367146c11a492f806e3a52397c72f1ca919de3468676923b13641df891c920711bc716490188d6101c6fd84850d223ed22c8c02f1e9d0ac61588b10876315342474341876210d2175c0c3102d07a6175820e813f0d040f480bb04d206d44978f950b220cbc16882e7049a3f8c240809e86830fe4134826d068122ce7cf88b291cf34a44738c0890df240c480843910dd11ce210841d1abe11cc86c8d49081926762d190190d390906120824c8cff12e433f867c92eb18fc358867291e71ac471e48e7a186348a1a0c34112851f2e3e588f306b2239a349c22504462f4a1a0c9e712b6251c4e389e511fe155c1908692813f027c69a85310681128e8b1897a893b128c24e850a92e312fc690492b83de01840154929984625d2479cfe911e5229615382bd1759223610b8c74906f27dc4e6838113f5209e7b490de87770eec13385631fc1169630e85a48d33181c693469383c236d2327c5690c9d19160d08e348c5336f417381848ab3156434c45d999e6347c6548c9105563472205c021081638522e0cec31fad12a657590c8877b3db443643438c6618c44d9431d868628448604265860a2b9a114c12f0c1d035e13280d6836f2e2c1138c3c830f21ac0368830819b0334078c583091d03362c1824b01e221141248187036e13142e985510a4a094c4be801504de170c7028537045238a43ea80cd1f520ef40e780d106920c6418e82cb1c220a72114c3ed108a174c12984c50aa23c7c13783790b560a7c29b8015191608a416585c1090225c434985d90c8a442428888ed10d60c9425445c18c8a1c445f6913d12321f3a114c01502720b1c41b8d951c3222920c3c0f10b9e0b4c124813921ee04c47b3857f04de290c00a850309fe04dc8639033059a17e414f824b077e2fa435a85c120be43b4495822900322d740c3889911c2335c666892917ed08a67f9822912551846753862909fe432a1ded10910e9069e88b887481e30fdc07883bd049200548ad8f0f04de19a424281cb13763a6413340f1802a03c41de85c704de0de41de84c5049242747f98525034e184435a914b05fe441c68c8ee3004d18461de84c51fe609bc1bc909d0a4a35d478f8249082a1ad485c914b1b022e447708e350789069e1de84c51fe609bc1bc909d0a4a35d44be85f904961ad48a582ff1c52069a1dec58307790a8e15182b30c210ef61de8015104e152c2a786ad2169209e4138421077a005432986271fb6) (ReplayFast.packedGroup 6 0x3df22a6c1ed08d63d6a2a5cb9716f50d664608941124e0d6446643b1907e1f3c5fd8191185907d60fa838387f203320fac3b10706250c4e3854d049609242b784a313ce143c1908c8717da2ff4669808706b207d449744a387620e0c408854d0a9e152c3568591228e11e4285907b0156128c59e88788b230ec41c185c908f2128a2b7c54d076220442a7854b09d2270c4a34383938e11e447f81e10a9a279429b8e3f0b2209244e3854d13ca1aac23c88ff03c20e0c3a287b91022153c2a585371cba15bc4ad84e90ac62e444a345918aaa277a270c4e11d8516162e585030c4d09fe13f86ab0d4a282a13fc9d30d46275a117cc4b1de609fc6298f55045e2e4a13fcc4b1de62384113822504362e4c6198c1504fe3bfc171802884ff312c2c2827f18aa12dc2c88be71b421d346ae86228b2316447aa8b93045e18922c8cc530b222e4c312821b1e7e30522c8d0391895161601e8c4a845f08641118c15045e30ca214c3e11f2109fe2c2842901ee2e4c2478c3304fe0b4c111887702be3142214c4291726164411186259de6312a2c8c585091e30ca214c585091e033411f82d31eaa314c2c284288373022433e81b90a322e14230867e8b0b312c77985850b22089c5c945918c4a1644626466d807e39e2312c3c1202d16466258f5518a612cc2b385910ce62b3a2c8cf5518a608941eb8c328b0b161c629422f845e09ac2c2422f89b6083c171808b0cda31542bf8249045e1a6c60d4585955a098c12d8c1b045e0ccc2c2869b011508be26d822f18aa403c1fc8624845f136c29b822f041e0b8c62590d11eaa2e4c01785908cdb14dc8688f55172600bc26d820f05c6312c2c8c5910eae1c34620866d132908be29b8f5517262ab4127825b04c608bc60d851b005e43441188d5d0e0607fc14f870f0aee00a2387c4db03de14242858d2f0c2d08be12d8c1b04c6093c556858501161c3c12d8c1b17ce021c1278c41045e1c643aa8be709b609a4135817118aa3804625470f9eaa2e4c017802904963154868851b03fe379c118458585c62bec51f801b0df6187c2c28e1a8d370cd462045919b42312a089c227009a00bc2c881fb1b56295462181e30e061a9c089906a8d1f057c11185908ce71ebc333c755072d18962bf84c1019a404a311c25b049e1dec60d422184423bca29ec81318f101de03b841f00a2014c86c43798402075479e805900ba43621b1c51b0cba1fb2188ce1b04a23e8a179d11b119509ee359862484cb32fc6498c5f197a2d5c65d40758cb2268a037c0f315ae161c2b380750d2a1a3c053824b0ce60034037826504f60a7c4ca87070f660c445b98b0b05e614f45b7431183aa086c188426586ea0ddc57b862313420b344e08264862312cc0ea84cd1eb901d603a8f8d03af2bdc892407586ee3c9c03a80f701b20c440ea91110176003401e88230e161b347ce8a2b124a07541ba837705fe012c2e485af145d01d61bc81d70c3a01d4653826e80eb075c30e807483af075c4ed807483af276c0ea82010d36075c6538b2885e72b245b74075808609cc79e807484e703dc139807d019a09340d581a5033e1734347848484e703dc03e870f048e11e41358237082a34e407b8e191dfa0bcc03e8f551dc238b475088990d16199c85b813704e644244da855906c51c3e1fb826e8e0b03dc066468799de331c66086571989199e6698c970f62330a31ac2210e1e297213ec63504fa3ac22a3c4c50a8e2af22b6c4b71ab50dfe1a1837e8a5327a44e3835b12f5135611291048887097c26a438f974a315a1a9c0351ee50c9601a821b150107a60f4831f064a26920f4c8a3064222720e0c6910d16137c0f4419d8d160b9c25440ab8cce02ac1a785288157228405586670ada06744828015205a0704221832f0b921ab4343834f1352209c3cf854f0a963a9c869837903aa080c4ab41c18ada07040ce890506a60334652435387f2070633381c1069e26a20e0c1c106a640bc2b680ab064e26dc8168851003e00944e789cd0bee053c6b889c68157199c294834f015507061fc89c6815726a41c789b701562124816899f06461aa433381dd00da0e143a386dd038240bc135879512ad070601283ed135d02ae1368269071e44a4816902f136e267c19186a90cce07744ab83850e861cfc39587d31ba607048268443015626c21c7c6670ada067448280150d0e0d3c4d487050a9e152c1c747058b9226ec77846678cce20d40ce8e9f1209199e2b6819d120a329447a8715205e199c4db870503ce14dc2b883212059199e2b6819d120a0054333854f0a9603c41c7cea7071d199e3c1819d120a15b4816866712c11e0e0ce89050ada172400a87bd0d5a17242a7854b01e243aa38ac56d033a24142a68783121e172438a87bd8a8643ba3c1c8f50d5209ac467902d01820c2c4384715802a172487e466791ea13a417e8715205e3774333471591ea0bf40ce890513b226dc43886a900da200c33347058aaa199e48383ed11fd15b6890856d11d20d3446b456d869e0d644b54353833a24142a688f5133e0d4c65289728a5323d44cf835312e606744828ca50a5203344e345298cce1a1c388819d120a153489488f5115207744db902f0d4e14dc4cf816d04d225641fa8557139a15b423f80c50f7a1eec3e287d31ba614a48268de30886273c1008faa8ccf))))) (q (q (q (ReplayFast.packedGroup 6 0x3bcc597452180c22de41e183bf0afa294c5978b4116d2123c25f804d0d1e2bf21aacd8b212507ee1e18d9280c30d545978061168229341d4406183f62a0c597835509723bcc84c8219044e2d4455f806116e907ee5978e6b03f50ea623f847d20d107ee5978355005e12e423d80f303f6265410c8223053e2afc57e8247159a2c3c2ba82a70a4208bc0458b511e320b8c33d435594a60d545418b2f161e3d545ba8e6b0cfa15d410d822f1b0a2afa027c4cb08fe11f410d804f03f61d841d44355965e0f245a8809912262d041238b0f159a146c01e84b908fe11f46d088e10fda1d341aa8d5d0eb226cc00383a2879311fc23d8519079222566b0874d072d223623f8879939a21de1f689c690273b5440948559a66098c2de45239de62ec200bd0f70a46005c7f945e78fae3f4c7b54121807204840ff427ba0f6179c13d484f969209ba424c05b0ef9151e00a8546907f160c1fd8249109d135688284d511190f96654821b18b5003600683e481d300340744547801a151a03bc00d00ed181e00686068c1f00343074645801a19122d2c00d0b4920ce00688ee8a9300342a444dd801a1372086c00d0219208600690d88137003404d4815801a3a02409c00d1301068600681a0901f0034738452f801a14ba39cc00d20611cde0069154821f003408743b9801a0ee210ac00d0429186e006861a8e3f003486a46fb801a23da02dc00d00b5173600685cc8b8b00342e2469d801a2c6234ac00d0df519be0068f74812b003404a45a1801a16822ccc00d0b3119ae0068f848c6b00346fc45a3801a168a314c00d1acd18960068e628c2f00346cd455b801a156a2dec00d0c2d14060068de489fb00346ba44e5801a35ba26fc00d0d39076600681d889930334126425d84ba3f72254c0f71c69116e7b7862487d33b3c203845a83e300340f88ef4877b157c2de436b915201b449e436784da033219ac71f1fed06761b58109058606741b3861f066a0ef407c826e877b0dac1de8109058606741b384430c3e0cd41f484a91a7a0fb483d43bd801a187c16186171f6218fc1de44a985ca0b8c7d98fe2877b00341618109033a1a547d8862913390d9e006857909f90cd6006823704be3ec2148c1eb08ee385c74588d5036909e60098291223d094e26281ef0b3e400425586630cd2137a118c9731312260c8a6884280070cd415384b90cba146c1b387370e7635743848235000607fa107c2bb00721ce20ddc57f036f003433784c304a506161538da6809730d41078c3d036e2e2c254803d009630fc25b83bd0376127c6d08ef311c21d343ab8751044a358436a87b3184e08c412d871f048e091477f8be305c60614472827907b230e213cc51907763d4486780890ad60f3c7f58e7a846306dc5c584a91e7e012c12641bb841e30f40dd8c37099606dc5c584a91cb2093c12d8c19009630fc28d803d041e30f40db8b8b0952015425b83871b423bcc470874d044a35746158c270462298413c8c1e892712dc24987c8837706dc5c584a909ca3e7c1e081bb0a0242841278c3907b62a7c60c44a9981e083c6be8c3c841f06dc7aa8b8a836f083c03281b71de5083e0328ef30446445461384db215a136c60888e105c62bec14f820f003615dc13582630952187c70d43bd809630fc06c826d186a12dc01e826901ee2e2c1de8c37101e3f9461e8223222a309c26d8d631b8e0b8c1178c67183e17e425343bd81ee2e2c1348c3501b23e7c7ce8c0e8097012c61e8071171636b438587551f1230d2038c0f7019a01f2025cf55186a12fc125914117c615fc2478c2709822e2c11181fb0e161b3402584db202605c41df80d900e230da025cb8b186a303c0258c3a86ef098c72b42539526094c7f984c8864b133431a4265849a03cc13741d7804e09920eac4b90d9101be82b8ff5077900360378377001a03c457b8ef280df0ddc0eb8325149200345b781d5102601ba192c1d706ee00340ea8201064a2e747794325947601bc0ea85f90649075e1eb837703ad01be0378a1286ef0ddc335800d03aa3c4440a8a1886ef0ddc4198f27104200347888a2f145625bc3858755021520ce410800d1e2228bc84b8a50904300340ea881584323bca409c219102312fc01e81fb10131c2c3aa8e008cd7029c037c06f13251996332866b09bd1f3626d8f988f8b361c60647bd8d56408a3d7c5c112c91e7e043892e8563196415844a587c23732158c335056111ce2288a8887cb06a404c84511e5a0f94252847285631f3415840338a3202246ab8e8900651e563ca8195032630023cacc0b1a0d1e4648a835111d507860f085b28f071d346c1474990c644ac41d4715918e20ca1c4c38920c91c3e2e388268da3155c12c46ad8d4e205213bc277215d16c60798f3c86572c146bd8298820f19642d840e9820e03a4195441f9d8e107c34dc1370b911a5641090e4837312e40dc44438a5a110a33fc06f15d5172603786d0877712dc6d2404b8062012a06ac0d50775102e009840a88531a542e441d1839e07420cec697033906ee1e0842880b301640dd40d780b2035a19dc11106750d8623c83608ceb0d7c44a437b86f6358a339c4c3122d152602185488c4b07bc5124623802a1d2204dc1f101350dd61ba91068b93169c6a3459180de21522b7c6750cf115660f891388837156420d454f8f22) (q (ReplayFast.packedGroup 6 0x2c8c8378b170cae02ec23d813b08ce062478c8128827701840d68b2b011e1e743868dec82530004210408f817600540008033035a018423d808f14d62cac5918a350cae41bc58b8955031204a42338a950f3e1e72094c47b0312067c0d284670c2e1e5c6b08777022a420c0738b1a811f04ec05d8015000206b40948b6d148e023c551803d076a2d1c04c8f19033e06940978624811f06b40008b6d00c200ec1da8b470132244c59b888116d60f0c0478ab90cf61d643c14129825206b4030803d001a2d92094c1ad00c204a4527803d04423d545b8412980c212ec094413b80c212ec0008033035a29fc53c8129a0fe1e6c3a98394817702ec079803308ad02ee0008033017604a2006c4bb001902ee01880ba825303cc53540bb81e6018425d8033035a29fc53c800d8f3241fa000c00102762c8405d8a95001a03bc51a815b08fe11ec1fa846b117d0036006800100c204ec59080bb152a11f43e087030e1635843c581151fee41d451a41158132025c25e40bb882201840d6813b16562c6c2c790830eee1f1c3898b00801b04ec03081ad165612d4000847b03562a545808659057e003458d8e691af1003609d806100022c040d58a95035a2cac15f818902522b141588ad5017a02dc05d8015034606a40068115162e00ac849837900b61d9c55a8b130eb619ea094c2bf0cb211fc23d80391c72060c381870b0e122c6c6b086e30f4e11cc0948713162e002c53a413b8002018409d83c9148a00c41f78aa10d1e42146c18b530e9a11443ac8dd507520f8459a43ef948a00c40309085210d0f2609d80010b1a0f24833867e87930f24030852f07de28f42908a988a5f00c401d8a1e87df09b4030847d044242147c387530f1210ec30183ef0a421d8454e8a8f0a5e3cb22c6c13b00020f242c68a3d1e760fbe50f806100760884525847d1b0642143a6875314821d643c484511e5a10ec6ea84970bf2180c1f08a2d147219ec5108e1f07de14ba2c6c06100624074290874d210a1d641d4876511462a642c68a9c91473cec5a143c980c206b41e480310a420ed4842908c879306b41e48a4e8ecb2cc479d8a968d1f06b45b28aa1168a00ec1da413b835a1d945b2800101de005401f806102762a8401d9085076a2d4c3478b44827700fc09d4765800200fc3b2813b835603a4833813a8ecb1d940d68aab11460f2454c48a3800203bc00a803f12aa003420e476580c200040778015007e06b408c803b210a088403b83c316e22d641da8b4b0d1f00344aa400180660184535800114ae00ec53b822114fa14847aa8a1a8a4311f480e815b0f0d0ed683b8765073900060199089006601841fe800121061b043a9901d1be6286a019c0610a420ed425a8033006e41f46d087530f3641fc3478b55113b11ac3dfc47b13c51a3e0198061076a12d484c85210f7e227434784111531227601b84b51b421d4c3cd907f0eae1c3484a8b068f7f01841da8033006e12d46d087570f3f1c343e0403380662c5c1da852100c21efc58d90830f3e1dfa3dfc68f164641fc3ce879f8e1a4254580468f88f611444f1403380c20ed423f83cd0ed61e6c83f8b230d82420c58d8411152a00cc580467b88fe11f47d743b5835a2cac29081ad00c212ec01b8b65044242645b88b4d0cf62cfc1da908516b519ee0d680611f0e1d343ac83a90bff37cc52743b588fe11ec26c83e1076a101c4f64521835a148459580370cf62cfc5b281ad00c208847c38b710e9a0f0c3ac868e8a43018425a847f08fa14841e183bf0bfe2c8451a8b13009a0e8c3b1875f0e1a1b043c4802d08fa10ec841860316362bb40ff8f8f04320a7c1578ab50b522b52290c521164e17fe2ff877d87da19f2290c0610a4200dc33d839d0442423c3a6452180c211f43be8a3507822c4c2908b208efb01845548dac8ec32d8c23e9075154d1c161df8b268d8b0d541ce468f8752293a33ec47f08f611f484d89f48cf717fc03084bb213200dc0d6847f08f60efc7c3867d0ea62dc45a5879b20fe0f8433d8b6a8cfb018425d9099006e06b423f847b1f0e08843a98b65168a1e6c83f83e116be19ee22889f68bff018401b9085035a2d6c1ce874d0eb216dc59983bf16b208845a945b79e5e0ea45ac83c31481000623f847d14e64214841800100621de450d875b07820e8c53645218bfe41e479744bd958a424c58b445781ee286a110c47d04410d563628f2e844316dc7c341ad849601840d68a6b212e299a0d6c061035a2c042c1848f0a4106b6030824b06aa00d425e8249212a1c2c3aa867b0b06123c16981ad1f1608820d6c48109060af42938457035a19f44708a948cfb11ec23e819111b2240446d467ba12a1c0c3bb82bd210623842088b1a86ab092c0308583091e0d5415188e116450d562c1848f04920d5433d8197212e29aa33dcb010a433e5c574435586aa2c045338ac109761e7a1aac47b0cb6119c3ce870d057a42544ca8a6a84432b1458b8b0106aa1efa030c06116f2088483643b992c612041dc42218cfa2d4433d8a5300c22de4597822116820ea43b1870d0b063624247822315f9088633d8a530a4201845bc8a1515160f8455f80190efa08845ba467d965e19ec529852100c22de41e587671ac2160c3ad874d07523e245a08c0516e919ee6f9852180c22de4290870514a514862908b75044e) (ReplayFast.packedGroup 6 0x1e1c1cb404f88fa10f4006c47b08fa1e143c487770ea6023c1ff400980120a7c79a4009801201ec02185c91cda01ea004c001207229041cb874d0eee02ec0048a26800b0014085804f00c2034c3ac874d001a29047c48b58801b06b4030804f0a5e042c06987590e9a36842588b63154e0034525406182160014000806101ce2d642098aa681cf013c5268f2e80c3013c030810b00f60e5c3a687590cf63cfc55d404f964200040028b1b0372042c5938f2f0eba1da403d8115000a2c6c07780151fee013c54a869b01cd013e0858b27037a2ad42598039009d06f679f807a82d7151c33184fc82170004085859d037a05ac2bf81bb802a3a74019849f09ae25f40dd866309bd00ce74e84c320a600cc255416b837a05aa0d7c0f300f505ae0b585ff02d62d940d7810a837b042c0b583c307062d9452781af835a0034555410b82d60014085416b835e0f0c274816a835f13a40028001035e2c6c59081b9946a104c0068a94835f001425b816b072a1d343ac877d0b6d05f6017903e82d701ec053868508fe06f40e1868113be0fcc1fa89e510ae05ac2b9410b80f6092c5ad4079849601ea002c079000a2c8203cc00500f6042c3bc875b0cf605f454a8ab5001a28d4797803f01de015403c8b2682fb1de43ad80051e5e07ec593410b800a41c405d810b152904ee52e8a868217000456a80099a7606e477e400588fe11ec23e810b08020ffc0028008821711fc23e87790d821d6c3a983a10746121c7a0408f89163682004c00909163dc41d1407b80f611ac1db807b80f60ac43df407b86ce05f4158810b00f6023c00081af154e04ec5558e010e9a1d6415f8a9707523d5450f42bf82160f8415f41af86ce05f4158810b08fe11f41aa8a9703060f844f5417d857e0fcc1fa82b102160fec1f083b905620e44446836708fa27f44ff817d035e24221dcc47b0306278a158c10b08fe11f41f6867d056227d21c8c10b00f600041dc83910a4e06ec1e48b6b00c22cdc1f08a2312022d821e4c0010216149c0dd8e2d011e11ec23e81931216060c4844391811e01ec01b847b16da2dc41c890a321150ee6085807b000211ec09d8b6d07220f2209dc57f002a04ea1aac07b0962023c01b83551b41042e04783b9079635843a6810b00f50ee61dc836700f6023c23d8b471532064c1e4c4650f361d4c3a543b988d60ede23f847b13ee0fb444e41af811e1a140c98191166e06bc6d7439186ce023c555819316d90d9e000847b082a0d9c1f689e308fa060c4f043678002105415fc47f08fa0afc0c189f4857f11fc23d89f6856311fc23d822107c227dc0c1c9010d16060a110ce13085d086e10d847f08f60fcc35b890113ed086e23f847d07e627d20ddc4c50cd216042a841b9800211fc23d847d082a104c7748d7b141e0fb44f841af811e01ec01b86c48277130c293813b1e3e18643f786630cd5060e34483e880af0f8402b83b880f7023c03d8183035e11fc23d83ed02fa27da0d7ca9508fe11ec1f6890713ee064c2358b2282fb11bc0be81eb035d060e03d8a95011e060c44e8b23032623fa0c1c47700f611ec0f581af02fa278a03fc2bb1e0101ee00084150002023c0dd807f00f62c9c094c4c3124101ee04781bb164601fc0948b2b08fe11f40c18b170372277c4f08227076601ec51a418388fe0f8450a894504362ad2094c0350b06000426281bb164604a458b83e11e3e3f3c26e412987961dbc36a87df160101fe04781bb00fe0f0451a8dad0e0901fe38187071ac2060c58b81291e6e2b141e08a35005a1c1403f8b2b095e0d5c580407f87c200042628a8b06ce3c7c5b0841300fd06ee58980010376130c0fd87630e1a088459582b10afa2c5c2938f1f1526198c33480150cd62a941c8902107c61c7a0fdc47f08fa0ea41d18a35008e01040fd422184423d5451a42218002161c25c8f8f044608645768ab509b6371a0ddcb271e5e1d8c3868221165606ec6d68a3484432c9c797875f0f360ac41108b1685631d743b483ca8443160c2938001098a11ec78f8a930c9a2c8c580819708cd06ee59384af006a013c6c28ab4830711fc84983cd158a092459540d39e5e0ea4525408f94d6023c52b800108f606ec53980d3058e297c755839681a708845368183037629cc0478a57000211fc23d847d072e1d346b08777080a0ffc2008a5f0922002c77e80d307a23ba46bd8a6f07c2283a110c2210eb21d343af86c1011e295c000847b08fa104c53983ff0802122c0028da08443023c52b867b075229646c28a1a8377023c52b81ad882600020c1c08f14ae04a620a80008177165c0818a1c811f29ac0e18681025229e40c1874d0eee41c453980bb14fe023c32e867d07ea0fb44468e5f10ad02ee05d81ad14f902ee05d8a6f0a4e060c3a6877720e229cc53b87530f1229ac23e8061087a29b40ad83e11516286c1e980190782101c1db41ad830629dc3a9878908fa15f421e848f02ba298a0c1c39714d504ee29385470e4504a6535803b0002103c53990710d821d4c8458a7d03760e7453f40bb94d600ec1da8a7f0492296c44a9092811f11ec01d84b7205101861aa8e2e8067149427e400d88fa056c4bb83a88003023c0198031001a00040198061212e2c1a006c061097636843a9879b035a11ec00684630cb62c32019c03314d601840d68b2b0002))) (q (ReplayFast.packedGroup 6 0x86c0f58ee308ee36fc1b0868b081608ec2ce8e33078a0ebc4b381031b4508ee23b8418843708bc1fb821a845f103c6bd82ff081e17cc6bd845f03c2344c0d785ab030608bc11d8283023e066c2e585bb15220cac00a84ab039a1cc2141c973131a27244c3423b9a2606bc025811f12e60dfc4c6421b83c209fc68981af0b56060c1f6821b07f23d6c2f581c9086a10cc1cf83af15ce0ff412182fd045e44b441b823b0e8e1ef44eb89d10cea25ca11dc555035e1bdc3ba83df1ed606fc4258ec91085086e0f08d13035e16ac0c182dd045e086c1988076845f22a445e8fef116d086e13f8423023e07144b980a91319080e45488bd070222da0fdc2dd0462047c45488bb105a1fec45a41e183f607841c18ca483c3265c0e4899b002a11e41c18ebd03c2265c0e4899b002a11d435883ed070619c4455843515ce131a0fdc9970392266c00a83830d7a07862e88dd101d1066e182832d00ed02a619181e10e821ea43a3873d0dee0d740548461089a25b4751819a81530d7419181e10e8a1ee43a387750dba1aa40ee81830846280c4f183ed13ee15541fc85710ae62184275851d1a86390c7b580a91562356483141c58312275450691371caa1d1c3a086f70e7a1ea4502802308c2066c226896d0c62046c2c786610805060e2358182838737d433541bd82b2056c66e41b781da17320dac295223a0a620c6c9e311fe11844f440ff85760af4117405f80720aec51b404981fe0e3428d84b9010e00d40ff8deb1c9a22b478e87030e161c1c06086a31aba42bc369835711be3c0c3198193031a062c32f87e70dba017c02480e4830b1c9416c417d82da017c39a8338829b10cc217814d15cd016e2298459085e016c57340ef847609ba03bcc29036a01dc61880ef0afa06dc0e240ef985e12c40778be100ee30c40388b891f121d5c38682271f1d03be0c2807780ee2e2407781bd185d03be03b8b89036a05f45f080f3184e3bcc10c8c0d06f22b4460b851b11c23c341ad836b10a101de0da817d17c203bc0e18c2f078601da0e1c17d17c200fc79184e90385015e1e0805682fb05f45c48f5502fa2e246138037096e06d41cb8ef311c21ec43a887c5053e08fc60e835701ee167c60b825b1cb212542718665109e175a0bec0a702f9036e06c80da837706ec2df8652836b07ec0da417d97c214dc01a8c291de60e744708015044e08643ab823f185e303438685870986386c613824d101e05f20dac3b1036a06ba0fdcc2d1852092c6188247184e305c01e8362830b092c618417d897200b40be8e39030a30341178c1d09b627720e2c23f11c1070e61487c51de506f601884f7073905f625c817c8373080c3ee868305c106be0d7887111ea232418f81b9106a01b447f83ed106a24343558803120d06e61fc88fe835f0fdc47f41ad8afe03340dd416b8aa613a413689e5128622bc40089c68277105c2d08608822b35ec569410b805e2e32081c0bd008904061628e1c81d31ac473a40e7898619ac28540d380361a5205dc24f003a3812000c0010c9d025e0008d8e811f00046b2407b8002205a03cc0011df5018600086fc80bf00040e2404f80021b0a006c0010f4900261478b6709cd00162618599095500060028009077e136400084c30436142a004c04f0012003481c8b62809f0024522804f000b00240028b34809f013c03d400d96420026047807900be0024006800108fa12fc0308a4b077e130c04b8a2d02ba161c8098033144217e4080909f087d025e04b8061801200340ad8060812f023c03c805f0002292c1df9004811f01e4004800d0076422c047875702b61c342ba8a30811f0024006803b08fa1e1c845408d8132244a03cc07b009e017e0028009001a0e5c3ab870d0aea2c0a006c005162601ec0068a35009f03bc336400d8012056c02f847f009e003458b83e11161017e00483c1146a056c382847d087a41843c6404f8012056c23e90730ed5003683b8079165500260048a95001201ec00680b700f6025c04c8001082620e414f82c716362c5c5628ad50e422c02006c04f0002104c02f8b1b053e0b1c1648ad515da003403d80430206165c05d877f0e4e0a0c16b80e912562ad202fc59100f5013e006807b002a1522006c0051625002600683ed0cfa0022006c47d13c211ec4f184070013001403d8009152e06bc3368009153a001454b847d0a5e013c553800d077e238c21d404f8012287c2978a9d009e017c0af8a8e80bf000423d847d1f121d346a58777080202ec07d8a8d1ebe0b54171813a8067130c019400980f603cc004403389b20232004c0010012130c030803302be01ec002847d072e1d343a98d610eee1e2421d85f9011e2ccc26c83bf00be141c1f98ae6811f001403d847f08f611f420083ff001603ec248858b07a2023c5778af109b20efc02f891c811f01ec00082c91f8e11e4719400980c200cc0af800900f6010c000847f08f611f45ac8af9059210541cb81d10e9a35843bb840107fe02ec00580fb09222b747e383d11dfa35142998b4a8067002400281af01a600cc59d83c1011d00ce0698009035e0f0c01940d3801206bc0028a4b14720efc019c03d000a01ec0008015011e292c51c84d900be24741f38a3d076a293c2bf816b0ca600ca02fc019002a398402f801b0086067c0d28814811f107c03d406188fa) (q (ReplayFast.packedGroup 6 0x37ca023cccf007a00c45db83fb07060f0c6708ceb008e368428c87570fda1b5403d8c85048e25e45fc8cbf06be3ca203dcccf007a1ff42494047999e027425b803d1b421d443d9874f0d7e1d343ac838700622edc5798cdb01520fec2a283c30782321466f8cd90a3642c4265856b0ad21e8c03d84fb008e035c06686b50149035e2a28031176e003c00c801b00aa3f7c521826e819b337c0188f790c1e02963a4880313a9011e66f87ad1afe27e402380a518c502a60188bb701ea0f6c1f083ed19b235fc631901300aa337c4a380a58d6a183a04ec4b7007a36843a887b313ca367c1dd8c8519b6026e1f68544806300c404d8ce1048e321428d8ccf197e00bc4bc87ed13960aec32e8077082a337204dc24b006301945fc809d013600c4066409b8136337c04e857f01ea404c63180651736333c25f88230e061d641198cd91fca036c6bf409d99c2019466789a7173608644bc8bf9005a0e743a887b30eae1b543a687591aba026c66f84b901ea2bcc2c39013077e3364026809d014a0e9424684d1099e3c3429f86a3011e194465f40a599b60f6c095877b0a8a321204ecd61070e00b428c8089015a0eec7a883cd1e520f3c35c80dd0aaa353c1af811d02e6118475d87c2813713a4032830d134d01ee2ed862f0b5a1a84006860a8063333c25f8bb701ea09b406c8eaf000e126c0188b9b20260c32018c0f7176e03641c183f119c2333c01880f317f20e743ab86d51ee602b457a8c8480bb12e466a400585d2001426d805d04260bc4772809b000a136c02e8213028e053c72b826b094244c2002c05d20b201741bb84c300ba001430c9046800b01ec17884df09b607bc00285310e72051c04d805d12ce02a4052407b898607bc26d82f109be374400281cd05da1cc404d807b05d20b2c04e40a99eaa011204ec0270755026e26d805d1cae2b4408281d3039207bc134826b02e2026c77c824d0086259c2e784e48137017456884db1cae09a4135817103de07240e982e9020a084c176824d0086259c16684e480f7136c02e821305da0ba40e4807b0986411c04d84151eb5026e03b82ad0576324a03dc2e909b6017410982ed1a610126024807b1eb6173c20a83c1020501ee03d809b013a104c025409d813601ec04e80a1882a012a04ecd7b08322e0c02483ed00f635ec3ea83af15ce0f040d3409b823201241e080a880f7026c197807a813735ec207848500f6086c198407b80920ebc1f683c107f200541d6838300f6053c7df8d7b1f56104c20784850d121a34148809b03b2035c12682610d39026e0c183ed0706028407e810280f701241e08015075e01ec23b8dbf0d16026c0e6817902f610cc4148f210596040a04dce8b12ce06ca03dc3f9002a01241d683af03c20e0c03d8415082634ec242868b0d121a3421981cd068e009c2ea85c302720c64255839b048101ee02483c1002a0eb40c183ed0706026c2ce840f08561214344868d020617541658fc11e4201ec07e8ea8813701241e083af07da00541d681e103060e0c20c8481013a1a4434b85ef0136073c05080ef0302011407e824706e903f62ea82cb0956159429a40ef821a03ba04dc049013a10b434b8691083212041e083af07da2b9c1fc81e10136045c0cd828d1a822e742d7409b81361a54077c2cb004d026e0ec834904ba026a04ec4190902012400a83ad03c210cc205809d039a03bc2cd8647095617540cd40ef89be0d1c1a4859f11f214b4324409d804e170c08a82ca80f71e8405083d5205602740ec404980f600540d885d50c0e0a0c0e68ec3081205240248ea90539012603d83f9002a06c42ea8607085e1a5c3488221082a11dc85482831d8607840c183ed070603bc0d79057002a181c14f842f0d2e1a44110848108be073409e85ab07ee0fb41c18423009214d41169067038a03f401c8203030a049c6018d171a22343c0be8c72830b32ac6508ca317e2316c0bec4b9103d049e0d78597030a2abc1b8877f0dca1c9c09382850666085450689f910ca14444df80c302f908560b68d3f1416281c4fd88670d4e18dc1754203839a096c10a4049835e415c00a86070a260a7c110845f0be60fb41c18423078e15141ea834b0102238414f81c500922fbc5f882a917fd012607e829f0b5606440248cf5032200e47268f1d0e2e22b41a186a302b6197c3f386dd0e7a350c72789f68093345458e8d1b0092323a0e2cbe5189225a47a48e36836301ec110819b882a11dc117407b85060fe400a8ec308120fdc0f083ed0826103c7ad807b1c66066c1e2806503f6153c0d7407b8826103c14181cd03623d6c1fc8ec30faa06bc03d85cd07ae0ec203dc40f090a1a7c7ad842303c2104c14181cd036206bc0c183fd1d861f5410181c507ee44b41f688370aaa0fe403783c509d208ec6da8ea910a2275c4e8899901860d0c0b7807a850710c421a840f217908ee00a85d50c0e104c05440ef9baa2f6a054c01507ee040c2e185d503060fb41c183f9015211dc6df8b1f165a1a24346899b095603bc29a40a983c2040c2e783f7035e02a42ea823b1af617cc671832f0a122e72054c93d12a221fc05489528477040c2e78711053e07840c183fd081e080c242821b200e01dc0ca8e0e84371a3434480150b9e170c2ea818307da0e0c162832f14663b0c2da8559158643e4126410383c2) (ReplayFast.packedGroup 6 0x9e2e786130092130c80982f9028e052c696861901ce3f1400e8673067a09bc05a81bb049900763098049098602fc013801d202634b417c81d304ce08dc080401d8986012405f801d004f02ec1318f12803b02fc07e80490c2605b4261824f003a13fc05585cf09fa01241028e7f0c3236fc2c8802681fb02fc07e83830b3e07c412640fd80920e0c30982f504c617141264027804e06cc06b40bf849e007402480bf01fa34bc08140fd9eaa03f2081c1c509f903f62618613049e007405f84ff015609a430c80fd04c6171482c8d8d09fa166400d8641053a103482c8d41009217e42e782ff00620474081807702b614f465e8cbb1bfe324a081cebd0452132207ec0bf0092130c309824f003a13fc05586190b9e03f47cd81c505fe3c142b18fa9006204740e581d30206214c0b981c31e2e075a0e1c07702b6035a0b9c40f0909040e1df9040817f130c1349013017e07cc1fd41018b9e19ca05fc0490c32184c44b8ee7009237cc05f84c30a1609a480981c3120620bc5bd887481930b1c7a340ab8b7202ec280404982060054024861d0986082413680f70202386c28484d709b20cc414f82c9065e05cc0648147016a011431180aa8413161c81a82c9058a005430e84c31c3614247e184d707ae0cbc137817303a62ca41338239008a0bea081d005077e401430e82fd09d20fdc1fc83ed02060cba087d13322ba457c6ee83ed22a5012681a861d126e0b240f590ab08ee012486d810e83df3e8c18241298aaa04a2080c1011ff104a63538572823b2ec405f8383177a0e5c3a887b311c204745be8247175e2e8415d851b00ee15b420a8bb8823b02fc470829f007a0e0c5de83970eae1c3436a874d0eee35743a884b7023a04a45d08baf0f622e9c2cf8efd03e238cc20a8e86825304643d985ab1ee63c0c6cf90b106ae237c0ef86a306661be477e8ba7082610145da411d80ee15d45d740bf9452130c2748bb1006206ec5de84b70b0e404c5ca82b90c3204a40738bb30c5a27941ca85c70e9a27a43ac86a31b6635fc213811c812b091c5d0405d897e0172002c4c10cf2082424c8479000a07bc166871b05a60bb405f85870982082424b809483df001426086790412125c23c8a3f05a20ba42c38095017f09a412d824d0086120c41940959cae3f6413240058982082424b8005012a395c00c8587048a0992002c499041211e400280bf05350016260854308f21f34134825b049a001479e9058812b130433c848305d2130412d824d0412136c02c8479017e02540ec84710cf1001624c849703de0bdc002887d1fb60b7205fc4c10026008400d8e5715a209a405f824c841313044ba42059a5e380a101c06904ed07ce11b8562837715fc0dd41d1858a16a20e7c03102b2047c7bf8bd0838f21b44398868838b157c87b85611f3505b6007801904123992030c0e50db6018204bc16d0c66025a0d9cd05200d06c638d829683370a7c46e41858c4e262a0c0c32109e60dbc1c286830fb505f62ad863f0c561574448417b8bda173c1938ee482f31f54197803082e709442f8417183e606ac770402386be008a0b5c0150e1d053e1fc816a821700f40854149804209e209ec579088504ae1028310800315ac0004121802a0c72059c29f0165045e420892281eb08b440c40d7822e22f409581af115239543a087a90e7e374c1ae814f105a052409e82fd022a22e435180f50b56035c32f88b70c660484450414f87f222ba0a4c8af029e0fe40a4882c829f1c4409e4149822e22f409581af115e117c4548e550e8e1dd423088b7027a0bf408a88b90fee1ad42c283ed1eb6184445a81c7093e390c1e3845c8243045445c8b5d1f06048209ec13d07da22ba09ec117117a04ac0d788a91caa1d1c3ba86dd115e0fe482b882d022a22e445a80c31bba3dac1cf8eb8825722bc08a88b910fe22a477183f907da22ec388882d206e22d2093c2fd01e9045e45781170e22045445c887f117613cc45483f9105a0fb47524121845a37bc4414117822e22ba08ec555011d045e2e381f50fee209a08ac3f7115d0436036880280fb09b41fb807c81db03b419a410580ee0aec66240ab81564462081cec3217503f62dd81f081eb1c446e0889881df08dc12640d783ce035a06dced1046e221206bc6a50fd2377a067cd490056033c1d9843707d5033602582b50f9d02a602582b51fe102762bb8e1a802f2e5c11182fd222e136c00a80cd0986005c5e68df7053e0ad4150804b1752167c77e8d3b05de027425586470c6a02a200bc4c309b615fc6b9880b002e13f2066c223179e0adc6fb40a989b6130c00a859f095609c425c8ef91b9213f45e486471dfa390402580fb056a0574443812111121cbc449409d89b6130c00a859f0956144c17e8697042202ec29683770a561ebc1bd8ba3001e2f145e48bc7066639dc048824d046a074438c804b0dc60ad401c8a8480f73d8c6e58396808f1a2c34886971da619ba018c031176e01ec076824b19c212e40238567199e00f42c38f3f019901ee0188bb701ee32fc05480470ace027403d824919c212e45fc8035019a00c44988bb6819b337c6318f79111613e2054c031176e01044bc80a5857601da04ec0311eaa2eda03dc031176e03dc642807b013a160c023409d97f2338428d803502aa333a03dc567008f00c45db804707da)))) (q (q (ReplayFast.packedGroup 6 0xe0c4a140b9808a0e0c41f40998282178c006859505bd023e0d580ec80d301a401b809921c2023a04cc0a704020934116825b12be011443180c104aa1c7436e80e503c6035a047c5890af600e45e187d102aa445c28c851b178a2e8c7e58a8904b607046de4069a07200e6079808f179600e405380ff198603c4685807b1a0e33cc01b8387013202b40348e0111c203743a687570ea2358436a87b3018a33f40448b4f079a3ca47a886b90aaa03ac05c40c581e209342358a88815b011442b409999e600e407f8cc301e2342c70087510f661d5c36a874d1ac22384779808f179601ec01b8387013233f40448b4f079a3ca40568f510aaa077c0348d4f0d721f0c37b80b8813303fc6618cf31de601ec683808f20220f145e98dd7031e1044494408f81fe0f5c661407b811e012c67980991de640440628c8d214203dc03d8d0c81ef33cc01c80ff198603c468580991de640440628c8d1c021d443d9825b008a3a5c710407b99f633cc07f8cc31dde340464e807b082633fa062c099011e012c01c80ff198603c46858cf31de640445e58037096e0e1c04387e31012343471b8eef193a38047578d9904061d3204cc08f01ee012a047c45f01fe330c0788d0b007233cc01b84b7014e2c243ca8e010eae1b9436a8811125e1f9400580850106048c0f1806d01ca1b5c6808151009d00e6600808f0132031422a80ff19860114048804b00723e4c0788d0b19e6091c646839d17ba3e94470864d1a1a0a7c611861b1ca63d1c6e684a50aee0f6c67d904918dd031602280ff1986023c04880c519e6106412388e11de60a7c61181d10f5e023480840c581fe330c0478045012203f4686409182e23c62047ccf3048e03fc66180f11a160314025808f007633f464680911f4a34341ce88e117ba2d3c3a6840f055a1a8c6ae8d6119fe26cc3e48f2b0896112419b87331b89031607f8cc3008a05c483390cc811f341c64680ff198603c46858cfd161200ec1ce874d0ea235843d98f591e56111c2228d5d012212dc28c8b4f1ea226cc3e485550caa03146a7808f0f861eec3ba8dd30e5a1b7c12c8edd0b260e2207fc0ff009634040ae80d681ff03dc17e911701e503de07b8cf281fb012c7d28cf281f30b34300818481ef3bcc6c283d7221103ce7798cf281d71bd46a740e78d523ddc40180c112b902fe0d2819f036d02a60e390ff05e502961848144804302a415980a48023008400880be81b3085c5cf40d385fa189c16e40cb9c020e645be40c79a5a04aa04fc0d7023e06ba022c04504d203cc1fc83f501ee09b406b895b13be271c4f280c503ca250c0658e490fd613cc27484f1128e1d0c3a3873f04861bac3ba8dd313c239446f1825721f6050c100832501220dcc885821f02c2062c497405b889e17b400e8ee4808b09a40f683f907ea027c06980d9029e16f402283291f423b0c459833f109101160f6809f1eb609b41fc80d920f6034c2f583f5029a053c2de805b093a450c02480f1064e265c0f680f3082203dc02283f512c609a43258ad9018e08f4168824d07260cec31440d9813e07b47ad80d32122103c6bd85de81a7027c2a68ee31c6209a41fc83f501ae06bc4ad89df138e27844f489e3018a455a065c26d01ae250c4ad89c713ca155c400409f86620cbc13480cb01a6027c16185b51d3e0fe413483f501b1027e1fa83f904d20cc406980cb065e027c16285b51d3e0366437826d22ba457c4a38911207636ba069c3f901e60cc414f826d0a1e03c41fa80d9049a15144a388e6819703cc4228330813f03c404f8330819320740bb81d8816b0b8c0698a608143021c756877a80bb042c0ff403382e23f1a013c0ff00960b047d6401d80660a7c02484c3003a161c70d80a11f56009c05a83831eaa0324209840f0faa047402e807702b603ac3648c6118be065409240c9803a161c05080fd016900ce05a80a1003a161c019840903c238ca050c01d016a009c274858701ae03e41fc83ed02be454c8af9133209e4572013c4c3003a161c70d80331eaa02d41c180490062009c0508b9b019631ec01780c90e161b34039815911e202d47aa8383009200c401385870986007470d80330142032c1598d5281972f4415988e081930acc0178d5103fa346a050cbc918f6340c67884b70dfe0282013c049006202d41c18f55003a161c01984c31c36009c5e48c6d1a0633c467c8c7b043a134c25b83990fe21d343ab8d4b0e1a3b2c18181f8804f0124018801d162a012401884c3003a009c06480ca804f0124261801d0b0e386c018801501ce009c28f8178804f130c024801d006200542c38e1b01ce02d41c18f5509d22e6c16584191e423eac5bb90ab006223b4288886b0c7a2c442fa81cf004e197447e40fd8be63be207cc3f9021d03ae63281d519cd039e7a38a7b03dd032e2c3801d0092130c09587d4817f08e452140b5803a24da00cc01900222e02055c41500ed00762c3801c804f05740de8bd8803b184c0248ee7003a009c6b1826f015602d42e7804901ee047406c841b18be3e7465c40b5804e0c02055c01d04de03dc01386130c32012426180ab1fa2142c07391431b7a136431f85cf01f203ac8818a1107b2032c8b080d70a5210540d940ab802a00741378027098613fc697817f09fa02ac2e788f881570d141f8813c804f007401383f904dd) (q (ReplayFast.packedGroup 6 0x3d2a012cbb1004a2ef407c88e0804b009401b8bb9007a005c32e8bdd012900de027803d177e0e5c3ab870d1c72005a012c017096e032c3ab870d16fa00dc29180251c7201a2027c11d17762ec420a8077002e0aec79a402596fa00942b38201176200dc25b8da10e9a1d5c6ae86d5009e01145d0404f8ef60d4c40d80c10da2077c24440259762005c01290c51b3a2ee45df88e1057602aa012cbb10cce1ed2011c22718e9007e06b89c7004a044407b89c7127a008c4e789d5003e013a012c023139e03dc49e80251dc6275400f8e9313a5009609381af01ee21dc4e6893d00da078c6a189c713ae03dc43b89cd0186008c4e78143127a01b40f1880d0db21b5c36e86eb0e561dc43e18e3b02ce035408d89d512e60fdc0bd89d304fe03f44cc85551c863b5c27684f106e2179404c8ebf0a32025c3804023938e008c6bd83fd1d860e7c1f689cd004a06bc07b818303c227444eb844d0f261dcc7b5804f87ee274a012cee313aa035c07b8e9313a624f401288788047266407b893d0306035c05c889903c605040678023009e037c4ac80e10dae23ec39689d713a206bc043822d046e39bc4cf40e181ee02e406b81e31a8621e206fc0c101ca1b6436b872b1ba606e2027c183017203dc06b81e3014e037c36b8999127a22640678023028227441b88877139a030c027816f02ea06bc4cf81eb08ee3b0206fc0e101ed021e0b7899906e203dc3c7804f1c9e030c1e390271399008e4eb814101ee078c0c183710232058437386e90dda374c39486f30db606e44ac80870046029c4b980df026e06fc0d7884d0331033e0f089c6810f03dc0f1811902c21b9c3c7818313a2275c0118973026e04e409881af109a20740b78e23089a393c027899f07fa0f1c061823d019e2732011c6ef0fb21bb43dc86e90de6060c4e88023035e3a4c77189d301fe2752039c51b010e00b403984ad0d8e1b2c6ae87a306ae09f44d940fd81ee274c49e802501fa2754099827e81fb035c07e80f7017241144e940fd9e8603f4086894e824f0c545638126826704442e384a31ffd02f605e8132823b012408e4111870605aa07cc29f001103560ee8fa681a709ec28640b986d603da03dc2cd0013002405c858301e20e0c03d8ee50bd2403a03dc0090b060e0c2874009870602e4078807b049234c407c81f5001102e60fa85831e1e13142c180f10ca63c7c7758383032a090c05c80d501b902e62c1812a80f701ec05c829911f2169c2c186210ca502e605c8111003601ec2c181a504260834705897c80f70e0c07881b3089e01ec0f5818701a609242c181450ca6271414d8b5d031a120c0d541458366061c078844f01a6051431c8620828b061c2c181ad0289034e2cf8ecd04a6127c0a2407b81e206cc227807b0b3e265c766407b80f603c46f981b3089e160c069823f022e25fc5dd407b830e0bb42c1899712fa194c03d8059102501ee2c180f1132e25f40d9844f030e0bb41778ebd1b9e0164131842909be12042c180f10356344c4a3807a836703c402d893a835b082c09541ab8546262c41286991a56180c69240158ac2005209ec5eb0279069614a829700362a6a07fc31b09e61ab43418292802b00541de4045808a03fa048c0450121032600a80c8822f011408b40cf802a033a0d0c0152169067e02281fa832b01140d6418f802a259a0c5c0450991061e022883e80df01140374185808a08c20bfc0450e2905f60228b2882f301143224177808a061a0b9c0451db5057e022839a82bb01140d0415b808a370a0acc045106105560228e10829f0114899414d802a34ba0a5c0151fb5051e0228e60828b00547dc413d802a0e4a095c04504dd00ae00a802a824b011441d4115808a211a087c04510c9042e022885e8207011442140fd808a218a07bc04510a103d6022886681b3089c6764005803a0012034cb9d003a31a406c8bbe802f2f0400b8b7f01ee03f488b901101e22f3403480f7222e03c45e69011002e2dfc022856701ea03fc5d140fd802e03dc01c80fd0e161d545bf80372115005e00b80f7020640446fb8247053e2f24080804b055a2ea46eb87af17860f142e08bc7084a2782080c0450201005e5d7801702073bcc5e040f781ee040c5e0804500922f3c7d288e100960a7c0804103820603de5d78017021603da081c10f16fe2f0407880490b0e2f345e78e011f4a23843a6804b055e12846ae81031751043e0878bc1008a1414264826f04b63bcc092854a821f2f0408a801d179e24dc092810f175d04965bf801d179e00f42fc804501e23c245e68811094e09344708ba904b606740134115803a2f3c01e89370bf2043c5d784a71752238414f82c1009605c40218f1a821f005c3fa410b8fea2f02081c2c31e0e0ccc46f819d174504060b890cc81ff096c13740fd896636b47c78b7e81ef00745e740eb86260c5c4a840e7938e039c17e83f3015a03dc05683f3008a3a4c03780e705fa03f42f6832701fe0df43a386dd1b8603aa07fc58302fa1f2a07ec58301ce329419840f7808a370c079c9df224e27a2075cd4313bd039e1f980eb0bf2229c022803109c209ac07b8dc301cd03ae4f380eb0d66429a075c5ed114e17dc1f980eb01e600c44f08439022903de415843910b103ce022895110b627cc49f912713dd03ae348858301d1037602283fa818b) (ReplayFast.packedGroup 6 0x1e42008c01d078604cc1c1802b0022019a042c0db0041019e44c80848023007487b80110042024c0b980948057007487b802109fe140c2f6802b0132023c033409b813e024c010801d007a43dc48d801100b2042404d82950bda04d4732409f812600841c1822920a1026e09b8092812b007402c8067803a43dc01e80950706019c35a85a2812b0e0c04d824c81270074029401180220082045c247031e06d4023816c810b009434380a281071a4c8714005800a2172039c237004101c6534802080db15546a740678a06052c05d8e6680c341440104059859a34c40004055856a012a029c23f05a60002016c0d1031e04b2000c973005a0154355810301ae000400386e10fd60d62016c74701ae00b47e6898b0e8a1ee43ba810300aa25ec029898301263dac0948065100d014e1f6897a805b001c4c6805512f60fb402c8982801b17ec006400192f60fb4003898d130601844c586a500a6062408181e706da030c02a855503ee1474370836f0e8e1cfc3a286dd0eea1ee46a18e511ed604a4016804d01c63ca426586cf0eb20e9c2ee80010de1018635281031306030c02c80710616025a02cc5f9062a0162029c983000e26341a886a50206030c00380530a7a0c2c48f405982061a943eb8ddd1006201406b806d00ad014e0f58dbf08ee1a2402940578186155435581e706da1d1c39f87450dba1dd43dc8d4307be3b5c03384cb0a7614e475a84fb0c5e1eac00687590bc20e9a029ceb71c1100f6701801d206500ee3eb87470eea390c28c802d1bba179c265804d095e030c39f872d014220f46aa8073027e263c1ee400380060092018c025000637ca015c1d300b20be2005c5551291001e00585d30b8e0b74015899703b607841f6800b0b8e174c2d584790c9a06bc00f80d7000e1d0c37587d3006200ec02b8a0100a6261401e860d013e13bc08940578de2050c02b810f07ba27e201ec05313ea179c085403b81ae02540b24031800e1d1c36e80d722a6053c0458d4302a60f72015c00b005637cc2e985c705ba00f2015c7f3001711d47ff86b10706017c236856f1d063b7c242813b03920d02003c5b32012015a001c0ab0706000c08280ac8007001c0328003072e1d5c38680ab00ee15d41d58039003a08fa003c065000612fc1cb874f0d7e001c01587510f661d5c38680ab00ee15d401887c10a8214fc030848d0a2a145c27a85fd0c0a2b94005800d03261f82003c065007613cc27683c10056019400183970eae1c3405580770aea1d4c3c4874d0eb212fc01888e100c232ec0038cbd00ca000c0558077072e1d5c38687c10aea331c032800311c20e5c3ab870d015601dc2ba8031081e0334572800a800f1104212811f074e001c4974061815601dc0328003072e1d5c386857517e900ee0328ef30005002e01d84b71b421d5c36a86e500ca24bc057800b010a020c091815702a20182055c06500060e0c1cb87530f3602ac056c06511c2000a055c29f095205e40c482730d0e11a415140a7864610e40a186f11db2365c0b140a381ae03d40368952808301040d640458082011204ec04113c9026602080c6812f01044a740958082067a049c0410309023e020817c811b010448c408b80824572043c041226901fe02084a080fb010447640718082223a02fc04101b9015e0208a0880ab01044c44053808227fa01fc04101390086020812a80330b8c0d24013849611d40998fff194a3a1c00c8013007e010c72083310042072c4cb40199ffe11d47438ca508f204cc59c8acb0b2239040498019066200860208fff003a03a431d85d108ea19dc65286b10266008416e817d004a116c1e28116809f0a9c0454041809e014c2c3804105fa160c1f983f700aa007c89180f3015901561fb8053009e02b41f9804105fa160c00f89df1006329416d405380820ca41fb80e6809f0fdc0ad404180fa329a01ec15b004900de4528016806b005c11380388057009403e8025003239fc79f8db100a601440f5882102fa1a34242400380063d540124003804a000c0c480ed17ee00ac03b8191197100ae0128003031203b45fb80350056334201ac27500e233540768bf71972361426a8f8f0e121e9c20a841119ae26b435d8ccc8057065c65c4003804a09d40158bf71972000c04780ed00ee06a40d182bb0c2e063c79f80fb09aa35da001ccb9048e320c0388cd504ea334c668865d0006325479f8c6109aa133401a808d199203b405f80770576083c7dd81690666333438182071e4100d665c8cd519a21974665838b00be35b44688da900ee1edc199858b1dfa1c340cd8280805700940388cd504ea00d401b8cd1007a32e432e804100562acc6654041804a01c466a865d006a09d46698f8f11a61c2c38487070da61cec3d980b1218a020c2b58e4506d20d9415d89ad054e0ccc03b8efd192900ae051827509aa015412d8e591dfe3d8427183330292083c015804100ed00f60538071049900de01b815d035d00de669807119aa00f43b7876300ee029c01b83c11992013c1ed824d006a151465c8ccb1e7201fa027ccd3099600c403b83a1079a108c2128ccb199a11442078b7719ae189c1678dfc807b01dc386807f197100de0188077197200d4053807119aa09d4669807f049a1c0c38587070eb2358436987b314e2332c02b854508e633241ed8ccd0996))) (q (q (ReplayFast.packedGroup 5 0x360bb800d1ae244c2007c02100220074169829f005600c4007804700fe06c411b818b007616c482c403180560084001801f0022007414f893701a604cc01e81b11236225c4f4802502fe0d741d5402b8016004400e82d3053e0a1c019800f008e00c4002802a8063007c00180308067004402d8936806300c41118177075500c600b88c30049004601880110066002a01ac003006900ce00080f10042000c19482e320220aec30a805102123bf401980ee80a3000c0284031801600c400882c500420cbc89f8fb705860b144e2841d0c863c847c18ed1010a10340e68dd7208100c6008829f05c6008e47080228023008401880110212002402b8efd046e09340458fc680af000400f80030c4e03ac012800b222e0af406c4055833a00cc126402380aa0864011405580062e62028c067044e1fe2026c00317aa086463b404b800631aa01dc00b0057238401540118006000400880770576069a018c00b002b419c00a402b8006443c6f08f80802b000c041401185660152001c0030015003600f815900fa00ac046904e8007000c14f88e1001a36140088021007600346b580511b0a37cc032825f003e0f5c038803109aa003c02381e9069e02a2008cf55188d0036001800d07ae0b4a006c011001a4504001829f1be60e0c00e804b09aa24e46038015058a0f9400e8beb1c6e1c2c3718db8809737cc00680450315004683380038002019400882b3000500466f981550096361480a83d700224422025c00100ca012c15a8002807737cc0c5800d801a0194001cdf307ae000a00acf151a3900367aa82251cfe3cfc02880390566000417e801f0042023c190831f060e1a5c00a816d1135002e0068ee3000e254c00f80d7001a049402681af0bf2250c04b83ed001600ea026c01f009a0d740d7404d800e254a01dc0970ffe079472383ed00ae2522006c125001a11dc06b8951001a250c0038e2d0d120fb4010824f1236254c00f809720161d143dc87470eea1b7439f832303ca1cb404b801f0d561ffc4a49145126a030c2aa8e431a8601b476b851d00f2022428c84ef0076176c72d876c801b250c003895301ae007c4a881af012e402c3a287b90e8e1dd436e87430f020794355835d0ffe0fb44a485551c863dac6a1806d1dae147400680890a32132c026806b09de25340538183129500363a087a90e7e0db4318800d12d9015e02b8dae80e70c240528ef70fad019e6098219171d011e09b80118706003c00e8011003a04bc000807f016634c4126804704522b6a008c00f00b201fc0398f06801f007428183830042026c01e90f700221ad40d08737012a003c0af402b937a) (ReplayFast.packedGroup 4 0x7c03782db010e060489b40138b62091c000800705a2010c090801311c202342ec40178012002c1268045004601240018a1712e207fc3858755002e1c243d388e1008a001c0018bab009a01d45eb40178006005c025901d1f59003680f80208013002c0038003053e0034080801b0092002401b821900c21aba00dc00d006a002414f8101049a007c0108331069a0d6c11b85c7137100360038029001a01241138c22801f088c00740198006089411380248023000c00b82b30049003e1538c96801b001c001801705760a9c5c34009800e0af40274007800e0004008801d0042002c004893700fe003412d803f00a6011c0cd887b03150036007800a8013001c0088021001e00340088021000e0024828801d00a60424462400f800e00440048001003a003c00c810900a900660018026801f000c2a582bd00d100362bb801910aa05344994007801e001c19780030022007400780f112e20a7c161805d0e121e9c00580210bf2187c00684ff11c2006c13185bd029a02d200dc00300962f5c083804c801b003c003801105860084006826309b641646c6801b0b490036008800f000e007416180211b6e07cc02f400780220074007829f0586002c010828905160a1c17382e505c60c9c47080070096000c49b800d017a00b40f580630191)) (q (ReplayFast.packedGroup 3 0x160028003000e007402c40058016000400a8003801200040058017048e0014006801f02660c9c1238007000608046a0801302e202f405b8b6705a204f40248035078a02744f483511322227c08a80731355004e00185b120b20c3c4888034800b005c123800900160014006c0230092001c00188e100962eac0268bd705560e3a002c0030012005c0028001016e02f4010800d065e098402081eb0df500161008017048e0024000800b05fa001c2d8801f0042004c12784e900920014168897105b6010c048814700de0484040822b11c200bc0bb8cf503fe32241528de8802700240008017001600d400985d30b56) (ReplayFast.packedGroup 1 0xc0788007000a000400e807a800b03e400140018002000c07880150189000e0028003000e002400e8d308013002c0028003000e0064008800f0071))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok22749 : (runProg 6 (evenMask 217) (s22749,get4 s22749 0) p22749).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.H3 := by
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
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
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
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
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
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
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
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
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
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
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
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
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
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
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
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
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
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z739 := (m.upC 14 0 [6, 46] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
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
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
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
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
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
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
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
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1307 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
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
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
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
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1619 := (m.upC 31 0 [29, 27, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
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
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2371 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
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
  have Z2529 := (m.upC 48 1 [49, 16] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2533 := (m.upC 48 1 [50, 16] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2536 := (m.upC 48 1 [52, 16] (by decide))
  have Z2538 := (m.upC 48 1 [56, 16] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2550 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2608 := (m.upC 50 0 [48, 58, 34] (by decide))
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
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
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
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3011 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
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
  have Z3071 := (m.sepC 59 (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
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
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3190 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3191 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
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
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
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
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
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
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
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
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4218 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4219 := (m.poolC true [19, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4387 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4434 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4618 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 28, 42] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5875 := (m.poolC false [3] [30, 46] 1 0 (by decide))
  have Z5879 := (m.poolC false [5] [30, 46] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5943 := (m.poolC false [51] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5967 := (m.poolC false [3, 18] [46] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5979 := (m.poolC false [3, 24] [46] 0 0 (by decide))
  have Z5981 := (m.poolC false [3, 27] [30] 0 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5983 := (m.poolC false [3, 27] [46] 0 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5987 := (m.poolC false [3, 29] [46] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6010 := (m.poolC false [3, 43] [30] 1 0 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6039 := (m.poolC false [5, 18] [46] 0 0 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6051 := (m.poolC false [5, 24] [46] 0 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6055 := (m.poolC false [5, 27] [46] 0 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6107 := (m.poolC false [9, 18] [46] 0 0 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6119 := (m.poolC false [9, 24] [46] 0 0 (by decide))
  have Z6123 := (m.poolC false [9, 27] [46] 0 0 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6279 := (m.poolC false [18, 45] [46] 0 0 (by decide))
  have Z6283 := (m.poolC false [18, 51] [46] 0 0 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6291 := (m.poolC false [18, 57] [46] 0 0 (by decide))
  have Z6307 := (m.poolC false [20, 29] [46] 0 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6347 := (m.poolC false [20, 57] [46] 0 0 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6439 := (m.poolC false [24, 51] [46] 0 0 (by decide))
  have Z6445 := (m.poolC false [24, 57] [30] 0 0 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6447 := (m.poolC false [24, 57] [46] 0 0 (by decide))
  have Z6449 := (m.poolC false [27, 29] [30] 0 0 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6451 := (m.poolC false [27, 29] [46] 0 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6459 := (m.poolC false [27, 34] [46] 0 0 (by decide))
  have Z6463 := (m.poolC false [27, 36] [46] 0 0 (by decide))
  have Z6473 := (m.poolC false [27, 43] [30] 0 0 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6491 := (m.poolC false [27, 57] [46] 0 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6499 := (m.poolC false [29, 34] [46] 0 0 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6521 := (m.poolC false [29, 51] [30] 0 0 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6531 := (m.poolC false [29, 57] [46] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6549 := (m.poolC false [33, 43] [30] 0 0 (by decide))
  have Z6550 := (m.poolC false [33, 43] [30] 1 0 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6678 := (m.poolC false [43, 51] [30] 1 0 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [20, 29, 36] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  intro h18 h36 h38 h76 h82 h84 h86 h88 h94 h96 h98 h102 h104 h106 h108 h112
  have u18 := posOk (f:=f) (i:=18) ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mpr h18)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u22 := (R u86 Z1076 86)
  have u24 := (R u88 Z1182 88)
  have u40 := (R u104 Z2030 104)
  have u42 := (R u106 Z2136 106)
  have u48 := (R u112 Z2454 112)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u17 := (R u49 (R u18 (R u1 Z821 1) 18) 49)
  have u111 := (R u127 (R u112 (R u79 Z2437 79) 112) 127)
  have good : Claims4 f s22749 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R (R Z4220 u38 38) u84 84) u102 102),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z917,(R (R Z5805 u38 38) u102 102),Z917,Z917⟩,⟨(R Z2105 u42 42),(R Z6989 u94 94),(R Z2105 u42 42),(R Z2105 u42 42)⟩,Z3086⟩,⟨⟨Z194,(R (R Z4935 u76 76) u84 84),Z194,Z194⟩,⟨(R Z1257 u17 17),Z6098,(R Z1257 u17 17),(R Z1257 u17 17)⟩,⟨(R u112 (R u104 Z2494 104) 112),Z7422,(R u112 (R u104 Z2494 104) 112),(R u112 (R u104 Z2494 104) 112)⟩,(R u63 Z3235 63)⟩,⟨⟨(R u1 Z424 1),(R Z5151 u36 36),(R u1 Z424 1),(R u1 Z424 1)⟩,⟨Z1396,(R (R Z6495 u94 94) u98 98),Z1396,Z1396⟩,⟨Z2684,(R (R Z7724 u94 94) u108 108),Z2684,Z2684⟩,Z3467⟩,⟨⟨(R u79 Z658 79),(R Z5550 u36 36),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1629,(R Z6721 u98 98),Z1629,Z1629⟩,(R u104 Z2899 104),Z3719⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z4614 u38 38) u102 102),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z980,Z5967,Z980,Z980⟩,⟨(R (R u106 (R Z2188 u98 98) 106) u108 108),(R Z7097 u98 98),(R (R u106 (R Z2188 u98 98) 106) u108 108),(R (R u106 (R Z2188 u98 98) 106) u108 108)⟩,(R Z3118 u108 108)⟩,⟨⟨(R u65 Z238 65),(R (R (R Z4993 u38 38) u76 76) u102 102),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R u18 Z1290 18),(R Z6151 u108 108),(R u18 Z1290 18),(R u18 Z1290 18)⟩,⟨(R u113 Z2531 113),(R Z7588 u98 98),(R u113 Z2531 113),(R u113 Z2531 113)⟩,(R u63 Z3265 63)⟩,⟨⟨Z480,(R (R Z5224 u84 84) u96 96),Z480,Z480⟩,⟨Z1412,(R (R Z6551 u98 98) u108 108),Z1412,Z1412⟩,⟨(R u49 Z2719 49),(R Z7768 u98 98),(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3557⟩,⟨⟨Z704,(R Z5655 u96 96),Z704,Z704⟩,⟨(R Z1786 u36 36),Z6781,(R Z1786 u36 36),(R Z1786 u36 36)⟩,(R u113 Z2952 113),Z3763⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4816 u36 36),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u86 Z1059 86),Z6007,(R u86 Z1059 86),(R u86 Z1059 86)⟩,⟨(R (R Z2266 u36 36) u42 42),(R Z7127 u94 94),(R (R Z2266 u36 36) u42 42),(R (R Z2266 u36 36) u42 42)⟩,(R u127 Z3162 127)⟩,⟨⟨(R u15 Z308 15),(R Z5059 u84 84),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R u18 Z1308 18),(R Z6307 u94 94),(R u18 Z1308 18),(R u18 Z1308 18)⟩,⟨(R u113 Z2568 113),(R Z7639 u94 94),(R u113 Z2568 113),(R u113 Z2568 113)⟩,Z3324⟩,⟨⟨(R u15 Z518 15),(R (R Z5267 u84 84) u96 96),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1493,Z6599,Z1493,Z1493⟩,(R (R Z2777 u22 22) u38 38),Z3615⟩,⟨⟨(R u15 Z735 15),Z5705,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R u104 Z1851 104),(R (R Z6829 u94 94) u98 98),(R u104 Z1851 104),(R u104 Z1851 104)⟩,Z2998,Z3830⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z4871 u38 38) u102 102),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u88 Z1161 88),Z6054,(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨Z2358,(R Z7333 u98 98),Z2358,Z2358⟩,Z3201⟩,⟨⟨(R (R Z376 u24 24) u40 40),Z5115,(R (R Z376 u24 24) u40 40),(R (R Z376 u24 24) u40 40)⟩,⟨Z1366,Z6446,Z1366,Z1366⟩,⟨(R u113 Z2634 113),(R Z7680 u108 108),(R u113 Z2634 113),(R u113 Z2634 113)⟩,Z3417⟩,⟨⟨Z586,(R Z5510 u96 96),Z586,Z586⟩,⟨(R Z1521 u22 22),(R Z6678 u108 108),(R Z1521 u22 22),(R Z1521 u22 22)⟩,(R u127 Z2850 127),Z3649⟩,⟨⟨(R u15 Z761 15),(R (R (R Z5755 u36 36) u38 38) u102 102),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R u104 Z2004 104),Z6889,(R u104 Z2004 104),(R u104 Z2004 104)⟩,(R u63 Z3030 63),Z3873⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R (R Z4478 u38 38) u102 102),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z960,(R (R Z5814 u38 38) u102 102),Z960,Z960⟩,⟨(R u106 Z2112 106),(R Z7028 u108 108),(R u106 Z2112 106),(R u106 Z2112 106)⟩,Z3093⟩,⟨⟨(R u1 Z201 1),(R (R Z4968 u76 76) u96 96),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1264,Z6110,Z1264,Z1264⟩,⟨(R u49 Z2510 49),(R (R Z7434 u94 94) u98 98),(R u49 Z2510 49),(R u49 Z2510 49)⟩,(R u127 Z3248 127)⟩,⟨⟨(R u65 Z440 65),(R (R Z5159 u38 38) u102 102),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1400,(R Z6521 u94 94),Z1400,Z1400⟩,⟨(R Z2695 u84 84),(R Z7729 u94 94),(R Z2695 u84 84),(R Z2695 u84 84)⟩,Z3493⟩,⟨⟨Z671,(R (R Z5556 u38 38) u102 102),Z671,Z671⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6736,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,(R u104 (R u88 Z2905 88) 104),Z3729⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4740 u76 76) u96 96),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z990,Z5981,Z990,Z990⟩,⟨Z2212,(R Z7108 u98 98),Z2212,Z2212⟩,(R Z3122 u108 108)⟩,⟨⟨Z249,(R (R (R (R Z5003 u38 38) u76 76) u96 96) u102 102),Z249,Z249⟩,⟨Z1294,Z6162,Z1294,Z1294⟩,⟨(R u113 Z2538 113),(R Z7594 u98 98),(R u113 Z2538 113),(R u113 Z2538 113)⟩,(R u63 Z3271 63)⟩,⟨⟨(R Z484 u42 42),(R Z5235 u84 84),(R Z484 u42 42),(R Z484 u42 42)⟩,⟨(R (R (R Z1441 u76 76) u84 84) u96 96),(R Z6562 u98 98),(R (R (R Z1441 u76 76) u84 84) u96 96),(R (R (R Z1441 u76 76) u84 84) u96 96)⟩,⟨(R u113 Z2733 113),(R Z7846 u108 108),(R u113 Z2733 113),(R u113 Z2733 113)⟩,Z3572⟩,⟨⟨Z712,(R (R (R Z5663 u36 36) u38 38) u102 102),Z712,Z712⟩,⟨Z1791,(R Z6807 u94 94),Z1791,Z1791⟩,(R u113 Z2958 113),Z3774⟩⟩,⟨⟨⟨(R u1 Z90 1),(R (R Z4840 u38 38) u102 102),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u88 (R u86 Z1106 86) 88),Z6018,(R u88 (R u86 Z1106 86) 88),(R u88 (R u86 Z1106 86) 88)⟩,⟨Z2312,(R Z7135 u98 98),Z2312,Z2312⟩,(R u127 Z3166 127)⟩,⟨⟨(R u79 Z331 79),(R (R (R Z5064 u38 38) u84 84) u102 102),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1330,Z6338,Z1330,Z1330⟩,⟨Z2594,(R Z7643 u98 98),Z2594,Z2594⟩,Z3352⟩,⟨⟨(R u79 Z551 79),(R (R (R Z5277 u38 38) u84 84) u102 102),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R Z1497 u94 94),Z6618,(R Z1497 u94 94),(R Z1497 u94 94)⟩,(R u86 Z2783 86),Z3619⟩,⟨⟨(R u79 Z743 79),(R (R Z5715 u36 36) u96 96),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R Z1892 u38 38),(R (R Z6834 u94 94) u108 108),(R Z1892 u38 38),(R Z1892 u38 38)⟩,Z3004,Z3847⟩⟩,⟨⟨⟨Z147,(R (R Z4904 u76 76) u84 84),Z147,Z147⟩,⟨(R u88 (R u86 Z1211 86) 88),(R Z6062 u98 98),(R u88 (R u86 Z1211 86) 88),(R u88 (R u86 Z1211 86) 88)⟩,⟨(R (R (R Z2374 u38 38) u42 42) u48 48),Z7342,(R (R (R Z2374 u38 38) u42 42) u48 48),(R (R (R Z2374 u38 38) u42 42) u48 48)⟩,Z3214⟩,⟨⟨(R u88 Z382 88),(R (R Z5129 u38 38) u102 102),(R u88 Z382 88),(R u88 Z382 88)⟩,⟨Z1375,(R Z6451 u94 94),Z1375,Z1375⟩,⟨Z2647,Z7684,Z2647,Z2647⟩,Z3433⟩,⟨⟨Z591,(R Z5522 u36 36),Z591,Z591⟩,⟨(R Z1526 u22 22),(R Z6687 u108 108),(R Z1526 u22 22),(R Z1526 u22 22)⟩,Z2860,Z3665⟩,⟨⟨(R u79 Z786 79),(R (R (R Z5760 u36 36) u38 38) u102 102),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R u104 Z2013 104),Z6920,(R u104 Z2013 104),(R u104 Z2013 104)⟩,(R u127 Z3049 127),Z3879⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R (R Z4554 u36 36) u38 38) u102 102),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z966 u84 84),Z5875,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u106 Z2169 106),(R Z7058 u98 98),(R u106 Z2169 106),(R u106 Z2169 106)⟩,Z3097⟩,⟨⟨(R u1 Z213 1),(R Z4977 u76 76),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1273,(R Z6126 u94 94),Z1273,Z1273⟩,⟨(R u49 Z2518 49),(R Z7450 u98 98),(R u49 Z2518 49),(R u49 Z2518 49)⟩,(R u127 Z3253 127)⟩,⟨⟨(R u65 Z449 65),(R (R Z5164 u38 38) u102 102),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1404,(R Z6534 u98 98),Z1404,Z1404⟩,⟨(R Z2699 u84 84),(R Z7742 u98 98),(R Z2699 u84 84),(R Z2699 u84 84)⟩,Z3510⟩,⟨⟨Z688,(R Z5588 u36 36),Z688,Z688⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6746,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,(R u49 Z2921 49),Z3735⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4757 u96 96),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R (R Z1045 u17 17) u22 22),(R Z5987 u94 94),(R (R Z1045 u17 17) u22 22),(R (R Z1045 u17 17) u22 22)⟩,⟨(R (R Z2237 u108 108) u111 111),Z7116,(R (R Z2237 u108 108) u111 111),(R (R Z2237 u108 108) u111 111)⟩,(R u63 Z3127 63)⟩,⟨⟨(R (R Z272 u22 22) u38 38),(R (R Z5013 u36 36) u76 76),(R (R Z272 u22 22) u38 38),(R (R Z272 u22 22) u38 38)⟩,⟨Z1298,Z6246,Z1298,Z1298⟩,⟨(R u49 Z2544 49),Z7611,(R u49 Z2544 49),(R u49 Z2544 49)⟩,(R u127 (R u112 Z3293 112) 127)⟩,⟨⟨(R u106 Z495 106),(R Z5245 u84 84),(R u106 Z495 106),(R u106 Z495 106)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u96 96),Z6571,(R (R (R Z1446 u76 76) u84 84) u96 96),(R (R (R Z1446 u76 76) u84 84) u96 96)⟩,(R u113 Z2744 113),Z3593⟩,⟨⟨(R Z720 u94 94),(R (R Z5674 u38 38) u102 102),(R Z720 u94 94),(R Z720 u94 94)⟩,⟨Z1808,(R Z6819 u98 98),Z1808,Z1808⟩,(R Z2988 u42 42),Z3810⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R (R Z4850 u38 38) u96 96) u102 102),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1141,Z6026,Z1141,Z1141⟩,⟨Z2326,(R Z7166 u108 108),Z2326,Z2326⟩,Z3186⟩,⟨⟨(R u79 Z343 79),Z5103,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R (R Z1339 u82 82) u94 94),(R Z6406 u94 94),(R (R Z1339 u82 82) u94 94),(R (R Z1339 u82 82) u94 94)⟩,⟨(R u49 Z2608 49),(R Z7648 u98 98),(R u49 Z2608 49),(R u49 Z2608 49)⟩,Z3375⟩,⟨⟨Z569,(R (R (R Z5283 u38 38) u84 84) u102 102),Z569,Z569⟩,⟨Z1504,Z6627,Z1504,Z1504⟩,(R Z2800 u102 102),Z3635⟩,⟨⟨(R u79 Z749 79),(R (R (R Z5720 u38 38) u96 96) u102 102),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1897,(R (R Z6843 u98 98) u108 108),Z1897,Z1897⟩,(R u106 Z3008 106),Z3858⟩⟩,⟨⟨⟨(R Z164 u36 36),(R (R (R Z4912 u38 38) u76 76) u102 102),(R Z164 u36 36),(R Z164 u36 36)⟩,⟨Z1235,Z6078,Z1235,Z1235⟩,⟨(R u106 Z2380 106),(R Z7352 u94 94),(R u106 Z2380 106),(R u106 Z2380 106)⟩,Z3224⟩,⟨⟨(R u88 Z393 88),Z5137,(R u88 Z393 88),(R u88 Z393 88)⟩,⟨Z1387,Z6463,Z1387,Z1387⟩,⟨Z2660,(R (R (R Z7692 u94 94) u98 98) u108 108),Z2660,Z2660⟩,Z3451⟩,⟨⟨(R u15 Z630 15),(R (R Z5532 u36 36) u96 96),(R u15 Z630 15),(R u15 Z630 15)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z6703,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,(R (R Z2883 u24 24) u40 40),Z3680⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R Z5774 u36 36),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u104 Z2063 104),(R Z6961 u98 98),(R u104 Z2063 104),(R u104 Z2063 104)⟩,(R u127 Z3057 127),(R Z3976 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z4598 u38 38) u102 102),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u18 Z973 18),Z5954,(R u18 Z973 18),(R u18 Z973 18)⟩,⟨(R (R u106 (R Z2184 u98 98) 106) u108 108),(R Z7071 u94 94),(R (R u106 (R Z2184 u98 98) 106) u108 108),(R (R u106 (R Z2184 u98 98) 106) u108 108)⟩,Z3108⟩,⟨⟨(R u65 Z227 65),(R (R (R Z4982 u38 38) u76 76) u102 102),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1285,Z6139,Z1285,Z1285⟩,⟨(R u113 Z2527 113),Z7577,(R u113 Z2527 113),(R u113 Z2527 113)⟩,(R u127 Z3259 127)⟩,⟨⟨Z459,Z5191,Z459,Z459⟩,⟨Z1408,(R Z6546 u98 98),Z1408,Z1408⟩,⟨(R u49 Z2706 49),(R (R Z7760 u98 98) u108 108),(R u49 Z2706 49),(R u49 Z2706 49)⟩,Z3524⟩,⟨⟨Z693,(R (R (R Z5599 u38 38) u96 96) u102 102),Z693,Z693⟩,⟨(R (R Z1735 u36 36) u38 38),(R Z6769 u98 98),(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,(R u113 Z2940 113),Z3745⟩⟩,⟨⟨⟨(R u18 (R u1 Z43 1) 18),Z4766,(R u18 (R u1 Z43 1) 18),(R u18 (R u1 Z43 1) 18)⟩,⟨(R u86 Z1052 86),Z5995,(R u86 Z1052 86),(R u86 Z1052 86)⟩,⟨Z2252,(R Z7120 u94 94),Z2252,Z2252⟩,(R u127 Z3151 127)⟩,⟨⟨(R u86 Z285 86),(R (R (R Z5026 u38 38) u76 76) u102 102),(R u86 Z285 86),(R u86 Z285 86)⟩,⟨Z1304,Z6279,Z1304,Z1304⟩,⟨(R u49 (R u18 Z2548 18) 49),(R (R Z7633 u94 94) u98 98),(R u49 (R u18 Z2548 18) 49),(R u49 (R u18 Z2548 18) 49)⟩,Z3317⟩,⟨⟨(R u106 Z505 106),(R Z5257 u84 84),(R u106 Z505 106),(R u106 Z505 106)⟩,⟨Z1471,Z6590,Z1471,Z1471⟩,Z2755,Z3601⟩,⟨⟨(R u15 Z727 15),(R (R Z5679 u38 38) u102 102),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1814,Z6825,Z1814,Z1814⟩,Z2992,Z3823⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4862 u36 36),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z1154 u24 24),Z6039,(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2331,(R Z7321 u94 94),Z2331,Z2331⟩,Z3195⟩,⟨⟨Z353,Z5109,Z353,Z353⟩,⟨Z1349,(R Z6430 u108 108),Z1349,Z1349⟩,⟨(R u113 Z2623 113),(R Z7655 u108 108),(R u113 Z2623 113),(R u113 Z2623 113)⟩,Z3394⟩,⟨⟨Z579,(R (R (R Z5455 u38 38) u96 96) u102 102),Z579,Z579⟩,⟨Z1512,Z6663,Z1512,Z1512⟩,(R u63 Z2826 63),Z3642⟩,⟨⟨(R (R u79 Z757 79) u111 111),(R Z5731 u96 96),(R (R u79 Z757 79) u111 111),(R (R u79 Z757 79) u111 111)⟩,⟨(R Z1922 u102 102),(R Z6874 u108 108),(R Z1922 u102 102),(R Z1922 u102 102)⟩,Z3018,Z3863⟩⟩,⟨⟨⟨(R Z190 u84 84),(R (R Z4924 u76 76) u84 84),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z1242,Z6087,Z1242,Z1242⟩,⟨(R u112 Z2390 112),(R Z7361 u98 98),(R u112 Z2390 112),(R u112 Z2390 112)⟩,(R Z3228 u94 94)⟩,⟨⟨(R u104 (R u88 Z399 88) 104),(R Z5145 u96 96),(R u104 (R u88 Z399 88) 104),(R u104 (R u88 Z399 88) 104)⟩,⟨Z1392,Z6483,Z1392,Z1392⟩,⟨(R Z2670 u36 36),(R (R Z7700 u94 94) u108 108),(R Z2670 u36 36),(R Z2670 u36 36)⟩,Z3458⟩,⟨⟨(R u79 Z646 79),(R Z5541 u96 96),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z6711,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,(R u88 Z2892 88),Z3699⟩,⟨⟨(R (R u18 (R Z886 u17 17) 18) u22 22),(R (R Z5794 u38 38) u102 102),(R (R u18 (R Z886 u17 17) 18) u22 22),(R (R u18 (R Z886 u17 17) 18) u22 22)⟩,⟨(R u112 (R u104 Z2074 104) 112),(R Z6977 u108 108),(R u112 (R u104 Z2074 104) 112),(R u112 (R u104 Z2074 104) 112)⟩,Z3071,(R (R (R Z4088 u38 38) u76 76) u102 102)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z4334 u38 38) u102 102),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z922,(R (R Z5808 u38 38) u102 102),Z922,Z922⟩,⟨(R Z2107 u42 42),(R Z6995 u98 98),(R Z2107 u42 42),(R Z2107 u42 42)⟩,Z3087⟩,⟨⟨(R u1 Z195 1),(R (R (R Z4957 u38 38) u76 76) u102 102),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R Z1259 u17 17),Z6099,(R Z1259 u17 17),(R Z1259 u17 17)⟩,⟨(R u112 (R u104 Z2495 104) 112),(R Z7424 u98 98),(R u112 (R u104 Z2495 104) 112),(R u112 (R u104 Z2495 104) 112)⟩,(R u63 Z3241 63)⟩,⟨⟨(R u1 Z426 1),(R Z5155 u36 36),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1397,(R Z6499 u94 94),Z1397,Z1397⟩,⟨Z2687,(R (R Z7725 u94 94) u108 108),Z2687,Z2687⟩,Z3488⟩,⟨⟨(R u79 Z659 79),(R (R Z5551 u38 38) u102 102),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R Z1630 u24 24),Z6728,(R Z1630 u24 24),(R Z1630 u24 24)⟩,(R u104 (R u88 Z2901 88) 104),Z3722⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z4618 u38 38) u102 102),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u18 Z984 18),Z5970,(R u18 Z984 18),(R u18 Z984 18)⟩,⟨Z2189,Z7104,Z2189,Z2189⟩,Z3119⟩,⟨⟨(R u65 Z239 65),(R Z5000 u76 76),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1291,Z6155,Z1291,Z1291⟩,⟨(R u113 Z2533 113),(R Z7589 u98 98),(R u113 Z2533 113),(R u113 Z2533 113)⟩,(R u63 Z3266 63)⟩,⟨⟨(R Z481 u42 42),(R (R Z5225 u36 36) u84 84),(R Z481 u42 42),(R Z481 u42 42)⟩,⟨Z1413,(R Z6555 u98 98),Z1413,Z1413⟩,⟨(R u113 Z2727 113),(R Z7809 u108 108),(R u113 Z2727 113),(R u113 Z2727 113)⟩,Z3559⟩,⟨⟨Z706,(R Z5660 u96 96),Z706,Z706⟩,⟨(R Z1787 u36 36),(R Z6782 u94 94),(R Z1787 u36 36),(R Z1787 u36 36)⟩,(R u113 Z2953 113),Z3765⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4817 u38 38) u102 102),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1065,(R Z6010 u108 108),Z1065,Z1065⟩,⟨Z2295,(R Z7131 u98 98),Z2295,Z2295⟩,(R u127 Z3163 127)⟩,⟨⟨(R u15 Z309 15),(R Z5061 u84 84),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1317,(R Z6310 u98 98),Z1317,Z1317⟩,⟨(R u113 Z2569 113),(R Z7640 u94 94),(R u113 Z2569 113),(R u113 Z2569 113)⟩,Z3325⟩,⟨⟨(R u15 Z519 15),(R (R (R (R Z5268 u36 36) u38 38) u84 84) u102 102),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R Z1494 u94 94),Z6607,(R Z1494 u94 94),(R Z1494 u94 94)⟩,(R (R Z2778 u22 22) u38 38),Z3616⟩,⟨⟨(R u15 Z739 15),Z5706,(R u15 Z739 15),(R u15 Z739 15)⟩,⟨(R u104 Z1863 104),(R Z6830 u94 94),(R u104 Z1863 104),(R u104 Z1863 104)⟩,(R u106 Z3001 106),Z3831⟩⟩,⟨⟨⟨Z139,(R (R Z4873 u38 38) u102 102),Z139,Z139⟩,⟨(R u88 Z1162 88),Z6055,(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨(R (R (R Z2369 u38 38) u42 42) u48 48),(R Z7338 u108 108),(R (R (R Z2369 u38 38) u42 42) u48 48),(R (R (R Z2369 u38 38) u42 42) u48 48)⟩,Z3208⟩,⟨⟨(R (R Z377 u24 24) u40 40),(R (R Z5118 u38 38) u102 102),(R (R Z377 u24 24) u40 40),(R (R Z377 u24 24) u40 40)⟩,⟨Z1369,Z6447,Z1369,Z1369⟩,⟨(R u113 Z2635 113),(R Z7681 u108 108),(R u113 Z2635 113),(R u113 Z2635 113)⟩,Z3418⟩,⟨⟨Z588,(R (R Z5512 u38 38) u102 102),Z588,Z588⟩,⟨(R Z1522 u22 22),(R Z6679 u108 108),(R Z1522 u22 22),(R Z1522 u22 22)⟩,(R u127 Z2852 127),Z3651⟩,⟨⟨(R u15 Z763 15),(R (R (R Z5756 u36 36) u38 38) u102 102),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R u104 Z2006 104),(R Z6890 u94 94),(R u104 Z2006 104),(R u104 Z2006 104)⟩,(R u63 Z3031 63),Z3874⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R (R Z4518 u38 38) u96 96) u102 102),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z961,(R (R Z5815 u38 38) u102 102),Z961,Z961⟩,⟨(R u106 Z2113 106),Z7031,(R u106 Z2113 106),(R u106 Z2113 106)⟩,Z3094⟩,⟨⟨(R u1 Z206 1),(R (R Z4969 u36 36) u76 76),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1265,Z6118,Z1265,Z1265⟩,⟨(R u49 Z2511 49),(R Z7436 u94 94),(R u49 Z2511 49),(R u49 Z2511 49)⟩,(R u127 Z3249 127)⟩,⟨⟨(R u65 Z441 65),(R (R Z5160 u38 38) u102 102),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1401,(R Z6522 u94 94),Z1401,Z1401⟩,⟨(R Z2696 u84 84),(R Z7730 u94 94),(R Z2696 u84 84),(R Z2696 u84 84)⟩,Z3495⟩,⟨⟨Z676,(R (R Z5557 u38 38) u102 102),Z676,Z676⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z6737 u94 94),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,Z2912,Z3730⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4741 u36 36) u76 76),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z995 u24 24),Z5982,(R Z995 u24 24),(R Z995 u24 24)⟩,⟨Z2230,(R Z7113 u108 108),Z2230,Z2230⟩,(R Z3123 u108 108)⟩,⟨⟨(R Z268 u22 22),(R (R Z5010 u76 76) u96 96),(R Z268 u22 22),(R Z268 u22 22)⟩,⟨Z1295,Z6163,Z1295,Z1295⟩,⟨(R u113 Z2540 113),(R Z7595 u98 98),(R u113 Z2540 113),(R u113 Z2540 113)⟩,(R u63 Z3273 63)⟩,⟨⟨(R Z485 u42 42),(R (R Z5236 u84 84) u96 96),(R Z485 u42 42),(R Z485 u42 42)⟩,⟨(R (R Z1442 u84 84) u96 96),(R Z6563 u98 98),(R (R Z1442 u84 84) u96 96),(R (R Z1442 u84 84) u96 96)⟩,⟨(R u113 Z2738 113),Z7850,(R u113 Z2738 113),(R u113 Z2738 113)⟩,Z3575⟩,⟨⟨Z715,(R Z5666 u36 36),Z715,Z715⟩,⟨Z1796,(R Z6808 u98 98),Z1796,Z1796⟩,Z2965,Z3793⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4843,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u88 (R u86 Z1118 86) 88),Z6019,(R u88 (R u86 Z1118 86) 88),(R u88 (R u86 Z1118 86) 88)⟩,⟨Z2313,(R Z7136 u98 98),Z2313,Z2313⟩,Z3175⟩,⟨⟨(R u79 Z335 79),(R Z5071 u84 84),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨(R (R Z1335 u82 82) u94 94),Z6346,(R (R Z1335 u82 82) u94 94),(R (R Z1335 u82 82) u94 94)⟩,⟨(R u49 Z2597 49),(R Z7644 u98 98),(R u49 Z2597 49),(R u49 Z2597 49)⟩,Z3353⟩,⟨⟨(R u79 Z555 79),(R (R (R Z5279 u38 38) u84 84) u102 102),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1499,Z6619,Z1499,Z1499⟩,(R u86 Z2788 86),Z3620⟩,⟨⟨(R u79 Z744 79),(R (R Z5716 u36 36) u96 96),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R Z1893 u38 38),(R Z6836 u94 94),(R Z1893 u38 38),(R Z1893 u38 38)⟩,(R u106 Z3005 106),Z3848⟩⟩,⟨⟨⟨Z152,(R Z4909 u76 76),Z152,Z152⟩,⟨(R u88 (R u86 Z1212 86) 88),(R Z6063 u98 98),(R u88 (R u86 Z1212 86) 88),(R u88 (R u86 Z1212 86) 88)⟩,⟨(R u112 (R u106 Z2375 106) 112),(R (R Z7343 u94 94) u98 98),(R u112 (R u106 Z2375 106) 112),(R u112 (R u106 Z2375 106) 112)⟩,Z3215⟩,⟨⟨(R u104 (R u88 Z389 88) 104),Z5130,(R u104 (R u88 Z389 88) 104),(R u104 (R u88 Z389 88) 104)⟩,⟨Z1376,(R Z6454 u98 98),Z1376,Z1376⟩,⟨Z2652,Z7685,Z2652,Z2652⟩,Z3434⟩,⟨⟨(R u15 Z619 15),(R (R Z5523 u38 38) u102 102),(R u15 Z619 15),(R u15 Z619 15)⟩,⟨Z1553,Z6691,Z1553,Z1553⟩,Z2870,Z3666⟩,⟨⟨(R u112 (R u79 Z788 79) 112),(R Z5762 u36 36),(R u112 (R u79 Z788 79) 112),(R u112 (R u79 Z788 79) 112)⟩,⟨(R Z2029 u111 111),(R Z6922 u98 98),(R Z2029 u111 111),(R Z2029 u111 111)⟩,(R u127 Z3050 127),Z3880⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R (R Z4556 u36 36) u38 38) u102 102),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z967 u84 84),Z5879,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u106 Z2172 106),Z7065,(R u106 Z2172 106),(R u106 Z2172 106)⟩,Z3099⟩,⟨⟨(R u65 Z221 65),(R Z4978 u76 76),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1280,(R Z6130 u98 98),Z1280,Z1280⟩,⟨(R u49 (R Z2524 u17 17) 49),(R Z7567 u94 94),(R u49 (R Z2524 u17 17) 49),(R u49 (R Z2524 u17 17) 49)⟩,(R u127 Z3254 127)⟩,⟨⟨(R u65 Z450 65),Z5170,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1405,(R Z6535 u98 98),Z1405,Z1405⟩,⟨Z2700,(R (R Z7743 u98 98) u108 108),Z2700,Z2700⟩,Z3517⟩,⟨⟨Z689,(R (R Z5589 u38 38) u102 102),Z689,Z689⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6747,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,(R u49 Z2927 49),Z3738⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4758 u36 36),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R (R Z1046 u17 17) u22 22),(R Z5990 u98 98),(R (R Z1046 u17 17) u22 22),(R (R Z1046 u17 17) u22 22)⟩,⟨(R (R Z2238 u108 108) u111 111),Z7117,(R (R Z2238 u108 108) u111 111),(R (R Z2238 u108 108) u111 111)⟩,(R u63 Z3128 63)⟩,⟨⟨(R (R Z273 u22 22) u38 38),(R (R Z5019 u36 36) u76 76),(R (R Z273 u22 22) u38 38),(R (R Z273 u22 22) u38 38)⟩,⟨(R u18 Z1299 18),(R Z6254 u98 98),(R u18 Z1299 18),(R u18 Z1299 18)⟩,⟨(R u49 (R u18 Z2545 18) 49),(R Z7626 u108 108),(R u49 (R u18 Z2545 18) 49),(R u49 (R u18 Z2545 18) 49)⟩,(R u127 Z3295 127)⟩,⟨⟨Z502,(R (R Z5247 u84 84) u96 96),Z502,Z502⟩,⟨Z1447,Z6579,Z1447,Z1447⟩,(R u113 Z2745 113),Z3594⟩,⟨⟨(R Z721 u94 94),(R (R Z5675 u38 38) u102 102),(R Z721 u94 94),(R Z721 u94 94)⟩,⟨Z1809,Z6820,Z1809,Z1809⟩,(R Z2989 u42 42),Z3813⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4853 u96 96),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1142,Z6027,Z1142,Z1142⟩,⟨Z2327,Z7171,Z2327,Z2327⟩,Z3190⟩,⟨⟨(R u79 Z344 79),(R Z5104 u96 96),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R (R Z1340 u82 82) u94 94),(R Z6410 u98 98),(R (R Z1340 u82 82) u94 94),(R (R Z1340 u82 82) u94 94)⟩,⟨(R u49 Z2610 49),(R Z7649 u98 98),(R u49 Z2610 49),(R u49 Z2610 49)⟩,Z3378⟩,⟨⟨Z574,(R (R (R Z5284 u38 38) u84 84) u102 102),Z574,Z574⟩,⟨Z1506,(R Z6655 u108 108),Z1506,Z1506⟩,Z2806,Z3637⟩,⟨⟨(R u79 Z751 79),(R (R (R Z5722 u38 38) u96 96) u102 102),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R Z1918 u102 102),(R Z6845 u98 98),(R Z1918 u102 102),(R Z1918 u102 102)⟩,(R u106 Z3010 106),Z3860⟩⟩,⟨⟨⟨(R Z165 u36 36),(R Z4919 u76 76),(R Z165 u36 36),(R Z165 u36 36)⟩,⟨Z1236,Z6079,Z1236,Z1236⟩,⟨(R u106 Z2381 106),(R Z7356 u98 98),(R u106 Z2381 106),(R u106 Z2381 106)⟩,(R Z3225 u94 94)⟩,⟨⟨(R u104 (R u88 Z395 88) 104),(R (R Z5138 u36 36) u96 96),(R u104 (R u88 Z395 88) 104),(R u104 (R u88 Z395 88) 104)⟩,⟨Z1388,(R Z6473 u108 108),Z1388,Z1388⟩,⟨Z2665,(R (R Z7694 u94 94) u98 98),Z2665,Z2665⟩,Z3452⟩,⟨⟨(R u15 Z631 15),(R (R (R Z5533 u38 38) u96 96) u102 102),(R u15 Z631 15),(R u15 Z631 15)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z6706,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,(R (R Z2884 u24 24) u40 40),Z3684⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R Z5788 u36 36),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u112 (R u104 Z2064 104) 112),Z6970,(R u112 (R u104 Z2064 104) 112),(R u112 (R u104 Z2064 104) 112)⟩,(R u127 Z3061 127),(R (R Z4014 u38 38) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4602 u38 38) u102 102),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u18 Z974 18),Z5955,(R u18 Z974 18),(R u18 Z974 18)⟩,⟨(R (R u106 Z2185 106) u108 108),Z7081,(R (R u106 Z2185 106) u108 108),(R (R u106 Z2185 106) u108 108)⟩,Z3110⟩,⟨⟨(R u65 Z232 65),(R Z4989 u76 76),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1286,Z6146,Z1286,Z1286⟩,⟨(R u113 Z2528 113),(R (R Z7578 u94 94) u98 98),(R u113 Z2528 113),(R u113 Z2528 113)⟩,(R u127 Z3261 127)⟩,⟨⟨Z460,Z5192,Z460,Z460⟩,⟨Z1409,(R Z6547 u98 98),Z1409,Z1409⟩,⟨(R u49 Z2707 49),(R (R Z7761 u98 98) u108 108),(R u49 Z2707 49),(R u49 Z2707 49)⟩,Z3536⟩,⟨⟨Z694,(R Z5606 u96 96),Z694,Z694⟩,⟨(R (R Z1736 u36 36) u42 42),(R Z6774 u108 108),(R (R Z1736 u36 36) u42 42),(R (R Z1736 u36 36) u42 42)⟩,(R u113 Z2943 113),Z3746⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R (R Z4775 u38 38) u84 84) u102 102),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u86 Z1053 86),Z5998,(R u86 Z1053 86),(R u86 Z1053 86)⟩,⟨(R (R (R Z2263 u36 36) u42 42) u48 48),(R (R Z7123 u94 94) u108 108),(R (R (R Z2263 u36 36) u42 42) u48 48),(R (R (R Z2263 u36 36) u42 42) u48 48)⟩,(R u127 Z3152 127)⟩,⟨⟨(R u86 Z287 86),(R (R (R Z5027 u38 38) u76 76) u102 102),(R u86 Z287 86),(R u86 Z287 86)⟩,⟨(R u18 Z1305 18),Z6283,(R u18 Z1305 18),(R u18 Z1305 18)⟩,⟨(R u49 Z2549 49),(R Z7634 u94 94),(R u49 Z2549 49),(R u49 Z2549 49)⟩,Z3318⟩,⟨⟨(R Z506 u76 76),(R (R (R Z5258 u36 36) u84 84) u96 96),(R Z506 u76 76),(R Z506 u76 76)⟩,⟨Z1490,Z6591,Z1490,Z1490⟩,Z2764,Z3602⟩,⟨⟨(R u15 Z728 15),Z5685,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1815,Z6826,Z1815,Z1815⟩,(R u106 Z2994 106),Z3826⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4866 u36 36),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u88 Z1156 88),Z6043,(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨(R Z2344 u111 111),(R Z7322 u98 98),(R Z2344 u111 111),(R Z2344 u111 111)⟩,Z3196⟩,⟨⟨Z354,Z5110,Z354,Z354⟩,⟨Z1350,Z6438,Z1350,Z1350⟩,⟨(R u113 Z2624 113),(R Z7662 u108 108),(R u113 Z2624 113),(R u113 Z2624 113)⟩,Z3395⟩,⟨⟨Z580,(R (R (R Z5464 u36 36) u38 38) u102 102),Z580,Z580⟩,⟨Z1513,Z6667,Z1513,Z1513⟩,(R u127 Z2834 127),Z3644⟩,⟨⟨Z758,(R Z5751 u96 96),Z758,Z758⟩,⟨Z1977,(R Z6875 u108 108),Z1977,Z1977⟩,(R u63 Z3019 63),Z3864⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u84 84),(R (R (R Z4926 u76 76) u84 84) u96 96),(R (R Z191 u76 76) u84 84),(R (R Z191 u76 76) u84 84)⟩,⟨Z1251,Z6090,Z1251,Z1251⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z7365 u108 108),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,(R Z3229 u94 94)⟩,⟨⟨Z406,(R Z5146 u96 96),Z406,Z406⟩,⟨Z1393,Z6490,Z1393,Z1393⟩,⟨(R Z2671 u36 36),(R Z7702 u94 94),(R Z2671 u36 36),(R Z2671 u36 36)⟩,Z3460⟩,⟨⟨(R u79 Z647 79),(R (R (R Z5542 u36 36) u38 38) u102 102),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1619,Z6715,Z1619,Z1619⟩,(R u104 (R u88 Z2895 88) 104),Z3703⟩,⟨⟨(R (R u18 (R Z887 u17 17) 18) u22 22),(R (R Z5795 u38 38) u102 102),(R (R u18 (R Z887 u17 17) 18) u22 22),(R (R u18 (R Z887 u17 17) 18) u22 22)⟩,⟨(R u104 (R Z2079 u102 102) 104),Z6978,(R u104 (R Z2079 u102 102) 104),(R u104 (R Z2079 u102 102) 104)⟩,Z3073,(R (R Z4154 u38 38) u102 102)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z4387 u38 38) u102 102),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z934,(R (R Z5809 u38 38) u102 102),Z934,Z934⟩,⟨(R Z2108 u42 42),(R (R Z6996 u98 98) u108 108),(R Z2108 u42 42),(R Z2108 u42 42)⟩,Z3088⟩,⟨⟨(R u1 Z199 1),(R Z4966 u76 76),(R u1 Z199 1),(R u1 Z199 1)⟩,⟨(R Z1260 u17 17),Z6106,(R Z1260 u17 17),(R Z1260 u17 17)⟩,⟨(R u112 (R (R Z2503 u108 108) u111 111) 112),(R Z7429 u108 108),(R u112 (R (R Z2503 u108 108) u111 111) 112),(R u112 (R (R Z2503 u108 108) u111 111) 112)⟩,(R u63 Z3244 63)⟩,⟨⟨(R u65 Z434 65),(R Z5156 u36 36),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1398,(R (R Z6514 u94 94) u108 108),Z1398,Z1398⟩,⟨Z2690,(R (R Z7726 u94 94) u108 108),Z2690,Z2690⟩,Z3489⟩,⟨⟨(R u79 Z660 79),(R (R Z5553 u38 38) u102 102),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R Z1631 u24 24),Z6732,(R Z1631 u24 24),(R Z1631 u24 24)⟩,(R u88 Z2903 88),Z3725⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4733 u76 76),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u18 Z985 18),Z5978,(R u18 Z985 18),(R u18 Z985 18)⟩,⟨Z2191,Z7106,Z2191,Z2191⟩,(R Z3120 u108 108)⟩,⟨⟨Z244,(R Z5001 u76 76),Z244,Z244⟩,⟨Z1292,Z6158,Z1292,Z1292⟩,⟨(R u113 Z2534 113),(R Z7591 u98 98),(R u113 Z2534 113),(R u113 Z2534 113)⟩,(R u63 Z3268 63)⟩,⟨⟨(R Z482 u42 42),(R (R (R Z5226 u38 38) u84 84) u102 102),(R Z482 u42 42),(R Z482 u42 42)⟩,⟨Z1414,(R Z6558 u98 98),Z1414,Z1414⟩,⟨(R u113 Z2731 113),(R Z7843 u108 108),(R u113 Z2731 113),(R u113 Z2731 113)⟩,Z3560⟩,⟨⟨Z708,(R Z5661 u96 96),Z708,Z708⟩,⟨(R Z1788 u36 36),(R Z6783 u98 98),(R Z1788 u36 36),(R Z1788 u36 36)⟩,(R u113 Z2955 113),Z3767⟩⟩,⟨⟨⟨(R (R Z87 u82 82) u98 98),(R Z4838 u96 96),(R (R Z87 u82 82) u98 98),(R (R Z87 u82 82) u98 98)⟩,⟨Z1075,(R Z6011 u108 108),Z1075,Z1075⟩,⟨Z2303,(R (R Z7132 u98 98) u108 108),Z2303,Z2303⟩,(R u127 Z3164 127)⟩,⟨⟨(R u15 Z320 15),(R (R Z5062 u84 84) u96 96),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1318,(R Z6311 u98 98),Z1318,Z1318⟩,⟨(R u113 Z2572 113),(R Z7641 u94 94),(R u113 Z2572 113),(R u113 Z2572 113)⟩,Z3326⟩,⟨⟨(R u15 Z531 15),(R (R Z5269 u36 36) u84 84),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R Z1495 u94 94),(R Z6611 u108 108),(R Z1495 u94 94),(R Z1495 u94 94)⟩,(R (R Z2779 u22 22) u38 38),Z3617⟩,⟨⟨(R u15 Z741 15),Z5707,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R (R Z1868 u98 98) u108 108),(R Z6831 u94 94),(R (R Z1868 u98 98) u108 108),(R (R Z1868 u98 98) u108 108)⟩,Z3002,Z3832⟩⟩,⟨⟨⟨Z141,(R (R Z4874 u38 38) u102 102),Z141,Z141⟩,⟨Z1167,(R Z6058 u94 94),Z1167,Z1167⟩,⟨(R (R (R Z2370 u38 38) u42 42) u48 48),Z7339,(R (R (R Z2370 u38 38) u42 42) u48 48),(R (R (R Z2370 u38 38) u42 42) u48 48)⟩,Z3209⟩,⟨⟨(R (R Z378 u24 24) u40 40),(R Z5127 u96 96),(R (R Z378 u24 24) u40 40),(R (R Z378 u24 24) u40 40)⟩,⟨Z1370,(R Z6449 u94 94),Z1370,Z1370⟩,⟨(R u113 Z2636 113),Z7682,(R u113 Z2636 113),(R u113 Z2636 113)⟩,Z3420⟩,⟨⟨Z589,Z5519,Z589,Z589⟩,⟨(R Z1524 u22 22),(R Z6683 u108 108),(R Z1524 u22 22),(R Z1524 u22 22)⟩,Z2855,Z3661⟩,⟨⟨(R u15 Z764 15),(R (R (R Z5758 u36 36) u38 38) u102 102),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R u104 Z2007 104),(R Z6891 u98 98),(R u104 Z2007 104),(R u104 Z2007 104)⟩,(R u63 Z3037 63),Z3875⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u17 17),(R (R (R Z4519 u38 38) u96 96) u102 102),(R (R u1 Z18 1) u17 17),(R (R u1 Z18 1) u17 17)⟩,⟨(R Z964 u84 84),(R (R Z5816 u38 38) u102 102),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z2135,Z7056,Z2135,Z2135⟩,Z3095⟩,⟨⟨(R u1 Z207 1),(R (R (R Z4970 u38 38) u76 76) u102 102),(R u1 Z207 1),(R u1 Z207 1)⟩,⟨Z1267,Z6119,Z1267,Z1267⟩,⟨(R u49 Z2514 49),(R Z7441 u94 94),(R u49 Z2514 49),(R u49 Z2514 49)⟩,(R u127 Z3250 127)⟩,⟨⟨(R u65 Z446 65),(R (R Z5162 u38 38) u102 102),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1402,(R Z6527 u94 94),Z1402,Z1402⟩,⟨(R Z2697 u84 84),(R Z7731 u94 94),(R Z2697 u84 84),(R Z2697 u84 84)⟩,Z3496⟩,⟨⟨Z682,(R (R Z5558 u38 38) u102 102),Z682,Z682⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z6738 u98 98),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,(R u49 Z2917 49),Z3732⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R (R Z4742 u38 38) u76 76) u102 102),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1023,Z5983,Z1023,Z1023⟩,⟨Z2235,Z7114,Z2235,Z2235⟩,Z3124⟩,⟨⟨(R (R Z270 u22 22) u38 38),(R (R Z5011 u76 76) u96 96),(R (R Z270 u22 22) u38 38),(R (R Z270 u22 22) u38 38)⟩,⟨(R u18 Z1296 18),Z6166,(R u18 Z1296 18),(R u18 Z1296 18)⟩,⟨Z2541,(R Z7596 u98 98),Z2541,Z2541⟩,(R u127 Z3291 127)⟩,⟨⟨Z491,(R (R Z5237 u36 36) u84 84),Z491,Z491⟩,⟨(R (R Z1443 u76 76) u96 96),(R Z6566 u98 98),(R (R Z1443 u76 76) u96 96),(R (R Z1443 u76 76) u96 96)⟩,(R u113 Z2739 113),Z3589⟩,⟨⟨(R Z718 u94 94),(R Z5671 u36 36),(R Z718 u94 94),(R Z718 u94 94)⟩,⟨Z1799,Z6817,Z1799,Z1799⟩,Z2966,Z3794⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4847,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R (R u86 (R Z1127 u82 82) 86) u94 94),Z6022,(R (R u86 (R Z1127 u82 82) 86) u94 94),(R (R u86 (R Z1127 u82 82) 86) u94 94)⟩,⟨Z2318,Z7144,Z2318,Z2318⟩,Z3177⟩,⟨⟨(R u79 Z340 79),(R Z5072 u84 84),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R (R Z1336 u82 82) u94 94),Z6347,(R (R Z1336 u82 82) u94 94),(R (R Z1336 u82 82) u94 94)⟩,⟨(R u49 Z2598 49),(R Z7646 u98 98),(R u49 Z2598 49),(R u49 Z2598 49)⟩,Z3357⟩,⟨⟨(R u79 Z556 79),(R (R (R Z5280 u38 38) u84 84) u102 102),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1501,Z6623,Z1501,Z1501⟩,(R u86 Z2794 86),Z3632⟩,⟨⟨(R u79 Z747 79),(R (R (R Z5717 u38 38) u96 96) u102 102),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R Z1894 u38 38),(R Z6837 u94 94),(R Z1894 u38 38),(R Z1894 u38 38)⟩,Z3006,Z3849⟩⟩,⟨⟨⟨Z158,(R (R Z4910 u76 76) u96 96),Z158,Z158⟩,⟨(R u88 (R u86 Z1224 86) 88),Z6067,(R u88 (R u86 Z1224 86) 88),(R u88 (R u86 Z1224 86) 88)⟩,⟨(R u112 Z2377 112),(R (R Z7348 u94 94) u108 108),(R u112 Z2377 112),(R u112 Z2377 112)⟩,Z3217⟩,⟨⟨(R u88 Z391 88),Z5135,(R u88 Z391 88),(R u88 Z391 88)⟩,⟨Z1381,(R Z6455 u98 98),Z1381,Z1381⟩,⟨Z2654,Z7686,Z2654,Z2654⟩,Z3436⟩,⟨⟨(R u15 Z621 15),Z5529,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R u63 (R u15 Z1563 15) 63),Z6695,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,(R Z2881 u24 24),Z3668⟩,⟨⟨(R u112 (R u79 Z793 79) 112),(R Z5763 u36 36),(R u112 (R u79 Z793 79) 112),(R u112 (R u79 Z793 79) 112)⟩,⟨(R u112 (R u104 Z2061 104) 112),Z6929,(R u112 (R u104 Z2061 104) 112),(R u112 (R u104 Z2061 104) 112)⟩,(R u127 Z3051 127),Z3881⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4590 u38 38) u102 102),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z969,(R Z5915 u98 98),Z969,Z969⟩,⟨(R u106 Z2181 106),Z7067,(R u106 Z2181 106),(R u106 Z2181 106)⟩,Z3101⟩,⟨⟨(R u65 Z225 65),(R (R Z4980 u76 76) u96 96),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1282,(R Z6131 u98 98),Z1282,Z1282⟩,⟨(R u113 Z2525 113),(R Z7568 u98 98),(R u113 Z2525 113),(R u113 Z2525 113)⟩,(R u127 Z3256 127)⟩,⟨⟨(R u65 Z452 65),Z5171,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1406,(R Z6538 u98 98),Z1406,Z1406⟩,⟨(R u49 Z2701 49),(R (R Z7754 u98 98) u108 108),(R u49 Z2701 49),(R u49 Z2701 49)⟩,Z3521⟩,⟨⟨Z690,Z5597,Z690,Z690⟩,⟨(R (R (R Z1733 u36 36) u38 38) u42 42),Z6767,(R (R (R Z1733 u36 36) u38 38) u42 42),(R (R (R Z1733 u36 36) u38 38) u42 42)⟩,(R u49 Z2930 49),Z3739⟩⟩,⟨⟨⟨(R u18 (R u1 Z41 1) 18),(R (R Z4759 u38 38) u102 102),(R u18 (R u1 Z41 1) 18),(R u18 (R u1 Z41 1) 18)⟩,⟨(R (R Z1048 u17 17) u22 22),(R Z5991 u98 98),(R (R Z1048 u17 17) u22 22),(R (R Z1048 u17 17) u22 22)⟩,⟨(R (R Z2240 u108 108) u111 111),(R (R Z7118 u94 94) u98 98),(R (R Z2240 u108 108) u111 111),(R (R Z2240 u108 108) u111 111)⟩,(R u63 Z3137 63)⟩,⟨⟨(R u86 Z276 86),(R (R (R Z5021 u38 38) u76 76) u102 102),(R u86 Z276 86),(R u86 Z276 86)⟩,⟨(R u18 Z1302 18),(R Z6255 u98 98),(R u18 Z1302 18),(R u18 Z1302 18)⟩,⟨(R u49 Z2546 49),Z7631,(R u49 Z2546 49),(R u49 Z2546 49)⟩,(R u127 (R u112 Z3296 112) 127)⟩,⟨⟨(R u106 Z503 106),(R (R (R Z5249 u38 38) u84 84) u102 102),(R u106 Z503 106),(R u106 Z503 106)⟩,⟨Z1452,(R Z6583 u108 108),Z1452,Z1452⟩,Z2750,Z3595⟩,⟨⟨(R Z722 u94 94),(R (R Z5677 u38 38) u102 102),(R Z722 u94 94),(R Z722 u94 94)⟩,⟨Z1812,Z6823,Z1812,Z1812⟩,(R Z2990 u42 42),Z3816⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4858 u96 96),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R Z1150 u24 24),Z6030,(R Z1150 u24 24),(R Z1150 u24 24)⟩,⟨Z2329,Z7172,Z2329,Z2329⟩,Z3191⟩,⟨⟨(R u79 Z346 79),(R Z5105 u36 36),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1341,(R Z6411 u98 98),Z1341,Z1341⟩,⟨(R u113 Z2621 113),(R Z7650 u98 98),(R u113 Z2621 113),(R u113 Z2621 113)⟩,Z3380⟩,⟨⟨Z577,(R Z5312 u84 84),Z577,Z577⟩,⟨Z1507,Z6659,Z1507,Z1507⟩,(R u63 Z2814 63),Z3639⟩,⟨⟨(R u79 Z752 79),(R (R (R Z5723 u38 38) u96 96) u102 102),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R Z1919 u102 102),(R Z6846 u98 98),(R Z1919 u102 102),(R Z1919 u102 102)⟩,(R u106 Z3011 106),Z3861⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),(R Z4920 u76 76),(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨Z1239,(R Z6082 u108 108),Z1239,Z1239⟩,⟨(R u112 (R u106 Z2386 106) 112),(R Z7359 u98 98),(R u112 (R u106 Z2386 106) 112),(R u112 (R u106 Z2386 106) 112)⟩,(R Z3226 u94 94)⟩,⟨⟨(R u88 Z396 88),(R (R (R Z5139 u38 38) u96 96) u102 102),(R u88 Z396 88),(R u88 Z396 88)⟩,⟨Z1389,(R Z6474 u108 108),Z1389,Z1389⟩,⟨(R Z2668 u36 36),(R (R Z7695 u94 94) u98 98),(R Z2668 u36 36),(R Z2668 u36 36)⟩,Z3455⟩,⟨⟨(R u15 Z634 15),(R Z5539 u96 96),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z6707,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,(R (R Z2885 u24 24) u40 40),Z3686⟩,⟨⟨(R u18 Z879 18),(R (R Z5790 u38 38) u102 102),(R u18 Z879 18),(R u18 Z879 18)⟩,⟨(R u112 (R u104 Z2065 104) 112),(R Z6971 u94 94),(R u112 (R u104 Z2065 104) 112),(R u112 (R u104 Z2065 104) 112)⟩,(R u127 Z3062 127),Z4020⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z4610 u38 38) u102 102),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z978,Z5958,Z978,Z978⟩,⟨(R (R u106 (R Z2186 u98 98) 106) u108 108),Z7095,(R (R u106 (R Z2186 u98 98) 106) u108 108),(R (R u106 (R Z2186 u98 98) 106) u108 108)⟩,Z3112⟩,⟨⟨(R u65 Z233 65),(R (R Z4991 u76 76) u96 96),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1287,Z6147,Z1287,Z1287⟩,⟨(R u113 Z2529 113),(R Z7585 u94 94),(R u113 Z2529 113),(R u113 Z2529 113)⟩,(R u127 (R Z3263 u111 111) 127)⟩,⟨⟨Z465,(R Z5222 u84 84),Z465,Z465⟩,⟨Z1410,(R (R Z6549 u98 98) u108 108),Z1410,Z1410⟩,⟨(R u49 Z2713 49),(R Z7766 u98 98),(R u49 Z2713 49),(R u49 Z2713 49)⟩,Z3542⟩,⟨⟨Z695,(R (R Z5653 u36 36) u96 96),Z695,Z695⟩,⟨(R (R Z1737 u38 38) u42 42),Z6776,(R (R Z1737 u38 38) u42 42),(R (R Z1737 u38 38) u42 42)⟩,(R u113 Z2946 113),Z3749⟩⟩,⟨⟨⟨(R u18 (R u1 Z45 1) 18),(R Z4782 u84 84),(R u18 (R u1 Z45 1) 18),(R u18 (R u1 Z45 1) 18)⟩,⟨(R u86 Z1057 86),Z5999,(R u86 Z1057 86),(R u86 Z1057 86)⟩,⟨(R (R (R Z2264 u36 36) u42 42) u48 48),(R Z7125 u94 94),(R (R (R Z2264 u36 36) u42 42) u48 48),(R (R (R Z2264 u36 36) u42 42) u48 48)⟩,(R u127 Z3153 127)⟩,⟨⟨(R u86 Z290 86),(R (R (R Z5028 u38 38) u76 76) u102 102),(R u86 Z290 86),(R u86 Z290 86)⟩,⟨(R u18 Z1306 18),Z6290,(R u18 Z1306 18),(R u18 Z1306 18)⟩,⟨(R u49 (R u18 Z2550 18) 49),(R Z7637 u94 94),(R u49 (R u18 Z2550 18) 49),(R u49 (R u18 Z2550 18) 49)⟩,Z3319⟩,⟨⟨Z512,(R (R (R (R Z5259 u38 38) u84 84) u96 96) u102 102),Z512,Z512⟩,⟨Z1491,Z6594,Z1491,Z1491⟩,(R Z2775 u22 22),Z3613⟩,⟨⟨(R u15 Z730 15),Z5686,(R u15 Z730 15),(R u15 Z730 15)⟩,⟨Z1817,Z6827,Z1817,Z1817⟩,Z2995,Z3828⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4867 u36 36),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u88 Z1158 88),Z6050,(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨(R Z2345 u111 111),Z7331,(R Z2345 u111 111),(R Z2345 u111 111)⟩,Z3197⟩,⟨⟨Z364,Z5112,Z364,Z364⟩,⟨Z1356,Z6439,Z1356,Z1356⟩,⟨(R u113 Z2632 113),(R Z7678 u108 108),(R u113 Z2632 113),(R u113 Z2632 113)⟩,Z3397⟩,⟨⟨Z581,(R Z5465 u36 36),Z581,Z581⟩,⟨Z1516,Z6670,Z1516,Z1516⟩,(R u127 Z2837 127),Z3645⟩,⟨⟨(R u15 Z759 15),(R Z5752 u96 96),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R Z2001 u40 40),(R Z6876 u108 108),(R Z2001 u40 40),(R Z2001 u40 40)⟩,(R u63 Z3024 63),Z3866⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u84 84),(R (R (R Z4927 u36 36) u76 76) u84 84),(R (R Z192 u76 76) u84 84),(R (R Z192 u76 76) u84 84)⟩,⟨Z1254,Z6091,Z1254,Z1254⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z7389 u108 108),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,(R u63 Z3233 63)⟩,⟨⟨(R u1 Z414 1),(R Z5147 u96 96),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1394,Z6491,Z1394,Z1394⟩,⟨Z2678,(R Z7709 u94 94),Z2678,Z2678⟩,Z3464⟩,⟨⟨(R u79 Z648 79),(R Z5545 u36 36),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R Z1627 u24 24),Z6719,(R Z1627 u24 24),(R Z1627 u24 24)⟩,(R u104 Z2897 104),Z3704⟩,⟨⟨(R u18 (R Z888 u17 17) 18),(R (R Z5802 u38 38) u102 102),(R u18 (R Z888 u17 17) 18),(R u18 (R Z888 u17 17) 18)⟩,⟨Z2083,Z6979,Z2083,Z2083⟩,Z3079,(R (R (R Z4218 u38 38) u84 84) u102 102)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R (R Z4434 u38 38) u102 102),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R Z941 u17 17),(R (R Z5810 u38 38) u102 102),(R Z941 u17 17),(R Z941 u17 17)⟩,⟨(R u106 Z2110 106),(R Z6998 u98 98),(R u106 Z2110 106),(R u106 Z2110 106)⟩,Z3091⟩,⟨⟨(R u1 Z200 1),(R Z4967 u76 76),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1262,Z6107,Z1262,Z1262⟩,⟨(R u49 Z2509 49),Z7431,(R u49 Z2509 49),(R u49 Z2509 49)⟩,(R u63 Z3247 63)⟩,⟨⟨(R u65 Z437 65),(R (R Z5157 u38 38) u102 102),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1399,(R Z6519 u94 94),Z1399,Z1399⟩,⟨Z2694,(R Z7727 u94 94),Z2694,Z2694⟩,Z3491⟩,⟨⟨Z669,(R (R Z5554 u38 38) u102 102),Z669,Z669⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6735,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,(R u104 (R u88 Z2904 88) 104),Z3726⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4739 u76 76),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u18 Z986 18),Z5979,(R u18 Z986 18),(R u18 Z986 18)⟩,⟨Z2197,(R Z7107 u94 94),Z2197,Z2197⟩,(R Z3121 u108 108)⟩,⟨⟨Z247,(R (R (R Z5002 u36 36) u76 76) u96 96),Z247,Z247⟩,⟨(R u18 Z1293 18),Z6159,(R u18 Z1293 18),(R u18 Z1293 18)⟩,⟨(R u113 Z2536 113),(R (R Z7592 u98 98) u108 108),(R u113 Z2536 113),(R u113 Z2536 113)⟩,(R u63 Z3269 63)⟩,⟨⟨(R Z483 u42 42),(R Z5234 u84 84),(R Z483 u42 42),(R Z483 u42 42)⟩,⟨Z1424,(R Z6559 u98 98),Z1424,Z1424⟩,⟨(R u113 Z2732 113),(R Z7845 u108 108),(R u113 Z2732 113),(R u113 Z2732 113)⟩,Z3561⟩,⟨⟨Z710,(R Z5662 u96 96),Z710,Z710⟩,⟨(R Z1789 u36 36),Z6806,(R Z1789 u36 36),(R Z1789 u36 36)⟩,(R u113 Z2956 113),Z3773⟩⟩,⟨⟨⟨Z88,(R Z4839 u36 36),Z88,Z88⟩,⟨(R u88 (R u86 Z1105 86) 88),Z6015,(R u88 (R u86 Z1105 86) 88),(R u88 (R u86 Z1105 86) 88)⟩,⟨Z2304,(R Z7134 u98 98),Z2304,Z2304⟩,(R u127 Z3165 127)⟩,⟨⟨(R u79 Z328 79),(R (R Z5063 u36 36) u84 84),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1324,Z6314,Z1324,Z1324⟩,⟨(R (R Z2593 u82 82) u98 98),(R Z7642 u94 94),(R (R Z2593 u82 82) u98 98),(R (R Z2593 u82 82) u98 98)⟩,Z3351⟩,⟨⟨(R u79 Z550 79),(R (R Z5275 u36 36) u84 84),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R Z1496 u94 94),Z6615,(R Z1496 u94 94),(R Z1496 u94 94)⟩,Z2781,Z3618⟩,⟨⟨(R u79 Z742 79),(R (R (R (R Z5708 u36 36) u38 38) u96 96) u102 102),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1871,(R Z6833 u94 94),Z1871,Z1871⟩,(R u106 Z3003 106),Z3842⟩⟩,⟨⟨⟨Z146,(R (R Z4875 u38 38) u102 102),Z146,Z146⟩,⟨Z1181,(R Z6059 u94 94),Z1181,Z1181⟩,⟨(R (R Z2371 u42 42) u48 48),Z7340,(R (R Z2371 u42 42) u48 48),(R (R Z2371 u42 42) u48 48)⟩,Z3211⟩,⟨⟨(R (R Z379 u24 24) u40 40),(R Z5128 u36 36),(R (R Z379 u24 24) u40 40),(R (R Z379 u24 24) u40 40)⟩,⟨Z1371,(R Z6450 u94 94),Z1371,Z1371⟩,⟨Z2645,Z7683,Z2645,Z2645⟩,Z3432⟩,⟨⟨Z590,(R Z5521 u96 96),Z590,Z590⟩,⟨(R Z1525 u22 22),(R Z6686 u108 108),(R Z1525 u22 22),(R Z1525 u22 22)⟩,Z2859,Z3663⟩,⟨⟨(R u15 Z766 15),(R (R (R Z5759 u36 36) u38 38) u102 102),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R u104 Z2009 104),Z6900,(R u104 Z2009 104),(R u104 Z2009 104)⟩,(R u127 Z3045 127),Z3878⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R (R Z4520 u38 38) u96 96) u102 102),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z965 u84 84),Z5823,(R Z965 u84 84),(R Z965 u84 84)⟩,⟨(R u106 Z2168 106),(R Z7057 u94 94),(R u106 Z2168 106),(R u106 Z2168 106)⟩,Z3096⟩,⟨⟨(R u1 Z211 1),(R Z4976 u76 76),(R u1 Z211 1),(R u1 Z211 1)⟩,⟨Z1268,Z6123,Z1268,Z1268⟩,⟨(R u49 Z2515 49),(R (R Z7448 u98 98) u108 108),(R u49 Z2515 49),(R u49 Z2515 49)⟩,(R u127 Z3252 127)⟩,⟨⟨(R u65 Z447 65),(R (R Z5163 u38 38) u102 102),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1403,(R Z6531 u94 94),Z1403,Z1403⟩,⟨(R Z2698 u84 84),(R Z7735 u98 98),(R Z2698 u84 84),(R Z2698 u84 84)⟩,Z3498⟩,⟨⟨Z685,(R Z5587 u96 96),Z685,Z685⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6745,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,(R u49 Z2920 49),Z3733⟩⟩,⟨⟨⟨(R u18 (R u1 Z38 1) 18),Z4756,(R u18 (R u1 Z38 1) 18),(R u18 (R u1 Z38 1) 18)⟩,⟨(R (R Z1044 u17 17) u22 22),(R Z5986 u94 94),(R (R Z1044 u17 17) u22 22),(R (R Z1044 u17 17) u22 22)⟩,⟨(R (R Z2236 u108 108) u111 111),Z7115,(R (R Z2236 u108 108) u111 111),(R (R Z2236 u108 108) u111 111)⟩,(R u63 Z3125 63)⟩,⟨⟨(R (R Z271 u22 22) u38 38),(R (R (R (R Z5012 u36 36) u38 38) u76 76) u102 102),(R (R Z271 u22 22) u38 38),(R (R Z271 u22 22) u38 38)⟩,⟨(R u18 Z1297 18),Z6242,(R u18 Z1297 18),(R u18 Z1297 18)⟩,⟨(R u49 Z2542 49),Z7604,(R u49 Z2542 49),(R u49 Z2542 49)⟩,(R u127 Z3292 127)⟩,⟨⟨(R u106 Z492 106),(R (R (R Z5238 u38 38) u84 84) u102 102),(R u106 Z492 106),(R u106 Z492 106)⟩,⟨(R (R (R Z1445 u76 76) u84 84) u96 96),(R Z6567 u98 98),(R (R (R Z1445 u76 76) u84 84) u96 96),(R (R (R Z1445 u76 76) u84 84) u96 96)⟩,(R u113 Z2743 113),Z3591⟩,⟨⟨Z719,(R (R Z5672 u38 38) u102 102),Z719,Z719⟩,⟨Z1800,(R Z6818 u94 94),Z1800,Z1800⟩,Z2978,Z3799⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z4849 u36 36) u96 96),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1129,Z6023,Z1129,Z1129⟩,⟨Z2319,(R Z7165 u108 108),Z2319,Z2319⟩,Z3182⟩,⟨⟨(R u79 Z341 79),(R (R Z5093 u38 38) u102 102),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R Z1337 u94 94),Z6402,(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨(R u49 Z2606 49),(R (R Z7647 u98 98) u108 108),(R u49 Z2606 49),(R u49 Z2606 49)⟩,Z3372⟩,⟨⟨(R u79 Z557 79),(R (R (R Z5282 u38 38) u84 84) u102 102),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1503,Z6626,Z1503,Z1503⟩,(R u86 Z2797 86),Z3633⟩,⟨⟨(R u79 Z748 79),(R (R (R Z5719 u38 38) u96 96) u102 102),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R Z1896 u38 38),(R Z6838 u94 94),(R Z1896 u38 38),(R Z1896 u38 38)⟩,(R u106 Z3007 106),Z3854⟩⟩,⟨⟨⟨Z162,(R (R Z4911 u36 36) u76 76),Z162,Z162⟩,⟨(R (R u88 (R Z1233 u84 84) 88) u96 96),Z6071,(R (R u88 (R Z1233 u84 84) 88) u96 96),(R (R u88 (R Z1233 u84 84) 88) u96 96)⟩,⟨(R u112 Z2378 112),(R Z7350 u94 94),(R u112 Z2378 112),(R u112 Z2378 112)⟩,Z3220⟩,⟨⟨(R u104 Z392 104),Z5136,(R u104 Z392 104),(R u104 Z392 104)⟩,⟨Z1382,Z6459,Z1382,Z1382⟩,⟨Z2658,Z7687,Z2658,Z2658⟩,Z3437⟩,⟨⟨(R u15 Z622 15),Z5531,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z6702,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,(R (R Z2882 u24 24) u40 40),Z3670⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R Z5766 u36 36),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u104 Z2062 104),(R Z6936 u98 98),(R u104 Z2062 104),(R u104 Z2062 104)⟩,(R u127 Z3056 127),Z3885⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4592 u38 38) u102 102),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u18 Z972 18),Z5943,(R u18 Z972 18),(R u18 Z972 18)⟩,⟨(R (R u106 (R Z2183 u98 98) 106) u108 108),Z7070,(R (R u106 (R Z2183 u98 98) 106) u108 108),(R (R u106 (R Z2183 u98 98) 106) u108 108)⟩,Z3106⟩,⟨⟨(R u65 Z226 65),(R (R Z4981 u36 36) u76 76),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1283,Z6135,Z1283,Z1283⟩,⟨(R u113 Z2526 113),Z7575,(R u113 Z2526 113),(R u113 Z2526 113)⟩,(R u127 Z3257 127)⟩,⟨⟨Z455,Z5190,Z455,Z455⟩,⟨Z1407,(R Z6539 u98 98),Z1407,Z1407⟩,⟨(R u49 Z2705 49),(R Z7757 u98 98),(R u49 Z2705 49),(R u49 Z2705 49)⟩,Z3522⟩,⟨⟨Z691,(R (R Z5598 u36 36) u96 96),Z691,Z691⟩,⟨(R (R (R Z1734 u36 36) u38 38) u42 42),(R Z6768 u94 94),(R (R (R Z1734 u36 36) u38 38) u42 42),(R (R (R Z1734 u36 36) u38 38) u42 42)⟩,(R u49 Z2932 49),Z3742⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4762,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u86 Z1051 86),Z5994,(R u86 Z1051 86),(R u86 Z1051 86)⟩,⟨(R Z2241 u111 111),(R Z7119 u94 94),(R Z2241 u111 111),(R Z2241 u111 111)⟩,(R u63 Z3140 63)⟩,⟨⟨(R u86 Z281 86),(R (R (R Z5024 u38 38) u76 76) u102 102),(R u86 Z281 86),(R u86 Z281 86)⟩,⟨(R u18 Z1303 18),Z6270,(R u18 Z1303 18),(R u18 Z1303 18)⟩,⟨(R u49 Z2547 49),Z7632,(R u49 Z2547 49),(R u49 Z2547 49)⟩,(R u127 (R u112 Z3298 112) 127)⟩,⟨⟨(R u106 Z504 106),(R Z5255 u84 84),(R u106 Z504 106),(R u106 Z504 106)⟩,⟨Z1470,Z6587,Z1470,Z1470⟩,Z2753,Z3598⟩,⟨⟨(R Z723 u94 94),(R (R Z5678 u38 38) u102 102),(R Z723 u94 94),(R Z723 u94 94)⟩,⟨Z1813,(R Z6824 u108 108),Z1813,Z1813⟩,(R Z2991 u42 42),Z3817⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R (R Z4859 u36 36) u38 38) u102 102),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R Z1153 u24 24),Z6031,(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2330,(R Z7297 u98 98),Z2330,Z2330⟩,Z3194⟩,⟨⟨Z349,(R (R Z5106 u38 38) u102 102),Z349,Z349⟩,⟨Z1343,Z6414,Z1343,Z1343⟩,⟨(R u113 Z2622 113),(R Z7651 u98 98),(R u113 Z2622 113),(R u113 Z2622 113)⟩,Z3392⟩,⟨⟨Z578,(R (R Z5445 u38 38) u102 102),Z578,Z578⟩,⟨Z1510,Z6662,Z1510,Z1510⟩,(R u63 Z2815 63),Z3641⟩,⟨⟨(R u79 Z754 79),(R (R (R Z5724 u38 38) u96 96) u102 102),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R Z1920 u102 102),(R Z6847 u98 98),(R Z1920 u102 102),(R Z1920 u102 102)⟩,Z3013,Z3862⟩⟩,⟨⟨⟨(R Z189 u76 76),(R (R Z4923 u76 76) u84 84),(R Z189 u76 76),(R Z189 u76 76)⟩,⟨Z1241,(R Z6083 u108 108),Z1241,Z1241⟩,⟨(R u112 (R u106 Z2387 106) 112),(R Z7360 u98 98),(R u112 (R u106 Z2387 106) 112),(R u112 (R u106 Z2387 106) 112)⟩,(R Z3227 u94 94)⟩,⟨⟨(R u104 (R u88 Z398 88) 104),(R Z5140 u96 96),(R u104 (R u88 Z398 88) 104),(R u104 (R u88 Z398 88) 104)⟩,⟨Z1390,Z6482,Z1390,Z1390⟩,⟨Z2669,(R (R Z7696 u94 94) u98 98),Z2669,Z2669⟩,Z3456⟩,⟨⟨(R u79 Z645 79),(R Z5540 u96 96),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z6710,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,Z2886,Z3697⟩,⟨⟨(R (R u18 (R Z885 u17 17) 18) u22 22),(R (R Z5791 u38 38) u102 102),(R (R u18 (R Z885 u17 17) 18) u22 22),(R (R u18 (R Z885 u17 17) 18) u22 22)⟩,⟨(R u112 (R u104 Z2073 104) 112),(R Z6972 u98 98),(R u112 (R u104 Z2073 104) 112),(R u112 (R u104 Z2073 104) 112)⟩,(R u127 Z3063 127),(R (R (R Z4086 u38 38) u76 76) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z4612 u38 38) u102 102),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z979,Z5959,Z979,Z979⟩,⟨(R u106 (R Z2187 u98 98) 106),(R Z7096 u94 94),(R u106 (R Z2187 u98 98) 106),(R u106 (R Z2187 u98 98) 106)⟩,Z3115⟩,⟨⟨(R u65 Z237 65),(R (R Z4992 u36 36) u76 76),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1288,(R Z6150 u108 108),Z1288,Z1288⟩,⟨(R u113 Z2530 113),(R Z7587 u94 94),(R u113 Z2530 113),(R u113 Z2530 113)⟩,Z3264⟩,⟨⟨Z471,(R Z5223 u84 84),Z471,Z471⟩,⟨Z1411,(R (R Z6550 u98 98) u108 108),Z1411,Z1411⟩,⟨(R u49 Z2718 49),(R Z7767 u98 98),(R u49 Z2718 49),(R u49 Z2718 49)⟩,Z3553⟩,⟨⟨Z702,(R (R (R Z5654 u38 38) u96 96) u102 102),Z702,Z702⟩,⟨Z1765,Z6778,Z1765,Z1765⟩,(R u113 Z2947 113),Z3756⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4815 u96 96),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u86 Z1058 86),Z6006,(R u86 Z1058 86),(R u86 Z1058 86)⟩,⟨(R (R Z2265 u42 42) u48 48),(R Z7126 u94 94),(R (R Z2265 u42 42) u48 48),(R (R Z2265 u42 42) u48 48)⟩,(R u127 Z3154 127)⟩,⟨⟨(R Z295 u102 102),(R Z5031 u76 76),(R Z295 u102 102),(R Z295 u102 102)⟩,⟨Z1307,Z6291,Z1307,Z1307⟩,⟨(R u49 (R u18 Z2551 18) 49),(R (R Z7638 u94 94) u108 108),(R u49 (R u18 Z2551 18) 49),(R u49 (R u18 Z2551 18) 49)⟩,Z3320⟩,⟨⟨(R u15 Z513 15),(R (R Z5266 u84 84) u96 96),(R u15 Z513 15),(R u15 Z513 15)⟩,⟨Z1492,Z6595,Z1492,Z1492⟩,(R (R Z2776 u22 22) u38 38),Z3614⟩,⟨⟨(R u15 Z732 15),Z5700,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R u104 Z1850 104),Z6828,(R u104 Z1850 104),(R u104 Z1850 104)⟩,(R u106 Z2997 106),Z3829⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z4870 u38 38) u102 102),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u88 Z1159 88),Z6051,(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨Z2348,(R Z7332 u94 94),Z2348,Z2348⟩,Z3200⟩,⟨⟨(R Z374 u24 24),Z5114,(R Z374 u24 24),(R Z374 u24 24)⟩,⟨Z1364,Z6445,Z1364,Z1364⟩,⟨(R u113 Z2633 113),(R Z7679 u108 108),(R u113 Z2633 113),(R u113 Z2633 113)⟩,Z3399⟩,⟨⟨Z585,(R (R Z5478 u38 38) u102 102),Z585,Z585⟩,⟨Z1519,(R Z6675 u108 108),Z1519,Z1519⟩,(R u127 Z2847 127),Z3647⟩,⟨⟨(R u15 Z760 15),(R (R (R Z5753 u36 36) u38 38) u102 102),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R Z2002 u40 40),Z6882,(R Z2002 u40 40),(R Z2002 u40 40)⟩,(R u63 Z3025 63),Z3868⟩⟩,⟨⟨⟨(R (R Z193 u76 76) u84 84),(R (R (R (R Z4928 u38 38) u76 76) u84 84) u102 102),(R (R Z193 u76 76) u84 84),(R (R Z193 u76 76) u84 84)⟩,⟨(R Z1256 u17 17),Z6095,(R Z1256 u17 17),(R Z1256 u17 17)⟩,⟨(R u63 (R u15 Z2421 15) 63),Z7396,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,(R u63 Z3234 63)⟩,⟨⟨(R u1 Z415 1),(R (R (R Z5148 u36 36) u38 38) u102 102),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1395,(R (R Z6494 u94 94) u98 98),Z1395,Z1395⟩,⟨Z2681,(R Z7720 u94 94),Z2681,Z2681⟩,Z3465⟩,⟨⟨(R u79 Z656 79),(R Z5548 u36 36),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R Z1628 u24 24),(R Z6720 u94 94),(R Z1628 u24 24),(R Z1628 u24 24)⟩,(R u88 Z2898 88),Z3706⟩,⟨⟨(R (R u18 (R Z889 u17 17) 18) u22 22),(R (R Z5804 u38 38) u102 102),(R (R u18 (R Z889 u17 17) 18) u22 22),(R (R u18 (R Z889 u17 17) 18) u22 22)⟩,⟨(R Z2104 u42 42),(R (R Z6982 u94 94) u98 98),(R Z2104 u42 42),(R Z2104 u42 42)⟩,Z3085,(R (R (R Z4219 u38 38) u84 84) u102 102)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p22749 ok22749)
